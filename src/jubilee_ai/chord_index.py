# SPDX-License-Identifier: Apache-2.0
"""D01 CHORD + D07 Fixed-Anchor Exact/ANN Partitioning over Exact Q15 Geometry.

Provides:
  - Exact ties-to-even Q15 unit-sphere quantization (`quantize_q15` / `quantize`)
    with binary64-certified fast path and automatic arbitrary-precision integer fallback.
  - Exact integer Cauchy-Schwarz interval upper bound (`chord_bound` / `chord`)
    verified in `lean/JubileeChordD01.lean` (`chord_floor`, `prune_ties`, `interval_cut`).
  - `ChordHybridMemory`: Single-C* authority persistent Patricia-trie hybrid store
    combining exact BM25 + exact Q15 CHORD branch-and-bound retrieval (`Hot == Cold`).
  - `FixedAnchorChordIndex`: High-throughput `100k-1M`-ready immutable Epoch-0 pole
    partition index with lazy epoch-cached contiguous per-cell `int16` slabs, exact
    sub-block CHORD pruning, and 0-ULP bit-exact `binary64` DGEMV scoring (`d <= 65536`),
    supporting both exact 100%-recall retrieval (`exact=True`) and deterministic
    `Hot == Cold` (`DelSHA == 0`) Fixed-Anchor ANN probing (`exact=False, n_probe=P`).
  - `make_epoch0_poles(dim, n_poles, seed=0)`: Deterministic antipodal orthonormal
    Epoch-0 Q15 pole generator.

Zero `assert` statements (`python -O -B` safe). Pure NumPy + stdlib runtime.
"""
from __future__ import annotations

import bisect
import hashlib
import math
import struct
import threading
from collections import Counter
from dataclasses import dataclass
from typing import Any, Dict, Iterator, List, Optional, Sequence, Set, Tuple

import numpy as np

from .audit_ledger import CStarTwoPhaseSemilattice
from .hybrid_memory import extract_structured_ids, tokenize_exact_bm25

Q15_SCALE: int = 32767
Q15_SCALE_SQ: int = Q15_SCALE * Q15_SCALE
S: int = Q15_SCALE
S2: int = Q15_SCALE_SQ
MAX_DIM: int = 65536
DEFAULT_SLAB_BLOCK_SIZE: int = 256

_FAST_QUANT_DTYPES = (
    np.dtype(np.float16),
    np.dtype(np.float32),
    np.dtype(np.float64),
    np.dtype(np.int8),
    np.dtype(np.int16),
    np.dtype(np.int32),
    np.dtype(np.uint8),
    np.dtype(np.uint16),
    np.dtype(np.uint32),
)


def _string(s: Any, empty: bool = False) -> str:
    if type(s) is not str or (not empty and not s):
        raise ValueError("expected UTF-8 string")
    s.encode("utf8")
    return s


def _key(s: str) -> bytes:
    """Prefix-free byte key preserving lexicographical UTF-8 order even for embedded NUL."""
    return s.encode("utf8").replace(b"\0", b"\0\xff") + b"\0\0"


def _number(z: Any) -> float:
    if type(z) not in (float, int) or not math.isfinite(z):
        raise ValueError("finite scalar required")
    return float(z)


def _nat(z: Any) -> int:
    if type(z) is not int or z < 0:
        raise ValueError("nonnegative integer required")
    return z


def _quantize_q15_exact_bigint(a: np.ndarray) -> np.ndarray:
    """Exact arbitrary-precision integer midpoint rounding of S*x_i/||x||_2, ties to even."""
    if a.dtype.kind == "f":
        if not np.isfinite(a).all():
            raise ValueError("nonfinite vector")
        ratios = [float(x).as_integer_ratio() for x in a]
        den = max(t for _, t in ratios)
        xs = [m * (den // t) for m, t in ratios]
    else:
        xs = [int(x) for x in a]
    norm2 = sum(x * x for x in xs)
    if not norm2:
        raise ValueError("zero vector")
    out: List[int] = []
    for x in xs:
        n = S2 * x * x
        u = math.isqrt(n // norm2)
        gap = 4 * n - (2 * u + 1) ** 2 * norm2
        u += int(gap > 0 or (gap == 0 and u % 2 == 1))
        out.append(-u if x < 0 else u)
    res = np.array(out, dtype=np.int16)
    res.setflags(write=False)
    return res


def quantize_q15(v: Any, dim: Optional[int] = None) -> np.ndarray:
    """Correctly round ``S * x_i / sqrt(sum x_j^2)`` to Q15 ``int16`` (ties to even).

    Uses a binary64-certified fast path (exact power-of-two ``ldexp`` scaling plus a
    ``>= 0.001`` half-integer clearance guard, >500x wider than the worst-case binary64
    norm error for ``dim <= 65536``) and falls back automatically to exact arbitrary-precision
    integer midpoint tests for any boundary, subnormal, extreme-exponent, or 64-bit integer input.
    """
    a = np.asarray(v)
    if a.dtype.kind not in "fiu" or a.dtype.itemsize > 8:
        raise ValueError("invalid embedding")
    if dim is not None:
        if type(dim) is not int or not 1 <= dim <= MAX_DIM:
            raise ValueError("invalid dimension")
        if a.size != dim:
            raise ValueError("invalid embedding")
    else:
        if not 1 <= a.size <= MAX_DIM:
            raise ValueError("invalid embedding")
    a = a.reshape(-1)
    if a.dtype.kind == "f" and not np.isfinite(a).all():
        raise ValueError("nonfinite vector")
    if not np.any(a):
        raise ValueError("zero vector")

    if a.dtype in _FAST_QUANT_DTYPES:
        af = a.astype(np.float64, copy=False)
        abs_af = np.abs(af)
        max_abs = float(abs_af.max())
        if 1e-100 <= max_abs <= 1e100:
            floor_abs = max_abs * 1e-100
            if bool(np.all((abs_af == 0.0) | (abs_af >= floor_abs))):
                _, exp = math.frexp(max_abs)
                scaled = np.ldexp(af, -exp)
                norm2_f = float(np.dot(scaled, scaled))
                if norm2_f > 0.0 and math.isfinite(norm2_f):
                    y = (float(S) / math.sqrt(norm2_f)) * scaled
                    abs_y = np.abs(y)
                    rounded_abs = np.rint(abs_y)
                    if (
                        float(np.abs(abs_y - rounded_abs).max()) <= 0.499
                        and float(rounded_abs.max()) <= float(S)
                    ):
                        res = np.copysign(rounded_abs, af).astype(np.int16)
                        res.setflags(write=False)
                        return res

    return _quantize_q15_exact_bigint(a)


quantize = quantize_q15


def _quantize_q15_batch(vecs: np.ndarray, dim: int) -> np.ndarray:
    """Batch exact Q15 quantization, bit-identical to row-wise ``quantize_q15``."""
    arr = np.asarray(vecs)
    if arr.ndim != 2 or arr.shape[1] != dim or arr.dtype.kind not in "fiu" or arr.dtype.itemsize > 8:
        raise ValueError("invalid batch embeddings")
    n = arr.shape[0]
    if n == 0:
        out = np.empty((0, dim), dtype=np.int16)
        out.setflags(write=False)
        return out
    if arr.dtype.kind == "f" and not np.isfinite(arr).all():
        raise ValueError("nonfinite vector")

    out = np.empty((n, dim), dtype=np.int16)
    if arr.dtype not in _FAST_QUANT_DTYPES:
        for i in range(n):
            out[i] = _quantize_q15_exact_bigint(arr[i])
        out.setflags(write=False)
        return out

    af = arr.astype(np.float64, copy=False)
    abs_af = np.abs(af)
    max_abs = abs_af.max(axis=1)
    if bool(np.any(max_abs == 0.0)):
        raise ValueError("zero vector")

    in_range = (max_abs >= 1e-100) & (max_abs <= 1e100)
    floor_abs = (max_abs * 1e-100)[:, None]
    well_scaled = in_range & np.all((abs_af == 0.0) | (abs_af >= floor_abs), axis=1)

    fast_idx = np.flatnonzero(well_scaled)
    fallback_idx = list(np.flatnonzero(~well_scaled).tolist())

    if fast_idx.size > 0:
        sub = af[fast_idx]
        _, exps = np.frexp(max_abs[fast_idx])
        scaled = np.ldexp(sub, -exps[:, None])
        norm2 = np.einsum("ij,ij->i", scaled, scaled)
        inv_norm = float(S) / np.sqrt(norm2)
        y = scaled * inv_norm[:, None]
        abs_y = np.abs(y)
        rounded_abs = np.rint(abs_y)
        safe = (
            (np.abs(abs_y - rounded_abs).max(axis=1) <= 0.499)
            & (rounded_abs.max(axis=1) <= float(S))
        )
        ok_pos = np.flatnonzero(safe)
        if ok_pos.size > 0:
            out[fast_idx[ok_pos]] = np.copysign(rounded_abs[ok_pos], sub[ok_pos]).astype(np.int16)
        bad_pos = np.flatnonzero(~safe)
        if bad_pos.size > 0:
            fallback_idx.extend(fast_idx[bad_pos].tolist())

    for i in fallback_idx:
        out[i] = _quantize_q15_exact_bigint(arr[i])

    out.setflags(write=False)
    return out


def dot_q15(x: np.ndarray, y: np.ndarray) -> int:
    """Exact int64 inner product of two Q15 int16 vectors (d <= 65536)."""
    return int(np.einsum("i,i->", x, y, dtype=np.int64, optimize=False))


dot = dot_q15


def _signsq(a: int) -> int:
    return a * abs(a)


def chord_bound(a: int, c: int, q2: int, r2: int, lo: int, hi: int) -> int:
    """Exact integer Cauchy-Schwarz upper bound over projection interval ``[lo, hi]``.

    Valid for positive, zero, and negative scores. ``c`` is the squared pole norm
    (``c > 0``), ``a = pole @ q``, ``q2 = q @ q``, ``r2 >= x @ x``, and
    ``lo <= pole @ x <= hi``.
    """
    if c <= 0:
        raise ValueError("positive squared pole norm required")
    target = _signsq(a) * r2
    if _signsq(lo) * q2 > target:
        p = lo
    elif _signsq(hi) * q2 < target:
        p = hi
    else:
        return math.isqrt(q2 * r2)
    return (a * p + math.isqrt((c * q2 - a * a) * (c * r2 - p * p))) // c


chord = chord_bound


def make_epoch0_poles(dim: int, n_poles: int, seed: int = 0) -> np.ndarray:
    """Deterministically generate ``n_poles`` antipodal orthonormal Epoch-0 Q15 poles.

    Each block builds an orthonormal frame via sign-canonicalized reduced QR (or
    bounded-width orthogonal frames for very high dimensions) and emits both ``+U``
    and ``-U`` so every vector hemisphere achieves nonnegative maximum pole projection.
    Returned array is immutable ``int16`` of shape ``(n_poles, dim)``.
    """
    if type(dim) is not int or not 1 <= dim <= MAX_DIM:
        raise ValueError("dim must be int in [1, 65536]")
    if type(n_poles) is not int or n_poles < 1:
        raise ValueError("n_poles must be positive int")
    if type(seed) is not int:
        raise ValueError("seed must be int")

    seed_hash = hashlib.sha256(
        b"Jubilee-CHORD-Epoch0-Poles-v1\0"
        + struct.pack(">QQq", dim, n_poles, seed)
    ).digest()
    seed_int = int.from_bytes(seed_hash[:16], "big")
    rng = np.random.Generator(np.random.PCG64(seed_int))

    max_qr_cols = max(1, min(dim, 256, int(math.isqrt(max(1, 32_000_000 // dim)))))
    poles_f64: List[np.ndarray] = []
    remaining = n_poles

    while remaining > 0:
        pair_need = (remaining + 1) // 2
        cols = min(max_qr_cols, pair_need)
        if dim == 1:
            u_block = np.ones((1, 1), dtype=np.float64)
            cols = 1
        else:
            raw = rng.standard_normal((dim, cols))
            q_mat, r_mat = np.linalg.qr(raw, mode="reduced")
            diag_r = np.diag(r_mat)
            signs = np.where(diag_r < 0.0, -1.0, 1.0)
            u_block = (q_mat * signs[None, :]).T  # shape (cols, dim)
        take_pos = min(cols, remaining)
        poles_f64.append(u_block[:take_pos])
        remaining -= take_pos
        if remaining > 0:
            take_neg = min(cols, remaining)
            poles_f64.append(-u_block[:take_neg])
            remaining -= take_neg

    stacked = np.vstack(poles_f64)
    return _quantize_q15_batch(stacked, dim)


# ---------------------------------------------------------------------------
# D01 Persistent Patricia-Trie CHORD Hybrid Memory
# ---------------------------------------------------------------------------


@dataclass(slots=True, frozen=True)
class _Node:
    key: bytes
    bit: int
    left: Any
    right: Any
    value: Any
    lo: int
    hi: int
    r2: int
    first: str
    size: int


def _leaf(key: bytes, value: Any, sid: str = "", p: int = 0, r2: int = 0) -> _Node:
    return _Node(key, -1, None, None, value, p, p, r2, sid, 1)


def _join(b: int, x: Optional[_Node], y: Optional[_Node]) -> Optional[_Node]:
    if x is None:
        return y
    if y is None:
        return x
    return _Node(
        x.key,
        b,
        x,
        y,
        None,
        min(x.lo, y.lo),
        max(x.hi, y.hi),
        max(x.r2, y.r2),
        min(x.first, y.first),
        x.size + y.size,
    )


def _diff(x: bytes, y: bytes) -> int:
    for i, (s, t) in enumerate(zip(x, y)):
        if s != t:
            return i * 8 + 8 - (s ^ t).bit_length()
    if x != y:
        raise ValueError("non-prefix-free key")
    return -1


def _one(k: bytes, b: int) -> int:
    return int(b // 8 < len(k) and bool(k[b // 8] & (128 >> (b % 8))))


def _seek(t: Optional[_Node], k: bytes) -> Optional[_Node]:
    while t is not None and t.bit >= 0:
        t = t.right if _one(k, t.bit) else t.left
    return t


def _get(t: Optional[_Node], k: bytes) -> Any:
    x = _seek(t, k)
    return x.value if x is not None and x.key == k else None


def _edit(t: Optional[_Node], k: bytes, leaf: Optional[_Node]) -> Optional[_Node]:
    if t is None:
        return leaf
    found = _seek(t, k)
    if found is None:
        return leaf
    b = _diff(found.key, k)
    if b >= 0 and leaf is None:
        return t
    path: List[Tuple[_Node, int]] = []
    cur: _Node = t
    while cur.bit >= 0 and (b < 0 or cur.bit < b):
        right = _one(k, cur.bit)
        path.append((cur, right))
        cur = cur.right if right else cur.left
    if b >= 0:
        leaf = _join(b, cur, leaf) if _one(k, b) else _join(b, leaf, cur)
    for parent, right in reversed(path):
        leaf = (
            _join(parent.bit, parent.left, leaf)
            if right
            else _join(parent.bit, leaf, parent.right)
        )
    return leaf


def _put(t: Optional[_Node], k: bytes, v: Any) -> Optional[_Node]:
    return _edit(t, k, None if v is None else _leaf(k, v))


def _walk(t: Optional[_Node], internal: bool = False) -> Iterator[_Node]:
    todo = [t] if t is not None else []
    while todo:
        x = todo.pop()
        if internal or x.bit < 0:
            yield x
        if x.bit >= 0:
            todo.extend((x.right, x.left))


class _Cursor:
    def __init__(self, t: _Node, f: int) -> None:
        self.f = f
        self.stack: List[_Node] = [t]
        self._descend()

    def _descend(self) -> None:
        while self.stack and self.stack[-1].bit >= 0:
            t = self.stack.pop()
            self.stack.extend((t.right, t.left))

    def pop(self) -> Any:
        node = self.stack.pop()
        self._descend()
        return node.value


@dataclass(slots=True, frozen=True)
class _Doc:
    sid: str
    role: str
    text: str
    answer: str
    tf: Dict[str, int]
    length: int
    x: Optional[np.ndarray]
    cell: int
    projection: int


def _add_topk(top: List[Tuple[Any, str]], limit: int, score: Any, sid: str) -> None:
    bisect.insort(top, (-score, sid))
    if len(top) > limit:
        top.pop()


def _bm(idf: float, f: int, length: int, avg: float) -> float:
    return idf * (float(f) * 2.5) / (float(f) + 1.5 * (0.25 + 0.75 * (length / avg)))


class ChordHybridMemory:
    """Single-C* authority Patricia-trie hybrid store (exact BM25 + exact Q15 CHORD).

    Maintains persistent Patricia tries over documents, BM25 postings, and fixed
    Epoch-0 Q15 pole cells. Guarantees ``Hot == Cold`` (``DelSHA == 0``), sticky C*
    non-resurrection, and bit-exact dense equivalence against flat int64 scan.
    """

    def __init__(
        self,
        dim_e: int,
        *,
        poles: Optional[Any] = None,
        n_poles: int = 16,
        pole_seed: int = 0,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        bm25_ood_threshold: float = 0.0,
        dense_ood_threshold: float = 0.50,
    ) -> None:
        self.dim = _nat(dim_e)
        if not 1 <= self.dim <= MAX_DIM:
            raise ValueError("invalid dimension")
        if poles is None:
            self.poles = make_epoch0_poles(self.dim, n_poles, seed=pole_seed)
        else:
            pole_rows = [quantize_q15(a, self.dim) for a in poles]
            if not pole_rows:
                raise ValueError("at least one pole is required")
            self.poles = np.stack(pole_rows)
            self.poles.setflags(write=False)
        self._norms: List[int] = [dot_q15(a, a) for a in self.poles]
        self._cells: List[Optional[_Node]] = [None] * len(self.poles)
        self._docs: Optional[_Node] = None
        self._terms: Optional[_Node] = None
        self._total = 0
        self._n = 0
        self._nd = 0
        self._bt = _number(bm25_ood_threshold)
        self._dt = _number(dense_ood_threshold)
        self.cstar = CStarTwoPhaseSemilattice() if cstar is None else cstar
        self._lock = threading.RLock()
        self._rev = self.cstar.revision
        self._bad = False

    def _check(self) -> None:
        if self._bad or self._rev != self.cstar.revision:
            raise RuntimeError(
                "unpublished C* change or incomplete commit, reconcile before serving"
            )

    def _prepare(self, doc: _Doc, insert: bool) -> Tuple[Any, ...]:
        sid = doc.sid
        key = _key(sid)
        docs = _put(self._docs, key, doc if insert else None)
        terms = self._terms
        for term, f in doc.tf.items():
            k = _key(term)
            roots = list(_get(terms, k) or (None, None, None))
            pk = doc.length.to_bytes(8, "big") + key
            roots[f - 1] = _edit(roots[f - 1], pk, _leaf(pk, doc, sid) if insert else None)
            terms = _put(terms, k, tuple(roots) if any(roots) else None)
        cell = None
        if doc.x is not None:
            p = doc.projection
            pk = (p + (1 << 63)).to_bytes(8, "big") + key
            item = _leaf(pk, doc, sid, p, dot_q15(doc.x, doc.x)) if insert else None
            cell = _edit(self._cells[doc.cell], pk, item)
        z = 1 if insert else -1
        return (
            docs,
            terms,
            cell,
            self._n + z,
            self._nd + z * int(doc.x is not None),
            self._total + z * doc.length,
        )

    def _publish(self, doc: _Doc, state: Tuple[Any, ...]) -> None:
        self._docs, self._terms, cell, self._n, self._nd, self._total = state
        if doc.x is not None:
            self._cells[doc.cell] = cell

    def enroll_fact(
        self,
        item_id: str,
        text: str,
        *,
        embedding: Optional[Any] = None,
        answer: Optional[str] = None,
        role_key: Optional[str] = None,
    ) -> bool:
        sid, text = _string(item_id), _string(text, True)
        role = "skill_role:" + sid if role_key is None else _string(role_key)
        answer = text if answer is None else _string(answer, True)
        toks = tokenize_exact_bm25(text)
        tf = {t: min(3, f) for t, f in Counter(toks).items()}
        x, j, p = None, -1, 0
        if embedding is not None:
            x = quantize_q15(embedding, self.dim)
            ps = np.einsum("ij,j->i", self.poles, x, dtype=np.int64, optimize=False)
            j = int(ps.argmax())
            p = int(ps[j])
        doc = _Doc(sid, role, text, answer, tf, len(toks), x, j, p)
        with self._lock, self.cstar._lock:
            self._check()
            if _get(self._docs, _key(sid)) is not None:
                return False
            state = self._prepare(doc, True)
            self._bad = True
            ok, _ = self.cstar.enroll(sid, role_key=role)
            if ok:
                self._publish(doc, state)
            self._rev = self.cstar.revision
            self._bad = False
            return ok

    def hot_excise(self, item_id: str) -> bool:
        sid = _string(item_id)
        with self._lock, self.cstar._lock:
            self._check()
            d = _get(self._docs, _key(sid))
            state = self._prepare(d, False) if d is not None else None
            self._bad = True
            self.cstar.excise(sid)
            if d is not None and state is not None:
                self._publish(d, state)
            self._rev = self.cstar.revision
            self._bad = False
            return d is not None

    def reconcile(self) -> None:
        """Exceptional barrier after an out-of-band C* audit join."""
        with self._lock, self.cstar._lock:
            if self._bad:
                raise RuntimeError("incomplete write, rebuild from authorized rows")
            self._bad = True
            for node in _walk(self._docs):
                d = node.value
                if not self.cstar.is_live(d.sid) or self.cstar.get_role_owner(d.role) != d.sid:
                    self._publish(d, self._prepare(d, False))
            self._rev = self.cstar.revision
            self._bad = False

    def _lexical(
        self, query: str, k: int, floor: float, stats: Dict[str, int], flat: bool
    ) -> List[Tuple[float, str]]:
        if not self._total:
            return []
        avg = self._total / self._n
        groups: List[Tuple[str, float, List[_Cursor]]] = []
        for term in sorted(set(tokenize_exact_bm25(query))):
            roots = _get(self._terms, _key(term))
            if roots is None:
                continue
            df = sum(t.size for t in roots if t is not None)
            idf = math.log((self._n - df + 0.5) / (df + 0.5) + 1.0)
            groups.append(
                (term, idf, [_Cursor(t, i + 1) for i, t in enumerate(roots) if t is not None])
            )
        if not groups:
            return []
        top: List[Tuple[float, str]] = []

        def score(d: _Doc) -> None:
            sc = 0.0
            for t, w, _ in groups:
                f = d.tf.get(t)
                if f:
                    sc += _bm(w, f, d.length, avg)
            stats["lex_scored"] += 1
            if sc > floor:
                _add_topk(top, k, sc, d.sid)

        if flat or floor < 0:
            for node in _walk(self._docs):
                score(node.value)
            return top

        seen: Set[str] = set()
        while True:
            upper = 0.0
            first: Optional[str] = None
            active: List[_Cursor] = []
            for _, w, curs in groups:
                u = 0.0
                for cur in curs:
                    if cur.stack:
                        active.append(cur)
                        u = max(u, _bm(w, cur.f, cur.stack[-1].value.length, avg))
                        m = min(node.first for node in cur.stack)
                        first = m if first is None else min(first, m)
                upper += u
            if not active or upper <= floor or (
                len(top) == k and first is not None and (-upper, first) >= top[-1]
            ):
                return top
            for cur in active:
                d = cur.pop()
                stats["pops"] += 1
                if d.sid not in seen:
                    seen.add(d.sid)
                    score(d)

    def _dense(
        self,
        q: np.ndarray,
        k: int,
        seeds: List[Tuple[float, str]],
        stats: Dict[str, int],
        flat: bool,
    ) -> List[Tuple[int, str]]:
        top: List[Tuple[int, str]] = []

        def score(d: _Doc) -> None:
            if d.x is not None:
                _add_topk(top, k, dot_q15(q, d.x), d.sid)
                stats["dots"] += 1

        if flat:
            for node in _walk(self._docs):
                if node.value.x is not None:
                    score(node.value)
            return top

        done: Set[str] = set()
        for _, sid in seeds:
            d = _get(self._docs, _key(sid))
            if d is not None and d.x is not None:
                score(d)
                done.add(sid)

        q2 = dot_q15(q, q)
        angles = np.einsum("ij,j->i", self.poles, q, dtype=np.int64, optimize=False)
        stats["poles"] = len(self.poles)

        def bound(i: int, t: _Node) -> Tuple[int, str, int, _Node]:
            stats["bounds"] += 1
            u = chord_bound(int(angles[i]), self._norms[i], q2, t.r2, t.lo, t.hi)
            return (-u, t.first, i, t)

        todo = [bound(i, t) for i, t in enumerate(self._cells) if t is not None]
        stats["seeds"] = len(done)
        stats["root_contenders"] = sum(
            t.size for u, m, _, t in todo if len(top) < k or (u, m) < top[-1]
        )
        if todo:
            j = min(range(len(todo)), key=lambda i: todo[i][:3])
            todo[-1], todo[j] = todo[j], todo[-1]
        while todo:
            neg, sid, i, t = todo.pop()
            if len(top) == k and (neg, sid) >= top[-1]:
                stats["skipped"] += t.size
                continue
            if t.bit < 0:
                if t.value.sid not in done:
                    score(t.value)
            else:
                a_node, b_node = bound(i, t.left), bound(i, t.right)
                todo.extend((a_node, b_node) if a_node[:2] > b_node[:2] else (b_node, a_node))
        return top

    def retrieve_dual_rrf(
        self,
        query: str,
        *,
        query_embedding: Optional[Any] = None,
        top_k: int = 3,
        candidate_k: int = 10,
        rrf_k: float = 60.0,
        bm25_ood_threshold: Optional[float] = None,
        use_margin_ood_gate: bool = True,
        high_abs_thr: float = 0.56,
        min_tie_margin: float = 0.005,
        low_abs_thr: float = 0.35,
        strong_margin: float = 0.008,
        min_z_score: float = 3.0,
        require_structured_id_hit: bool = True,
    ) -> List[Tuple[str, float, str, str]]:
        return self.inspect_query(
            query,
            query_embedding=query_embedding,
            top_k=top_k,
            candidate_k=candidate_k,
            rrf_k=rrf_k,
            bm25_ood_threshold=bm25_ood_threshold,
            use_margin_ood_gate=use_margin_ood_gate,
            high_abs_thr=high_abs_thr,
            min_tie_margin=min_tie_margin,
            low_abs_thr=low_abs_thr,
            strong_margin=strong_margin,
            min_z_score=min_z_score,
            require_structured_id_hit=require_structured_id_hit,
        )[0]

    def inspect_query(
        self,
        query: str,
        *,
        query_embedding: Optional[Any] = None,
        top_k: int = 3,
        candidate_k: int = 10,
        rrf_k: float = 60.0,
        bm25_ood_threshold: Optional[float] = None,
        use_margin_ood_gate: bool = True,
        high_abs_thr: float = 0.56,
        min_tie_margin: float = 0.005,
        low_abs_thr: float = 0.35,
        strong_margin: float = 0.008,
        min_z_score: float = 3.0,
        require_structured_id_hit: bool = True,
        flat: bool = False,
    ) -> Tuple[
        List[Tuple[str, float, str, str]],
        List[Tuple[float, str]],
        List[Tuple[int, str]],
        Dict[str, int],
    ]:
        _string(query, True)
        k = max(_nat(top_k), _nat(candidate_k))
        rk = _number(rrf_k)
        if rk < 0 or any(
            type(z) is not bool for z in (flat, require_structured_id_hit, use_margin_ood_gate)
        ):
            raise ValueError("invalid gate or RRF parameter")
        floor = self._bt if bm25_ood_threshold is None else _number(bm25_ood_threshold)
        hi, mt, lo, sm, zz = map(
            _number, (high_abs_thr, min_tie_margin, low_abs_thr, strong_margin, min_z_score)
        )
        stats: Dict[str, int] = dict(
            dots=0, bounds=0, skipped=0, poles=0, pops=0, lex_scored=0, mad_rows=0
        )
        with self._lock, self.cstar._lock:
            self._check()
            ids = extract_structured_ids(query) if require_structured_id_hit else []
            if not top_k or (ids and not any(_get(self._terms, _key(t)) for t in ids)):
                return [], [], [], stats
            b = self._lexical(query, k, floor, stats, flat)
            dense: List[Tuple[int, str]] = []
            if query_embedding is not None and self._nd:
                q = quantize_q15(query_embedding, self.dim)
                raw = self._dense(q, max(k, 2) if use_margin_ood_gate else k, b, stats, flat)
                good, dt = True, self._dt
                if use_margin_ood_gate:
                    dt = lo
                    a = -raw[0][0] / S2
                    gap = a + raw[1][0] / S2 if len(raw) >= 2 else a
                    good = a >= hi and gap >= mt
                    if not good and a >= lo and gap >= sm:
                        if self._nd < 4:
                            z = math.inf if a >= hi else 0.0
                        else:
                            vals = np.fromiter(
                                (
                                    dot_q15(q, t.value.x) / S2
                                    for t in _walk(self._docs)
                                    if t.value.x is not None
                                ),
                                dtype=np.float64,
                                count=self._nd,
                            )
                            stats["mad_rows"] = self._nd
                            med = float(np.median(vals))
                            mad = float(np.median(np.abs(vals - med)))
                            z = (a - med) / max(1.4826 * mad, 1e-6)
                        good = z >= zz
                if good:
                    dense = [(s, i) for s, i in raw[:k] if -s / S2 >= dt]
            ranks: Dict[str, float] = {}
            flags: Dict[str, int] = {}
            for bit, lane in ((1, b), (2, dense)):
                for rank, (_, sid) in enumerate(lane, 1):
                    ranks[sid] = ranks.get(sid, 0.0) + 1.0 / (rk + float(rank))
                    flags[sid] = flags.get(sid, 0) | bit
            ans = [
                (
                    sid,
                    ranks[sid],
                    _get(self._docs, _key(sid)).answer,
                    ("", "bm25", "dense", "dual_rrf")[flags[sid]],
                )
                for sid in sorted(ranks, key=lambda i: (-ranks[i], i))[:top_k]
            ]
            return ans, [(-s, i) for s, i in b], [(-s, i) for s, i in dense], stats

    def _frames(self) -> Iterator[bytes]:
        yield b"D01/chord/q15/1"
        yield struct.pack(">QQdd", self.dim, len(self.poles), self._bt, self._dt)
        yield self.poles.astype("<i2", copy=False).tobytes()
        yield struct.pack(">QQQ", self._n, self._nd, self._total)

        def tree(root: Optional[_Node], kind: str) -> Iterator[bytes]:
            yield struct.pack(">Q", 0 if root is None else root.size)
            for t in _walk(root, True):
                yield t.key
                yield struct.pack(">qqqQQ", t.bit, t.lo, t.hi, t.r2, t.size)
                yield t.first.encode()
                if t.bit >= 0:
                    continue
                if kind == "terms":
                    for u in t.value:
                        yield from tree(u, "post")
                elif kind == "docs":
                    d = t.value
                    for s in (d.sid, d.role, d.text, d.answer):
                        yield s.encode()
                    yield struct.pack(">QqqQ", d.length, d.cell, d.projection, len(d.tf))
                    for term, f in sorted(d.tf.items()):
                        yield term.encode()
                        yield bytes([f])
                    yield b"" if d.x is None else d.x.astype("<i2", copy=False).tobytes()
                else:
                    yield t.value.sid.encode()

        yield from tree(self._docs, "docs")
        yield from tree(self._terms, "terms")
        for x in self._cells:
            yield from tree(x, "dense")

    def canonical_digest(self) -> str:
        with self._lock, self.cstar._lock:
            self._check()
            h = hashlib.sha256()
            for x in self._frames():
                h.update(len(x).to_bytes(8, "big"))
                h.update(x)
            return h.hexdigest()


# ---------------------------------------------------------------------------
# D07 High-Throughput Fixed-Anchor Exact / ANN CHORD Index (100k-1M Ready)
# ---------------------------------------------------------------------------


@dataclass(slots=True, frozen=True)
class _FixedAnchorItem:
    sid: str
    role: str
    x: np.ndarray  # read-only int16 (dim,)
    cell: int
    projection: int
    r2: int


@dataclass(slots=True, frozen=True)
class _SlabBlock:
    start: int
    stop: int
    min_p: int
    max_p: int
    max_r2: int
    min_sid: str


@dataclass(slots=True, frozen=True)
class _CellSlab:
    cell_id: int
    sids: Tuple[str, ...]
    vectors_i16: np.ndarray  # contiguous read-only int16 (n_j, dim)
    min_p: int
    max_p: int
    max_r2: int
    min_sid: str
    blocks: Tuple[_SlabBlock, ...]


def _merge_block_scores(
    top: List[Tuple[int, str]],
    limit: int,
    scores: np.ndarray,
    sids: Tuple[str, ...],
    offset: int,
) -> None:
    """Merge a block of exact int64 dot scores into canonical top-k list ``[(-score, sid)]``."""
    m = len(scores)
    if m == 0 or limit <= 0:
        return
    if len(top) == limit:
        tau = -top[-1][0]
        cand_idx = np.flatnonzero(scores >= tau)
        for idx in cand_idx.tolist():
            entry = (-int(scores[idx]), sids[offset + idx])
            if entry < top[-1]:
                bisect.insort(top, entry)
                top.pop()
        return

    if m > limit and m > 64:
        cut = int(np.partition(scores, m - limit)[m - limit])
        cand_idx = np.flatnonzero(scores >= cut)
        for idx in cand_idx.tolist():
            top.append((-int(scores[idx]), sids[offset + idx]))
    else:
        for idx in range(m):
            top.append((-int(scores[idx]), sids[offset + idx]))
    top.sort()
    if len(top) > limit:
        del top[limit:]


class FixedAnchorChordIndex:
    """High-throughput ``100k-1M``-ready immutable Epoch-0 CHORD partition index.

    Design invariants:
      - Immutable Epoch-0 pole matrix ``poles`` (never mutated by inserts or deletes),
        guaranteeing ``Hot == Cold`` (``DelSHA == 0``) across all ``k!`` enrollment
        permutations and arbitrary deletion histories in BOTH exact and ANN modes.
      - Unique deterministic pole assignment ``cell = argmax(poles @ x)`` (smallest index
        on ties) with exact Q15 projection ``p = poles[cell] @ x`` and ``r2 = x @ x``.
      - Lazy epoch-cached contiguous per-cell ``int16`` slabs canonically sorted by
        ``(projection, sid)`` and keyed on ``cstar.revision``, with sub-block CHORD
        summaries for tight pruning.
      - Exact mode (``exact=True``): exact Cauchy-Schwarz cell + sub-block pruning with
        exact ``sid`` tie-breaking and 0-ULP bit-exact ``binary64`` DGEMV scoring
        (``d <= 65536`` -> ``65536 * 32767^2 = 7.03e13 < 2^53 = 9.00e15``).
      - Fixed-Anchor ANN mode (``exact=False, n_probe=P``): probes strictly the top-``P``
        cells ranked by ``(-chord_bound, pole_index)``, preserving 100% ``Hot == Cold``.
    """

    def __init__(
        self,
        dim: int,
        *,
        poles: Optional[Any] = None,
        n_poles: int = 64,
        seed: int = 0,
        poles_prequantized: bool = False,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        block_size: int = DEFAULT_SLAB_BLOCK_SIZE,
    ) -> None:
        if type(dim) is not int or not 1 <= dim <= MAX_DIM:
            raise ValueError("dim must be int in [1, 65536]")
        if type(block_size) is not int or block_size < 1:
            raise ValueError("block_size must be positive int")
        if type(poles_prequantized) is not bool:
            raise ValueError("poles_prequantized must be bool")

        self.dim = dim
        self._block_size = block_size

        if poles is None:
            q_poles = make_epoch0_poles(dim, n_poles, seed=seed)
        elif poles_prequantized:
            arr = np.asarray(poles)
            if (
                arr.ndim != 2
                or arr.shape[0] < 1
                or arr.shape[1] != dim
                or arr.dtype != np.int16
                or int(arr.min()) < -S
                or int(arr.max()) > S
                or not bool(np.any(arr, axis=1).all())
            ):
                raise ValueError("poles_prequantized requires nonzero int16 Q15 matrix (M, dim)")
            q_poles = np.array(arr, dtype=np.int16, order="C", copy=True)
            q_poles.setflags(write=False)
        else:
            pole_arr = np.asarray(poles)
            if pole_arr.ndim == 2:
                if pole_arr.shape[0] < 1 or pole_arr.shape[1] != dim:
                    raise ValueError("poles must have shape (M, dim) with M >= 1")
                q_poles = _quantize_q15_batch(pole_arr, dim)
            else:
                rows = [quantize_q15(p, dim) for p in poles]
                if not rows:
                    raise ValueError("at least one pole is required")
                q_poles = np.ascontiguousarray(np.stack(rows, axis=0), dtype=np.int16)
                q_poles.setflags(write=False)

        self.poles: np.ndarray = q_poles
        self._poles_f64: np.ndarray = np.ascontiguousarray(self.poles, dtype=np.float64)
        self._poles_f64.setflags(write=False)
        self._pole_norms: Tuple[int, ...] = tuple(
            dot_q15(self.poles[j], self.poles[j]) for j in range(len(self.poles))
        )
        self.cstar: CStarTwoPhaseSemilattice = (
            CStarTwoPhaseSemilattice() if cstar is None else cstar
        )
        self._lock = threading.RLock()
        self._items: Dict[str, _FixedAnchorItem] = {}
        self._role_to_sid: Dict[str, str] = {}
        self._cell_sids: List[Set[str]] = [set() for _ in range(len(self.poles))]
        self._slabs: List[Optional[_CellSlab]] = [None] * len(self.poles)
        self._cell_dirty: List[bool] = [False] * len(self.poles)
        self._synced_cstar_rev: int = self.cstar.revision
        self._slab_cache_rev: int = -1
        self._mut_epoch: int = 0
        self._slab_cache_epoch: int = -1

    @property
    def n_poles(self) -> int:
        return len(self.poles)

    def __len__(self) -> int:
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            return len(self._items)

    def _sync_cstar_locked(self) -> None:
        cur_rev = self.cstar.revision
        if cur_rev == self._synced_cstar_rev:
            return
        rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
        tomb_roles = frozenset(self.cstar.tombstoned_roles)
        stale: List[str] = []
        for sid, item in self._items.items():
            if (
                sid not in live_ids
                or item.role in tomb_roles
                or (sid in live_roles and live_roles[sid] != item.role)
            ):
                stale.append(sid)
        if stale:
            for sid in stale:
                item = self._items.pop(sid)
                if self._role_to_sid.get(item.role) == sid:
                    del self._role_to_sid[item.role]
                self._cell_sids[item.cell].discard(sid)
                self._cell_dirty[item.cell] = True
            self._mut_epoch += 1
        self._synced_cstar_rev = rev

    def _rebuild_cell_slab_locked(self, cell_id: int) -> None:
        sids_set = self._cell_sids[cell_id]
        if not sids_set:
            self._slabs[cell_id] = None
            self._cell_dirty[cell_id] = False
            return
        ordered = sorted(
            (self._items[s] for s in sids_set),
            key=lambda it: (it.projection, it.sid),
        )
        n = len(ordered)
        sids = tuple(it.sid for it in ordered)
        vecs = np.ascontiguousarray(np.stack([it.x for it in ordered], axis=0), dtype=np.int16)
        vecs.setflags(write=False)
        min_p = ordered[0].projection
        max_p = ordered[-1].projection
        max_r2 = max(it.r2 for it in ordered)
        min_sid = min(sids)

        bsz = self._block_size
        blocks: List[_SlabBlock] = []
        for start in range(0, n, bsz):
            stop = min(n, start + bsz)
            blocks.append(
                _SlabBlock(
                    start=start,
                    stop=stop,
                    min_p=ordered[start].projection,
                    max_p=ordered[stop - 1].projection,
                    max_r2=max(ordered[idx].r2 for idx in range(start, stop)),
                    min_sid=min(sids[start:stop]),
                )
            )
        self._slabs[cell_id] = _CellSlab(
            cell_id=cell_id,
            sids=sids,
            vectors_i16=vecs,
            min_p=min_p,
            max_p=max_p,
            max_r2=max_r2,
            min_sid=min_sid,
            blocks=tuple(blocks),
        )
        self._cell_dirty[cell_id] = False

    def _ensure_slabs_locked(self) -> Tuple[_CellSlab, ...]:
        cur_rev = self.cstar.revision
        if self._slab_cache_rev != cur_rev or self._slab_cache_epoch != self._mut_epoch:
            for j, dirty in enumerate(self._cell_dirty):
                if dirty:
                    self._rebuild_cell_slab_locked(j)
            self._slab_cache_rev = cur_rev
            self._slab_cache_epoch = self._mut_epoch
        return tuple(slab for slab in self._slabs if slab is not None)

    def enroll(
        self,
        sid: str,
        vec: Any,
        *,
        role_key: Optional[str] = None,
    ) -> bool:
        """Deterministically quantize ``vec`` to Q15 and enroll ``sid`` into its Epoch-0 cell."""
        key_sid = _string(sid)
        role = f"skill_role:{key_sid}" if role_key is None else _string(role_key)
        x = quantize_q15(vec, self.dim)
        x_f64 = x.astype(np.float64)
        ps = np.rint(self._poles_f64 @ x_f64).astype(np.int64)
        cell = int(np.argmax(ps))
        proj = int(ps[cell])
        r2 = dot_q15(x, x)
        item = _FixedAnchorItem(
            sid=key_sid,
            role=role,
            x=x,
            cell=cell,
            projection=proj,
            r2=r2,
        )
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            if key_sid in self._items or role in self._role_to_sid:
                return False
            ok, _ = self.cstar.enroll(key_sid, role_key=role)
            if not ok:
                return False
            self._items[key_sid] = item
            self._role_to_sid[role] = key_sid
            self._cell_sids[cell].add(key_sid)
            self._cell_dirty[cell] = True
            self._mut_epoch += 1
            self._synced_cstar_rev = self.cstar.revision
            return True

    def enroll_batch(
        self,
        sids: Sequence[str],
        vectors: Any,
        *,
        role_keys: Optional[Sequence[Optional[str]]] = None,
    ) -> List[bool]:
        """Batch-enroll ``(sids, vectors)`` with vectorized exact Q15 quantization & pole routing.

        Produces bit-identical index state and canonical digest to sequential ``enroll()``.
        """
        n = len(sids)
        if role_keys is not None and len(role_keys) != n:
            raise ValueError("role_keys length must match sids length")
        clean_sids = [_string(s) for s in sids]
        clean_roles = [
            f"skill_role:{clean_sids[i]}"
            if role_keys is None or role_keys[i] is None
            else _string(role_keys[i])
            for i in range(n)
        ]
        if n == 0:
            return []

        q_mat = _quantize_q15_batch(np.asarray(vectors), self.dim)
        if q_mat.shape[0] != n:
            raise ValueError("vectors row count must match sids length")

        cells = np.empty(n, dtype=np.int64)
        projs = np.empty(n, dtype=np.int64)
        r2s = np.empty(n, dtype=np.int64)
        chunk = 4096
        poles_t = self._poles_f64.T
        for start in range(0, n, chunk):
            stop = min(n, start + chunk)
            xf = q_mat[start:stop].astype(np.float64)
            ps = np.rint(xf @ poles_t).astype(np.int64)
            c_idx = np.argmax(ps, axis=1)
            cells[start:stop] = c_idx
            projs[start:stop] = ps[np.arange(stop - start), c_idx]
            r2s[start:stop] = np.rint(np.einsum("ij,ij->i", xf, xf)).astype(np.int64)

        results: List[bool] = []
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            any_added = False
            for i in range(n):
                sid = clean_sids[i]
                role = clean_roles[i]
                if sid in self._items or role in self._role_to_sid:
                    results.append(False)
                    continue
                ok, _ = self.cstar.enroll(sid, role_key=role)
                if not ok:
                    results.append(False)
                    continue
                row_x = q_mat[i].copy()
                row_x.setflags(write=False)
                cell = int(cells[i])
                self._items[sid] = _FixedAnchorItem(
                    sid=sid,
                    role=role,
                    x=row_x,
                    cell=cell,
                    projection=int(projs[i]),
                    r2=int(r2s[i]),
                )
                self._role_to_sid[role] = sid
                self._cell_sids[cell].add(sid)
                self._cell_dirty[cell] = True
                any_added = True
                results.append(True)
            if any_added:
                self._mut_epoch += 1
            self._synced_cstar_rev = self.cstar.revision
        return results

    def hot_excise(self, sid: str) -> bool:
        """Exact sticky unlearning of ``sid`` from C* and its immutable Epoch-0 cell."""
        key_sid = _string(sid)
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            item = self._items.pop(key_sid, None)
            self.cstar.excise(key_sid)
            if item is not None:
                if self._role_to_sid.get(item.role) == key_sid:
                    del self._role_to_sid[item.role]
                self._cell_sids[item.cell].discard(key_sid)
                self._cell_dirty[item.cell] = True
                self._mut_epoch += 1
            self._synced_cstar_rev = self.cstar.revision
            return item is not None

    def reconcile(self) -> None:
        """Explicitly synchronize against any out-of-band C* audit updates."""
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()

    def retrieve(
        self,
        query: Any,
        top_k: int = 10,
        exact: bool = True,
        n_probe: Optional[int] = None,
    ) -> List[Tuple[str, int]]:
        """Retrieve ``top_k`` ``(sid, exact_q15_dot_int64)`` pairs sorted by ``(-score, sid)``.

        - ``exact=True`` (default): 100% exact recall via integer Cauchy-Schwarz cell and
          sub-block pruning plus 0-ULP bit-exact ``binary64`` DGEMV.
        - ``exact=False, n_probe=P``: probes strictly the top-``P`` cells ranked by
          ``(-chord_bound, pole_index)``, maintaining exact ``Hot == Cold`` (``DelSHA == 0``).
        """
        hits, _ = self.retrieve_with_stats(query, top_k=top_k, exact=exact, n_probe=n_probe)
        return hits

    def retrieve_with_stats(
        self,
        query: Any,
        *,
        top_k: int = 10,
        exact: bool = True,
        n_probe: Optional[int] = None,
    ) -> Tuple[List[Tuple[str, int]], Dict[str, Any]]:
        """Retrieve top-k results alongside exact cell/block pruning telemetry."""
        if type(top_k) is not int or top_k < 0:
            raise ValueError("top_k must be non-negative int")
        if type(exact) is not bool:
            raise ValueError("exact must be bool")
        if n_probe is not None and (type(n_probe) is not int or n_probe < 1):
            raise ValueError("n_probe must be positive int or None")

        q = quantize_q15(query, self.dim)
        q_f64 = q.astype(np.float64)
        q2 = dot_q15(q, q)
        angles = np.rint(self._poles_f64 @ q_f64).astype(np.int64)

        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            active_slabs = self._ensure_slabs_locked()
            n_live = len(self._items)

        stats: Dict[str, Any] = {
            "mode": "exact" if exact else "fixed_anchor_ann",
            "n_live": n_live,
            "cells_total": len(self.poles),
            "cells_nonempty": len(active_slabs),
            "cells_probed": 0,
            "cells_pruned": 0,
            "blocks_probed": 0,
            "blocks_pruned": 0,
            "dots_computed": 0,
        }
        if top_k == 0 or not active_slabs:
            return [], stats

        top: List[Tuple[int, str]] = []
        norms = self._pole_norms

        if exact:
            ranked_cells: List[Tuple[int, str, int, _CellSlab]] = []
            for slab in active_slabs:
                cid = slab.cell_id
                u = chord_bound(int(angles[cid]), norms[cid], q2, slab.max_r2, slab.min_p, slab.max_p)
                ranked_cells.append((-u, slab.min_sid, cid, slab))
            ranked_cells.sort(key=lambda t: (t[0], t[1], t[2]))

            for idx_cell, (neg_u, cell_min_sid, cid, slab) in enumerate(ranked_cells):
                if len(top) == top_k and (neg_u, cell_min_sid) >= top[-1]:
                    rem = ranked_cells[idx_cell:]
                    stats["cells_pruned"] += len(rem)
                    stats["blocks_pruned"] += sum(len(item[3].blocks) for item in rem)
                    break

                stats["cells_probed"] += 1
                a_j = int(angles[cid])
                c_j = norms[cid]
                blocks = slab.blocks
                block_iter = reversed(blocks) if a_j >= 0 else iter(blocks)
                multi_block = len(blocks) > 1
                for blk in block_iter:
                    if multi_block and len(top) == top_k:
                        bu = chord_bound(a_j, c_j, q2, blk.max_r2, blk.min_p, blk.max_p)
                        if (-bu, blk.min_sid) >= top[-1]:
                            stats["blocks_pruned"] += 1
                            continue
                    stats["blocks_probed"] += 1
                    sub_f64 = slab.vectors_i16[blk.start:blk.stop].astype(np.float64)
                    scores = np.rint(sub_f64 @ q_f64).astype(np.int64)
                    stats["dots_computed"] += int(scores.size)
                    _merge_block_scores(top, top_k, scores, slab.sids, blk.start)
        else:
            probe_limit = (
                n_probe
                if n_probe is not None
                else min(len(active_slabs), max(1, int(math.isqrt(len(self.poles)))))
            )
            ann_cells: List[Tuple[int, int, _CellSlab]] = []
            for slab in active_slabs:
                cid = slab.cell_id
                u = chord_bound(int(angles[cid]), norms[cid], q2, slab.max_r2, slab.min_p, slab.max_p)
                ann_cells.append((-u, cid, slab))
            ann_cells.sort(key=lambda t: (t[0], t[1]))
            selected = ann_cells[:probe_limit]
            stats["cells_pruned"] = len(ann_cells) - len(selected)
            stats["blocks_pruned"] = sum(len(item[2].blocks) for item in ann_cells[probe_limit:])

            for neg_u, cid, slab in selected:
                if len(top) == top_k and (neg_u, slab.min_sid) >= top[-1]:
                    stats["cells_pruned"] += 1
                    stats["blocks_pruned"] += len(slab.blocks)
                    continue
                stats["cells_probed"] += 1
                a_j = int(angles[cid])
                c_j = norms[cid]
                blocks = slab.blocks
                block_iter = reversed(blocks) if a_j >= 0 else iter(blocks)
                multi_block = len(blocks) > 1
                for blk in block_iter:
                    if multi_block and len(top) == top_k:
                        bu = chord_bound(a_j, c_j, q2, blk.max_r2, blk.min_p, blk.max_p)
                        if (-bu, blk.min_sid) >= top[-1]:
                            stats["blocks_pruned"] += 1
                            continue
                    stats["blocks_probed"] += 1
                    sub_f64 = slab.vectors_i16[blk.start:blk.stop].astype(np.float64)
                    scores = np.rint(sub_f64 @ q_f64).astype(np.int64)
                    stats["dots_computed"] += int(scores.size)
                    _merge_block_scores(top, top_k, scores, slab.sids, blk.start)

        return [(sid, -neg_sc) for neg_sc, sid in top], stats

    def canonical_digest(self) -> str:
        """Order-independent canonical SHA-256 over immutable poles and per-cell slabs."""
        with self._lock, self.cstar._lock:
            self._sync_cstar_locked()
            self._ensure_slabs_locked()
            h = hashlib.sha256(b"Jubilee-FixedAnchorChordIndex-v1\0")

            def frame(blob: bytes) -> None:
                h.update(len(blob).to_bytes(8, "big"))
                h.update(blob)

            frame(struct.pack(">QQQ", self.dim, len(self.poles), self._block_size))
            frame(self.poles.astype("<i2", copy=False).tobytes())
            frame(struct.pack(">Q", len(self._items)))
            for cid, slab in enumerate(self._slabs):
                if slab is None:
                    frame(struct.pack(">QQ", cid, 0))
                    continue
                frame(
                    struct.pack(
                        ">QQqqQ",
                        cid,
                        len(slab.sids),
                        slab.min_p,
                        slab.max_p,
                        slab.max_r2,
                    )
                )
                for sid in slab.sids:
                    item = self._items[sid]
                    frame(sid.encode("utf8"))
                    frame(item.role.encode("utf8"))
                    frame(struct.pack(">qQ", item.projection, item.r2))
                frame(slab.vectors_i16.astype("<i2", copy=False).tobytes())
            return h.hexdigest()


__all__ = [
    "Q15_SCALE",
    "Q15_SCALE_SQ",
    "S",
    "S2",
    "MAX_DIM",
    "DEFAULT_SLAB_BLOCK_SIZE",
    "quantize_q15",
    "quantize",
    "dot_q15",
    "dot",
    "chord_bound",
    "chord",
    "make_epoch0_poles",
    "ChordHybridMemory",
    "FixedAnchorChordIndex",
]
