"""Jubilee v2.0 — Dyadic Token-Level Likelihood-Ratio Own-Route Gating (`TokenIndex`).

Exact integer Huffman/dyadic generative log-likelihood-ratio estimator over causal token-category
traces (`0` floating-point logarithms, exact Kraft code completeness `sum 2^{-l_g} == 1`, and
exact prefix upper-bound pruning matching `scan=True` bit-for-bit).

Zero `assert` statements (`python -O` safe) and 100% pure-NumPy + stdlib at import time.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop, heappush
import hashlib
import struct
from typing import Any, List, Optional, Sequence, Tuple

import numpy as np

from .router_v4 import MAX, _dot, _frame, _freeze, rank_cut


def _integer(x: Any, lo: int, hi: int) -> int:
    if type(x) is not int or not lo <= x <= hi:
        raise ValueError("bad integer")
    return x


def _log_floor(a: int, b: int) -> int:
    """Exact `floor(log2(a / b))` for integers `a >= b > 0` without floating-point arithmetic."""
    s = a.bit_length() - b.bit_length()
    return s - int(a < (b << s))


def _depths(weights: Sequence[Any]) -> List[int]:
    pool: List[Tuple[int, Tuple[int, ...]]] = [(int(v), (i,)) for i, v in enumerate(weights)]
    heapify(pool)
    depth = [0] * len(pool)
    while len(pool) > 1:
        a, left = heappop(pool)
        b, right = heappop(pool)
        for i in left + right:
            depth[i] += 1
        heappush(pool, (a + b, left + right))
    return depth


@dataclass(frozen=True)
class Trace:
    bins: bytes
    common: int
    policy: bytes


class TokenModel:
    """Causal context-by-category dyadic likelihood-ratio encoder fixed at Epoch-0 (`W0`)."""

    def __init__(self, contexts: int, groups: int, feature_id: str) -> None:
        self.c = _integer(contexts, 1, 256)
        self.g = _integer(groups, 2, 128)
        self.d = _integer(contexts * groups, 2, 1024)
        self.policy = hashlib.sha256(
            b"dyadic-v1" + struct.pack("<HH", self.c, self.g) + _frame(feature_id)
        ).digest()

    def trace(self, events: Sequence[Tuple[int, int, int, int]]) -> Trace:
        counts = [0] * self.d
        inverse_num, inverse_den = 1, 1
        for step, (c, g, a, b) in enumerate(events):
            if step >= 127:
                raise ValueError("horizon exceeded")
            _integer(c, 0, self.c - 1)
            _integer(g, 0, self.g - 1)
            _integer(b, 2, 2**63)
            _integer(a, 1, b - 1)
            counts[c * self.g + g] += 1
            inverse_num *= b
            inverse_den *= a
        if inverse_num == 1:
            raise ValueError("empty trace")
        return Trace(bytes(counts), _log_floor(inverse_num, inverse_den), self.policy)

    def matrix(self, traces: Sequence[Trace]) -> np.ndarray:
        for t in traces:
            if (
                not isinstance(t, Trace)
                or type(t.bins) is not bytes
                or t.policy != self.policy
                or len(t.bins) != self.d
                or not 1 <= sum(t.bins) <= 127
            ):
                raise ValueError("foreign or invalid trace")
            _integer(t.common, 0, 127 * 63)
        return np.frombuffer(b"".join(t.bins for t in traces), np.uint8).reshape(len(traces), self.d)

    def fit(self, own: Sequence[Trace]) -> np.ndarray:
        if not 1 <= len(own) <= 2**31:
            raise ValueError("empty or excessive own split")
        counts = self.matrix(own).sum(0, dtype=np.int64).reshape(self.c, self.g) + 1
        lengths = np.array([_depths(row) for row in counts], dtype=np.int8)
        return -lengths.reshape(-1)


@dataclass(frozen=True)
class TokenSlot:
    skill_id: str
    epoch: bytes
    coeff: bytes
    cut: int

    def wire(self) -> bytes:
        return (
            _frame(self.skill_id)
            + self.epoch
            + struct.pack("<iH", self.cut, len(self.coeff))
            + self.coeff
        )


class TokenEpoch:
    def __init__(
        self,
        model: TokenModel,
        calibration: Sequence[Trace],
        alpha: Fraction,
        *,
        require_e: bool = False,
    ) -> None:
        if (
            not calibration
            or not isinstance(alpha, Fraction)
            or not 0 < alpha <= 1
            or type(require_e) is not bool
        ):
            raise ValueError("invalid budget or calibration")
        self.model = model
        self.x = _freeze(model.matrix(calibration).astype(np.float32))
        self.b = _freeze(np.array([t.common for t in calibration], dtype="<i8"))
        self.t = int(alpha * (len(calibration) + 1))
        level = ((alpha.denominator - 1) // alpha.numerator).bit_length()
        self.floor = min(MAX, level - 1) if require_e else -MAX
        self.identity = hashlib.sha256(
            model.policy
            + _frame(str(alpha))
            + bytes([require_e])
            + self.x.astype("u1").tobytes()
            + self.b.tobytes()
        ).digest()

    def fit_slot(self, skill_id: str, own: Sequence[Trace]) -> TokenSlot:
        v = self.model.fit(own)
        cut = rank_cut(_dot(self.x, v.astype(np.float32)) + self.b, self.t)
        slot = TokenSlot(skill_id, self.identity, v.tobytes(), max(cut, self.floor))
        slot.wire()
        return slot


class TokenIndex:
    def __init__(self, epoch: TokenEpoch, slots: Sequence[TokenSlot]) -> None:
        self.model = epoch.model
        active = sorted(slots, key=lambda s: s.skill_id)
        self.ids = tuple(s.skill_id for s in active)
        if len(set(self.ids)) != len(active):
            raise ValueError("duplicate ID")
        h = hashlib.sha256(epoch.identity)
        coeff_chunks: List[bytes] = []
        for s in active:
            if type(s.coeff) is not bytes:
                raise ValueError("TokenSlot.coeff must be strict bytes (wide buffers forbidden).")
            if s.epoch != epoch.identity or len(s.coeff) != self.model.d:
                raise ValueError("foreign slot")
            _integer(s.cut, -MAX, MAX)
            h.update(s.wire())
            coeff_chunks.append(s.coeff)
        self.digest = h.hexdigest()
        self.cuts = _freeze(np.array([max(0, s.cut) for s in active], np.int64))
        raw_blob = b"".join(coeff_chunks)
        if len(raw_blob) != len(active) * self.model.d:
            raise ValueError("TokenIndex coefficient byte width mismatch.")
        a = np.frombuffer(raw_blob, np.int8).reshape(len(active), self.model.d)
        if len(active) and (a.max() > -1 or a.min() < -127):
            raise ValueError("invalid code lengths")
        for row in a.reshape(-1, self.model.g):
            if sum(1 << (127 + int(w)) for w in row) != 1 << 127:
                raise ValueError("incomplete code")
        # Recompute and verify each slot's exact rank & evidence gate against frozen `epoch` (`VF-0333`)!
        a_f32 = _freeze(a.astype(np.float32))
        for idx, s in enumerate(active):
            expected_cut = max(rank_cut(_dot(epoch.x, a_f32[idx]) + epoch.b, epoch.t), epoch.floor)
            if s.cut != expected_cut:
                raise ValueError(
                    f"TokenSlot {s.skill_id!r} cut={s.cut} contradicts frozen epoch rank/evidence gate {expected_cut}."
                )
        self.a = a_f32

    def lookup(self, trace: Trace, *, raw: bool = False, scan: bool = False) -> Optional[str]:
        if type(raw) is not bool or type(scan) is not bool:
            raise ValueError("strict flags")
        q = self.model.matrix([trace])[0].astype(np.float32)
        if not self.ids:
            return None
        if scan:
            rows = np.arange(len(self.ids))
        else:
            p = self.model.d // 2
            ub = _dot(self.a[:, :p], q[:p]) + trace.common - int(q[p:].sum())
            possible = np.ones(len(ub), bool) if raw else ub > self.cuts
            if not possible.any():
                return None
            j = int(np.argmax(np.where(possible, ub, -MAX)))
            inc = int(self.a[j] @ q) + trace.common
            if raw or inc > self.cuts[j]:
                possible &= ub >= inc
            rows = np.flatnonzero(possible)
        vals = _dot(self.a[rows], q) + trace.common
        if not raw:
            vals[vals <= self.cuts[rows]] = -MAX
        ix = int(vals.argmax())
        return None if vals[ix] == -MAX else self.ids[int(rows[ix])]
