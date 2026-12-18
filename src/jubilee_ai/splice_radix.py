# SPDX-License-Identifier: Apache-2.0
"""D05 SPLICE Compressed Binary Merkle Radix Tree × D06 PORTICO Dual-Tree Proof Envelope.

Provides:
  - Canonical, order-independent, MSB-first compressed 256-bit binary Merkle radix tree
    (`Tip`, `Fork`, `ShardSummary`, `splice_patch`, `splice_cold`, `splice_prove`,
    `splice_verify`, `splice_top_tree`, `splice_distributed_proof`).
  - Single-witness two-root deletion proofs (`deleted_root` parameter in `splice_verify`),
    verified formally in `lean/JubileeSpliceD05.lean` (`deleteProof`, `deleteSingleton`,
    `canonical`, `graftCanonical`, `absent`).
  - Sequential batch/cascade deletion proof chains (`splice_prove_batch_delete`,
    `splice_verify_batch_delete`).
  - Fused `SPLICE × PORTICO` Dual-Tree Cryptographic Envelope (`SpliceDualTreeProof`,
    `build_dual_tree_deletion_proof`, `verify_dual_tree_deletion_proof`) binding live-tree
    deletion (`old_live -> new_live`) AND symmetric reverse dead-tree tombstone insertion
    (`new_dead -> old_dead`) under a single RFC 8032 Ed25519 signature (`~1.1-1.4 KiB`
    at `N = 2,000`, `O(log N)` update, `< 100 us` offline verification).

Zero `assert` statements (`python -O -B` safe). All wire integers are big-endian.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from hashlib import sha256
import hmac
from struct import pack, unpack_from
from typing import Callable, Iterator, Mapping, Optional, Sequence, Tuple, Union

from ._ed25519 import ed25519_public_key, ed25519_sign, ed25519_verify

SPLICE_KEY_SPACE: int = 1 << 256
SPLICE_EMPTY_HASH: bytes = sha256(b"\x00").digest()
SPLICE_BLOCKED_VALUE: bytes = sha256(b"JUBILEE-SPLICE-BLOCKED-V1\x00").digest()
SPLICE_DUAL_TREE_MAGIC: bytes = b"SP02"
SPLICE_DUAL_TREE_DOMAIN_TAG: bytes = b"JUBILEE-SPLICE-PORTICO-V1\x00"
_MAX_PROOF_BYTES: int = 72 + 33 * 256
_MAX_DOMAIN_TAG_BYTES: int = 128


def _is_digest32(value: object) -> bool:
    return type(value) is bytes and len(value) == 32


def _require_digest32(value: object, name: str) -> bytes:
    if not _is_digest32(value):
        raise ValueError(f"{name} must be exactly 32 raw bytes.")
    return value  # type: ignore[return-value]


def _require_key_int(k: object, name: str = "key") -> int:
    if type(k) is not int or not (0 <= k < SPLICE_KEY_SPACE):
        raise ValueError(f"{name} must be an int in [0, 2^256).")
    return k


def _require_u64(i: object, name: str = "value") -> int:
    if type(i) is not int or not (0 <= i < (1 << 64)):
        raise ValueError(f"{name} must be an int in [0, 2^64).")
    return i


def _sha256(blob: bytes) -> bytes:
    return sha256(blob).digest()


def splice_u64(i: int) -> bytes:
    """Encode an unsigned 64-bit integer in canonical big-endian wire order."""
    return pack(">Q", _require_u64(i, "u64"))


def splice_frame(b: bytes) -> bytes:
    """Length-prefixed big-endian framing `u64(len(b)) || b`."""
    if type(b) is not bytes:
        raise ValueError("expected bytes for splice_frame")
    return splice_u64(len(b)) + b


def splice_text(s: str) -> bytes:
    """Strict UTF-8 length-prefixed framing rejecting non-str and lone surrogates."""
    if type(s) is not str:
        raise ValueError("expected strict str")
    try:
        raw = s.encode("utf-8", errors="strict")
    except UnicodeEncodeError as exc:
        raise ValueError(f"invalid UTF-8 string: {exc}") from exc
    return splice_frame(raw)


def splice_key(item_id: str) -> int:
    """Domain-separated 256-bit SPLICE key integer derived from a non-empty UTF-8 item ID."""
    if type(item_id) is not str or not item_id:
        raise ValueError("item_id must be a non-empty strict str")
    return int.from_bytes(_sha256(b"\x10" + splice_text(item_id)), "big")


def splice_key_from_bytes(raw_key: bytes) -> int:
    """Domain-separated 256-bit SPLICE key integer derived from non-empty opaque bytes."""
    if type(raw_key) is not bytes or not raw_key:
        raise ValueError("raw_key must be non-empty bytes")
    return int.from_bytes(_sha256(b"\x14" + splice_frame(raw_key)), "big")


def splice_key_bytes(k: int) -> bytes:
    """Encode a 256-bit key integer as 32 big-endian bytes."""
    return _require_key_int(k).to_bytes(32, "big")


def splice_role(role_name: str) -> bytes:
    """Domain-separated 32-byte role digest derived from a non-empty UTF-8 role key."""
    if type(role_name) is not str or not role_name:
        raise ValueError("role_name must be a non-empty strict str")
    return _sha256(b"\x11" + splice_text(role_name))


def splice_tree_config(config_digest: bytes, kind: bytes) -> bytes:
    """Derive a domain-separated 32-byte tree config digest for `kind` (e.g. `b'L'` vs `b'D'`)."""
    cfg = _require_digest32(config_digest, "config_digest")
    if type(kind) is not bytes or not kind or len(kind) > 32:
        raise ValueError("kind must be non-empty bytes (<= 32 bytes)")
    return _sha256(b"\x12" + splice_frame(kind) + cfg)


def splice_leaf_hash(k: int, v: bytes) -> bytes:
    """Canonical SPLICE leaf digest `SHA256(0x01 || K(k) || v)`."""
    return _sha256(b"\x01" + splice_key_bytes(k) + _require_digest32(v, "leaf value"))


def splice_fork_hash(i: int, left_h: bytes, right_h: bytes) -> bytes:
    """Canonical SPLICE internal fork digest `SHA256(0x02 || byte(i) || left_h || right_h)`."""
    if type(i) is not int or not (0 <= i < 256):
        raise ValueError("fork bit index must be an int in [0, 255]")
    return _sha256(
        bytes((2, i))
        + _require_digest32(left_h, "left_h")
        + _require_digest32(right_h, "right_h")
    )


def splice_seal(cfg: bytes, n: int, h: bytes) -> bytes:
    """Seal tree root with domain config and leaf count: `SHA256(0x03 || cfg || u64(n) || h)`."""
    return _sha256(
        b"\x03"
        + _require_digest32(cfg, "cfg")
        + splice_u64(n)
        + _require_digest32(h, "root hash")
    )


@dataclass(frozen=True, slots=True)
class Tip:
    """Immutable leaf node in a compressed 256-bit MSB-first binary Merkle radix tree."""

    lo: int
    v: bytes
    slot: int
    h: bytes
    i: int = 256
    n: int = 1


@dataclass(frozen=True, slots=True)
class Fork:
    """Immutable internal branch node at global MSB bit index `i` (`0 <= i <= 255`)."""

    lo: int
    i: int
    left: "SpliceNode"
    right: "SpliceNode"
    h: bytes
    n: int


@dataclass(frozen=True, slots=True)
class ShardSummary:
    """Immutable shard root summary for zero-overhead canonical subtree grafting."""

    lo: int
    i: int
    n: int
    h: bytes


SpliceNode = Union[Tip, Fork, ShardSummary]
SpliceTree = Optional[Union[Tip, Fork]]


def splice_tip(k: int, v: bytes, slot: int = 0) -> Tip:
    """Construct a validated immutable `Tip` leaf node."""
    ki = _require_key_int(k, "key")
    vb = _require_digest32(v, "value")
    if type(slot) is not int or slot < 0:
        raise ValueError("slot must be a non-negative strict int")
    return Tip(ki, vb, slot, splice_leaf_hash(ki, vb))


def splice_fork(
    i: int,
    left: Optional[SpliceNode],
    right: Optional[SpliceNode],
) -> Optional[SpliceNode]:
    """Canonical path-compressing join (`empty` collapses to sibling; non-empty builds `Fork`)."""
    if left is None:
        return right
    if right is None:
        return left
    return Fork(left.lo, i, left, right, splice_fork_hash(i, left.h, right.h), left.n + right.n)


def splice_root(cfg: bytes, t: Optional[SpliceNode]) -> bytes:
    """Compute the sealed 32-byte SPLICE root commitment for tree `t` (or empty tree `None`)."""
    if t is None:
        return splice_seal(cfg, 0, SPLICE_EMPTY_HASH)
    return splice_seal(cfg, t.n, t.h)


def splice_patch(t: SpliceTree, delta: Mapping[int, Optional[Tip]]) -> SpliceTree:
    """Apply a batch of distinct `key -> Tip | None` updates in one `O(|delta| log N)` pass."""
    if not delta:
        return t
    validated: dict[int, Optional[Tip]] = {}
    for raw_k, raw_val in delta.items():
        ki = _require_key_int(raw_k, "delta key")
        if raw_val is not None:
            if type(raw_val) is not Tip or raw_val.lo != ki:
                raise ValueError("delta value must be None or a Tip matching its key")
        validated[ki] = raw_val
    ks = sorted(validated)

    def walk(old: SpliceTree, a: int, b: int) -> SpliceTree:
        if a == b:
            return old
        lo, hi = ks[a], ks[b - 1]
        i = 256 - (lo ^ hi).bit_length()
        if old is not None:
            i = min(i, old.i, 256 - (lo ^ old.lo).bit_length())
        if i == 256:
            return validated[lo]
        bit = 1 << (255 - i)
        cut = (lo & -bit) | bit
        m = bisect_left(ks, cut, a, b)
        if isinstance(old, Fork) and old.i == i:
            left: SpliceTree = old.left  # type: ignore[assignment]
            right: SpliceTree = old.right  # type: ignore[assignment]
        elif old is None or (old.lo & bit):
            left, right = None, old
        else:
            left, right = old, None
        return splice_fork(i, walk(left, a, m), walk(right, m, b))  # type: ignore[return-value]

    return walk(t, 0, len(ks))


def splice_cold(tips: Sequence[Tip]) -> SpliceTree:
    """Independent order-invariant cold tree construction (no mutation or `splice_patch`)."""
    if not tips:
        return None
    for x in tips:
        if type(x) is not Tip:
            raise ValueError("splice_cold expects a sequence of Tip instances")
    if len(tips) == 1:
        return tips[0]
    xs = [x.lo for x in tips]
    d = (min(xs) ^ max(xs)).bit_length()
    if not d:
        raise ValueError("duplicate key in splice_cold")
    left_items: list[Tip] = []
    right_items: list[Tip] = []
    shift = d - 1
    for x in tips:
        if (x.lo >> shift) & 1:
            right_items.append(x)
        else:
            left_items.append(x)
    return splice_fork(256 - d, splice_cold(left_items), splice_cold(right_items))  # type: ignore[return-value]


def splice_leaves(t: SpliceTree) -> Iterator[Tip]:
    """Yield all `Tip` leaves of `t` in canonical ascending 256-bit key order."""
    if isinstance(t, Fork):
        yield from splice_leaves(t.left)  # type: ignore[arg-type]
        yield from splice_leaves(t.right)  # type: ignore[arg-type]
    elif isinstance(t, Tip):
        yield t


def splice_find(t: SpliceTree, k: int) -> Optional[Tip]:
    """Look up exact 256-bit key `k` in `O(log N)`."""
    ki = _require_key_int(k)
    cur: Optional[SpliceNode] = t
    while isinstance(cur, Fork):
        cur = cur.right if (ki >> (255 - cur.i)) & 1 else cur.left
    if isinstance(cur, Tip) and cur.lo == ki:
        return cur
    return None


def splice_prove(t: SpliceTree, k: int) -> bytes:
    """Generate a compact compressed SPLICE inclusion/absence/two-root wire proof.

    Wire format:
      - Empty tree: `u64(0)` (8 bytes).
      - Non-empty tree: `u64(n) || K(terminal.lo) || terminal.v || (byte(i) || sibling_h)*`.
    """
    ki = _require_key_int(k)
    if t is None:
        return splice_u64(0)
    out = bytearray()
    n = t.n
    cur: SpliceNode = t
    while isinstance(cur, Fork):
        out.append(cur.i)
        if ki & (1 << (255 - cur.i)):
            out.extend(cur.left.h)
            cur = cur.right
        else:
            out.extend(cur.right.h)
            cur = cur.left
    if not isinstance(cur, Tip):
        raise ValueError("splice_prove requires a materialized Tip/Fork tree")
    return splice_u64(n) + splice_key_bytes(cur.lo) + cur.v + bytes(out)


def splice_verify(
    cfg: bytes,
    expected: bytes,
    k: int,
    value: Optional[bytes],
    proof: bytes,
    *,
    deleted_root: Optional[bytes] = None,
) -> bool:
    """Verify a SPLICE inclusion (`value != None`), absence (`value is None`), or exact
    singleton two-root edit (`value != None` and `deleted_root != None`) proof.

    Symmetric duality:
      - Live deletion: `splice_verify(cfg_live, old_live, k, v, prove(old_live, k), deleted_root=new_live)`
      - Dead insertion: `splice_verify(cfg_dead, new_dead, k, blocked, prove(new_dead, k), deleted_root=old_dead)`

    Fail-closed: returns `False` on any malformed type, length, index order, or digest mismatch.
    """
    if not _is_digest32(cfg) or not _is_digest32(expected):
        return False
    if type(k) is not int or not (0 <= k < SPLICE_KEY_SPACE):
        return False
    if value is not None and not _is_digest32(value):
        return False
    if deleted_root is not None and not _is_digest32(deleted_root):
        return False
    if type(proof) is not bytes or len(proof) < 8 or len(proof) > _MAX_PROOF_BYTES:
        return False

    n = int.from_bytes(proof[:8], "big")
    if n == 0:
        return (
            len(proof) == 8
            and value is None
            and deleted_root is None
            and hmac.compare_digest(expected, splice_root(cfg, None))
        )

    if len(proof) < 72:
        return False
    m, tail = divmod(len(proof) - 72, 33)
    if tail != 0 or m < 0 or m >= n or (m == 0) != (n == 1):
        return False

    j = int.from_bytes(proof[8:40], "big")
    v = proof[40:72]
    if (j == k) != (value is not None):
        return False
    if value is not None and not hmac.compare_digest(v, value):
        return False

    h = splice_leaf_hash(j, v)
    prev = 256
    after: Optional[bytes] = None
    for p in range(len(proof) - 33, 71, -33):
        i = proof[p]
        sibling = proof[p + 1 : p + 33]
        bit = 1 << (255 - i)
        if i >= prev or ((j ^ k) & bit):
            return False
        prev = i
        right = bool(k & bit)
        h = splice_fork_hash(i, sibling, h) if right else splice_fork_hash(i, h, sibling)
        if deleted_root is not None:
            if after is None:
                after = sibling
            else:
                after = splice_fork_hash(i, sibling, after) if right else splice_fork_hash(i, after, sibling)

    if not hmac.compare_digest(splice_seal(cfg, n, h), expected):
        return False
    if deleted_root is None:
        return True
    if value is None:
        return False
    post_h = after if (m > 0 and after is not None) else SPLICE_EMPTY_HASH
    return hmac.compare_digest(splice_seal(cfg, n - 1, post_h), deleted_root)


def splice_top_tree(
    parts: Sequence[Optional[SpliceNode]],
    bits: int,
) -> Optional[SpliceNode]:
    """Graft `2^bits` prefix-partitioned shard trees into the exact global SPLICE tree."""
    if type(bits) is not int or not (0 <= bits <= 256) or len(parts) != (1 << bits):
        raise ValueError("invalid shard directory size for bits")
    level: list[Optional[SpliceNode]] = []
    shift = 256 - bits
    for index, t in enumerate(parts):
        if t is not None:
            if (bits > 0 and (t.lo >> shift) != index) or t.i < bits or t.n <= 0:
                raise ValueError("misrouted shard subtree")
            t = ShardSummary(t.lo, t.i, t.n, t.h)
        level.append(t)
    for i in reversed(range(bits)):
        level = [splice_fork(i, level[j], level[j + 1]) for j in range(0, len(level), 2)]
    return level[0]


def splice_distributed_proof(
    top: Optional[SpliceNode],
    k: int,
    parts: Sequence[SpliceTree],
    bits: int,
) -> bytes:
    """Assemble byte-identical global SPLICE proof from grafted `top` and local shard `parts`."""
    ki = _require_key_int(k)
    if type(bits) is not int or not (0 <= bits <= 256) or len(parts) != (1 << bits):
        raise ValueError("invalid shard directory size for bits")
    if top is None:
        return splice_u64(0)
    n = top.n
    path = bytearray()
    cur: SpliceNode = top
    while isinstance(cur, Fork):
        path.append(cur.i)
        if ki & (1 << (255 - cur.i)):
            path.extend(cur.left.h)
            cur = cur.right
        else:
            path.extend(cur.right.h)
            cur = cur.left
    shard_idx = (cur.lo >> (256 - bits)) if bits > 0 else 0
    actual = parts[shard_idx]
    if actual is None or (actual.h, actual.n) != (cur.h, cur.n):
        raise ValueError("mixed epoch or missing shard in splice_distributed_proof")
    local = splice_prove(actual, ki)
    return splice_u64(n) + local[8:72] + bytes(path) + local[72:]


@dataclass(frozen=True, slots=True)
class SpliceBatchStep:
    """Single step in a sequential cascade/batch SPLICE deletion proof chain."""

    key_int: int
    value_hash: bytes
    pre_root: bytes
    post_root: bytes
    proof: bytes


def splice_prove_batch_delete(
    cfg: bytes,
    tree: SpliceTree,
    keys: Sequence[int],
) -> Tuple[SpliceTree, Tuple[SpliceBatchStep, ...]]:
    """Sequentially delete every key in `keys`, emitting an unbroken two-root SPLICE proof chain."""
    _require_digest32(cfg, "cfg")
    if not keys:
        raise ValueError("keys must be non-empty for batch delete proof")
    seen: set[int] = set()
    ordered_keys: list[int] = []
    for raw_k in keys:
        ki = _require_key_int(raw_k, "batch key")
        if ki in seen:
            raise ValueError("duplicate key in splice_prove_batch_delete")
        seen.add(ki)
        ordered_keys.append(ki)

    cur_tree = tree
    cur_root = splice_root(cfg, cur_tree)
    steps: list[SpliceBatchStep] = []
    for ki in ordered_keys:
        found = splice_find(cur_tree, ki)
        if found is None:
            raise ValueError("cannot prove deletion of absent key")
        proof = splice_prove(cur_tree, ki)
        next_tree = splice_patch(cur_tree, {ki: None})
        next_root = splice_root(cfg, next_tree)
        steps.append(
            SpliceBatchStep(
                key_int=ki,
                value_hash=found.v,
                pre_root=cur_root,
                post_root=next_root,
                proof=proof,
            )
        )
        cur_tree = next_tree
        cur_root = next_root
    return cur_tree, tuple(steps)


def splice_verify_batch_delete(
    cfg: bytes,
    old_root: bytes,
    new_root: bytes,
    steps: Sequence[SpliceBatchStep],
) -> bool:
    """Verify an unbroken sequential batch/cascade deletion proof chain from `old_root` to `new_root`."""
    if not _is_digest32(cfg) or not _is_digest32(old_root) or not _is_digest32(new_root):
        return False
    if not steps:
        return False
    cur_root = old_root
    seen_keys: set[int] = set()
    for step in steps:
        if type(step) is not SpliceBatchStep:
            return False
        if type(step.key_int) is not int or step.key_int in seen_keys:
            return False
        seen_keys.add(step.key_int)
        if not _is_digest32(step.pre_root) or not _is_digest32(step.post_root):
            return False
        if not hmac.compare_digest(step.pre_root, cur_root):
            return False
        if not splice_verify(
            cfg,
            step.pre_root,
            step.key_int,
            step.value_hash,
            step.proof,
            deleted_root=step.post_root,
        ):
            return False
        cur_root = step.post_root
    return hmac.compare_digest(cur_root, new_root)


def _dual_tree_signing_header(
    *,
    domain_tag: bytes,
    config_digest: bytes,
    seq: int,
    old_live_root: bytes,
    new_live_root: bytes,
    old_dead_root: bytes,
    new_dead_root: bytes,
    key_hash: bytes,
    value_hash: bytes,
) -> bytes:
    if type(domain_tag) is not bytes or not (1 <= len(domain_tag) <= _MAX_DOMAIN_TAG_BYTES):
        raise ValueError("domain_tag must be 1..128 bytes")
    _require_digest32(config_digest, "config_digest")
    _require_u64(seq, "seq")
    if seq < 1:
        raise ValueError("seq must be >= 1")
    _require_digest32(old_live_root, "old_live_root")
    _require_digest32(new_live_root, "new_live_root")
    _require_digest32(old_dead_root, "old_dead_root")
    _require_digest32(new_dead_root, "new_dead_root")
    _require_digest32(key_hash, "key_hash")
    _require_digest32(value_hash, "value_hash")
    return (
        SPLICE_DUAL_TREE_MAGIC
        + pack(">H", len(domain_tag))
        + domain_tag
        + config_digest
        + splice_u64(seq)
        + old_live_root
        + new_live_root
        + old_dead_root
        + new_dead_root
        + key_hash
        + value_hash
    )


@dataclass(frozen=True, slots=True)
class SpliceDualTreeProof:
    """Compact Ed25519-signed dual-tree SPLICE deletion + tombstone-insertion envelope (`~1.1 KiB`).

    Simultaneously binds:
      1. `live_proof`: `old_live_root` HAS `(key_hash, value_hash)` AND erasing it produces `new_live_root`.
      2. `dead_proof`: `new_dead_root` HAS `(key_hash, blocked_value)` AND erasing it produces `old_dead_root`
         (proving `key_hash` was NOT previously tombstoned and IS now permanently locked in `new_dead_root`).
      3. `signature`: 64-byte RFC 8032 Ed25519 signature over the canonical domain-tagged header.
    """

    domain_tag: bytes
    config_digest: bytes
    seq: int
    old_live_root: bytes
    new_live_root: bytes
    old_dead_root: bytes
    new_dead_root: bytes
    key_hash: bytes
    value_hash: bytes
    live_proof: bytes
    dead_proof: bytes
    signature: bytes

    def signing_header(self) -> bytes:
        """Return canonical big-endian header bytes authenticated by the Ed25519 signature."""
        return _dual_tree_signing_header(
            domain_tag=self.domain_tag,
            config_digest=self.config_digest,
            seq=self.seq,
            old_live_root=self.old_live_root,
            new_live_root=self.new_live_root,
            old_dead_root=self.old_dead_root,
            new_dead_root=self.new_dead_root,
            key_hash=self.key_hash,
            value_hash=self.value_hash,
        )

    def to_bytes(self) -> bytes:
        """Serialize the complete signed dual-tree proof envelope to canonical wire bytes."""
        hdr = self.signing_header()
        if type(self.live_proof) is not bytes or not (8 <= len(self.live_proof) <= _MAX_PROOF_BYTES):
            raise ValueError("invalid live_proof bytes")
        if type(self.dead_proof) is not bytes or not (8 <= len(self.dead_proof) <= _MAX_PROOF_BYTES):
            raise ValueError("invalid dead_proof bytes")
        if type(self.signature) is not bytes or len(self.signature) != 64:
            raise ValueError("signature must be exactly 64 bytes")
        return (
            hdr
            + pack(">HH", len(self.live_proof), len(self.dead_proof))
            + self.live_proof
            + self.dead_proof
            + self.signature
        )

    @property
    def wire_bytes(self) -> int:
        """Exact serialized byte length of this signed proof envelope."""
        return (
            4
            + 2
            + len(self.domain_tag)
            + 32
            + 8
            + 6 * 32
            + 4
            + len(self.live_proof)
            + len(self.dead_proof)
            + 64
        )

    @classmethod
    def from_bytes(cls, wire: bytes) -> "SpliceDualTreeProof":
        """Strictly parse a canonical `SpliceDualTreeProof` wire envelope (zero trailing bytes)."""
        if type(wire) is not bytes:
            raise ValueError("wire must be raw bytes")
        if len(wire) < 4 + 2 + 1 + 32 + 8 + 6 * 32 + 4 + 8 + 8 + 64:
            raise ValueError("wire envelope too short")
        if wire[:4] != SPLICE_DUAL_TREE_MAGIC:
            raise ValueError("invalid SpliceDualTreeProof magic header")
        (dtag_len,) = unpack_from(">H", wire, 4)
        if not (1 <= dtag_len <= _MAX_DOMAIN_TAG_BYTES):
            raise ValueError("invalid domain_tag length")
        pos = 6
        end_fixed = pos + dtag_len + 32 + 8 + 6 * 32 + 4
        if len(wire) < end_fixed + 64:
            raise ValueError("wire envelope truncated")
        domain_tag = wire[pos : pos + dtag_len]
        pos += dtag_len
        config_digest = wire[pos : pos + 32]
        pos += 32
        (seq,) = unpack_from(">Q", wire, pos)
        pos += 8
        if seq < 1:
            raise ValueError("seq must be >= 1")
        old_live_root = wire[pos : pos + 32]
        pos += 32
        new_live_root = wire[pos : pos + 32]
        pos += 32
        old_dead_root = wire[pos : pos + 32]
        pos += 32
        new_dead_root = wire[pos : pos + 32]
        pos += 32
        key_hash = wire[pos : pos + 32]
        pos += 32
        value_hash = wire[pos : pos + 32]
        pos += 32
        lp_len, dp_len = unpack_from(">HH", wire, pos)
        pos += 4
        if not (8 <= lp_len <= _MAX_PROOF_BYTES) or not (8 <= dp_len <= _MAX_PROOF_BYTES):
            raise ValueError("invalid embedded SPLICE proof length")
        expected_total = pos + lp_len + dp_len + 64
        if len(wire) != expected_total:
            raise ValueError("wire envelope length mismatch")
        live_proof = wire[pos : pos + lp_len]
        pos += lp_len
        dead_proof = wire[pos : pos + dp_len]
        pos += dp_len
        signature = wire[pos : pos + 64]
        return cls(
            domain_tag=domain_tag,
            config_digest=config_digest,
            seq=seq,
            old_live_root=old_live_root,
            new_live_root=new_live_root,
            old_dead_root=old_dead_root,
            new_dead_root=new_dead_root,
            key_hash=key_hash,
            value_hash=value_hash,
            live_proof=live_proof,
            dead_proof=dead_proof,
            signature=signature,
        )


def build_dual_tree_deletion_proof(
    *,
    config_digest: bytes,
    seq: int,
    old_live_tree: SpliceTree,
    old_dead_tree: SpliceTree,
    key_int: int,
    signer: Optional[Callable[[bytes], bytes]] = None,
    seed32: Optional[bytes] = None,
    public_key: Optional[bytes] = None,
    domain_tag: bytes = SPLICE_DUAL_TREE_DOMAIN_TAG,
    blocked_value: bytes = SPLICE_BLOCKED_VALUE,
) -> Tuple[SpliceDualTreeProof, SpliceTree, SpliceTree]:
    """Construct and self-verify an `O(log N)` Ed25519-signed SPLICE dual-tree deletion envelope.

    Returns `(proof_envelope, new_live_tree, new_dead_tree)`.
    """
    cfg_d = _require_digest32(config_digest, "config_digest")
    seq_i = _require_u64(seq, "seq")
    if seq_i < 1:
        raise ValueError("seq must be >= 1")
    ki = _require_key_int(key_int, "key_int")
    blk = _require_digest32(blocked_value, "blocked_value")
    if (signer is None) == (seed32 is None):
        raise ValueError("provide exactly one of `signer` or `seed32`")

    live_tip = splice_find(old_live_tree, ki)
    if live_tip is None:
        raise ValueError("key_int is absent from old_live_tree")
    if splice_find(old_dead_tree, ki) is not None:
        raise ValueError("key_int is already tombstoned in old_dead_tree")

    cfg_live = splice_tree_config(cfg_d, b"L")
    cfg_dead = splice_tree_config(cfg_d, b"D")
    old_live_root = splice_root(cfg_live, old_live_tree)
    old_dead_root = splice_root(cfg_dead, old_dead_tree)

    live_proof = splice_prove(old_live_tree, ki)
    new_live_tree = splice_patch(old_live_tree, {ki: None})
    new_dead_tree = splice_patch(old_dead_tree, {ki: splice_tip(ki, blk, 0)})
    new_live_root = splice_root(cfg_live, new_live_tree)
    new_dead_root = splice_root(cfg_dead, new_dead_tree)

    # Symmetric reverse two-root proof: proving `key_int` in `new_dead_tree` simultaneously proves
    # `new_dead_root` HAS `(key_int, blocked_value)` AND `old_dead_root` DID NOT have `key_int`!
    dead_proof = splice_prove(new_dead_tree, ki)

    key_hash = splice_key_bytes(ki)
    header = _dual_tree_signing_header(
        domain_tag=domain_tag,
        config_digest=cfg_d,
        seq=seq_i,
        old_live_root=old_live_root,
        new_live_root=new_live_root,
        old_dead_root=old_dead_root,
        new_dead_root=new_dead_root,
        key_hash=key_hash,
        value_hash=live_tip.v,
    )

    pub_check: Optional[bytes] = public_key
    if signer is not None:
        sig = signer(header)
    else:
        raw_seed = _require_digest32(seed32, "seed32")
        sig = ed25519_sign(raw_seed, header)
        if pub_check is None:
            pub_check = ed25519_public_key(raw_seed)

    if type(sig) is not bytes or len(sig) != 64:
        raise ValueError("Ed25519 signature must be exactly 64 bytes")

    envelope = SpliceDualTreeProof(
        domain_tag=domain_tag,
        config_digest=cfg_d,
        seq=seq_i,
        old_live_root=old_live_root,
        new_live_root=new_live_root,
        old_dead_root=old_dead_root,
        new_dead_root=new_dead_root,
        key_hash=key_hash,
        value_hash=live_tip.v,
        live_proof=live_proof,
        dead_proof=dead_proof,
        signature=sig,
    )

    if pub_check is not None:
        if not verify_dual_tree_deletion_proof(
            envelope,
            public_key=pub_check,
            expected_domain_tag=domain_tag,
            expected_config_digest=cfg_d,
            expected_seq=seq_i,
            expected_old_live_root=old_live_root,
            expected_new_live_root=new_live_root,
            expected_old_dead_root=old_dead_root,
            expected_new_dead_root=new_dead_root,
            expected_key_int=ki,
            expected_value_hash=live_tip.v,
            blocked_value=blk,
        ):
            raise ValueError("newly constructed SpliceDualTreeProof failed self-verification")

    return envelope, new_live_tree, new_dead_tree


def verify_dual_tree_deletion_proof(
    proof: Union[SpliceDualTreeProof, bytes],
    *,
    public_key: bytes,
    expected_domain_tag: Optional[bytes] = None,
    expected_config_digest: Optional[bytes] = None,
    expected_seq: Optional[int] = None,
    expected_old_live_root: Optional[bytes] = None,
    expected_new_live_root: Optional[bytes] = None,
    expected_old_dead_root: Optional[bytes] = None,
    expected_new_dead_root: Optional[bytes] = None,
    expected_key_int: Optional[int] = None,
    expected_value_hash: Optional[bytes] = None,
    blocked_value: bytes = SPLICE_BLOCKED_VALUE,
) -> bool:
    """Fail-closed offline verification of a `SpliceDualTreeProof` (object or raw wire bytes).

    Verifies:
      1. Exact wire / structural validity and all caller-supplied pins (`expected_*`).
      2. Strict cofactorless RFC 8032 Ed25519 signature over canonical header.
      3. `live` SPLICE two-root transition: `old_live_root` HAS `(k, v)` -> `new_live_root` lacks `k`.
      4. `dead` SPLICE reverse two-root transition: `new_dead_root` HAS `(k, blocked)` -> `old_dead_root` lacks `k`.
    """
    try:
        if type(proof) is bytes:
            env = SpliceDualTreeProof.from_bytes(proof)
        elif type(proof) is SpliceDualTreeProof:
            env = proof
        else:
            return False

        if not _is_digest32(public_key) or not _is_digest32(blocked_value):
            return False
        if type(env.signature) is not bytes or len(env.signature) != 64:
            return False

        header = env.signing_header()

        if expected_domain_tag is not None:
            if type(expected_domain_tag) is not bytes or not hmac.compare_digest(
                env.domain_tag, expected_domain_tag
            ):
                return False
        if expected_config_digest is not None:
            if not _is_digest32(expected_config_digest) or not hmac.compare_digest(
                env.config_digest, expected_config_digest
            ):
                return False
        if expected_seq is not None:
            if type(expected_seq) is not int or env.seq != expected_seq:
                return False
        if expected_old_live_root is not None:
            if not _is_digest32(expected_old_live_root) or not hmac.compare_digest(
                env.old_live_root, expected_old_live_root
            ):
                return False
        if expected_new_live_root is not None:
            if not _is_digest32(expected_new_live_root) or not hmac.compare_digest(
                env.new_live_root, expected_new_live_root
            ):
                return False
        if expected_old_dead_root is not None:
            if not _is_digest32(expected_old_dead_root) or not hmac.compare_digest(
                env.old_dead_root, expected_old_dead_root
            ):
                return False
        if expected_new_dead_root is not None:
            if not _is_digest32(expected_new_dead_root) or not hmac.compare_digest(
                env.new_dead_root, expected_new_dead_root
            ):
                return False
        if expected_key_int is not None:
            if type(expected_key_int) is not int or not (0 <= expected_key_int < SPLICE_KEY_SPACE):
                return False
            if not hmac.compare_digest(env.key_hash, splice_key_bytes(expected_key_int)):
                return False
        if expected_value_hash is not None:
            if not _is_digest32(expected_value_hash) or not hmac.compare_digest(
                env.value_hash, expected_value_hash
            ):
                return False

        if not ed25519_verify(public_key, header, env.signature):
            return False

        cfg_live = splice_tree_config(env.config_digest, b"L")
        cfg_dead = splice_tree_config(env.config_digest, b"D")
        key_int = int.from_bytes(env.key_hash, "big")

        if not splice_verify(
            cfg_live,
            env.old_live_root,
            key_int,
            env.value_hash,
            env.live_proof,
            deleted_root=env.new_live_root,
        ):
            return False

        if not splice_verify(
            cfg_dead,
            env.new_dead_root,
            key_int,
            blocked_value,
            env.dead_proof,
            deleted_root=env.old_dead_root,
        ):
            return False

        return True
    except (ValueError, TypeError, OverflowError):
        return False


__all__ = [
    "Fork",
    "SPLICE_BLOCKED_VALUE",
    "SPLICE_DUAL_TREE_DOMAIN_TAG",
    "SPLICE_DUAL_TREE_MAGIC",
    "SPLICE_EMPTY_HASH",
    "SPLICE_KEY_SPACE",
    "ShardSummary",
    "SpliceBatchStep",
    "SpliceDualTreeProof",
    "SpliceNode",
    "SpliceTree",
    "Tip",
    "build_dual_tree_deletion_proof",
    "splice_cold",
    "splice_distributed_proof",
    "splice_find",
    "splice_fork",
    "splice_fork_hash",
    "splice_frame",
    "splice_key",
    "splice_key_bytes",
    "splice_key_from_bytes",
    "splice_leaf_hash",
    "splice_leaves",
    "splice_patch",
    "splice_prove",
    "splice_prove_batch_delete",
    "splice_role",
    "splice_root",
    "splice_seal",
    "splice_text",
    "splice_tip",
    "splice_top_tree",
    "splice_tree_config",
    "splice_u64",
    "splice_verify",
    "splice_verify_batch_delete",
    "verify_dual_tree_deletion_proof",
]
