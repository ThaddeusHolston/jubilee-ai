"""Plane 1 (D_audit): Append-only WAL, SHA-256 receipts, C* Two-Phase Semilattice, and Root Credentials.

Formal Lean 4.36.0 Lineage (`lean/JubileeAlgebraicArmor.lean`, `lean/JubileeV1Capstone.lean`,
`lean/MaxwellUnificationKernel.lean`, `lean/SR47SiliconCertification.lean`, `lean/LifelongJubileeTrack4.lean`):
  - Two-World split (`D_audit ->> D_serve`), sticky `C*` anti-shadowing & 4-state CRDT join (`Law 2`)
  - Prefix-free tagged canonical serialization functor (`Law 1`: `encTuple_injective`)
  - Single-shot epoch-bound consolidation nonces (`Law 6`: `epoch_nonce_replay_impossible`)
  - Experiment C.6 Atomic WAL Crash-Cut Dichotomy + Unconditional High-Water-Mark Anti-Rollback (`Law 5`)
  - Three-verb homeostatic fuel account (`HomeostaticFuelAccount`) & RevocabilityTier governance
"""

from __future__ import annotations

import hashlib
import hmac
import json
import math
import numbers
import os
import secrets
import struct
import sys
import threading
import time
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import TYPE_CHECKING, Any, Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

if __package__:
    from ._guards import (
        encode_typed_tlv,
        require_strict_int as _guards_require_strict_int,
        sha256_typed_tlv,
    )
else:
    import importlib.util as _importlib_util

    _g_path = Path(__file__).with_name("_guards.py")
    _g_spec = _importlib_util.spec_from_file_location("_jubilee_prod_guards", str(_g_path))
    if _g_spec is None or _g_spec.loader is None:
        raise ImportError(f"Unable to load sibling _guards.py from {_g_path}")
    _g_mod = _importlib_util.module_from_spec(_g_spec)
    sys.modules[_g_spec.name] = _g_mod
    _g_spec.loader.exec_module(_g_mod)
    encode_typed_tlv = _g_mod.encode_typed_tlv
    _guards_require_strict_int = _g_mod.require_strict_int
    sha256_typed_tlv = _g_mod.sha256_typed_tlv

if TYPE_CHECKING:
    import numpy as np

WAL_MAGIC: bytes = b"CATHWAL1"
IMG_MAGIC: bytes = b"CATHIMG1"
HWM_MAGIC: bytes = b"CATHHWM1"
DELTA_MAGIC: bytes = b"CATHDEL1"
GENESIS_HASH: str = "0" * 64
_U64_MAX: int = (1 << 64) - 1
_U32_MAX: int = (1 << 32) - 1

_WAL_DIR_LOCKS_GUARD = threading.Lock()
_WAL_DIR_LOCKS: Dict[str, threading.RLock] = {}


def _get_wal_dir_lock(work_dir: Path) -> threading.RLock:
    """Process-wide reentrant mutex keyed by canonical directory path."""
    key = os.path.normcase(str(work_dir.resolve()))
    with _WAL_DIR_LOCKS_GUARD:
        lock = _WAL_DIR_LOCKS.get(key)
        if lock is None:
            lock = threading.RLock()
            _WAL_DIR_LOCKS[key] = lock
        return lock


class RevocabilityTier(str, Enum):
    """Three-tier revocability governance contract (`LifelongJubileeTrack4.RevocabilityTier`).

    - `SINGLE_RECORD_GDPR_EXACT_A2`: Permanently revocable (`Hot == Cold`); deductively forbidden
      from graduating into `.PublicIrrevocable` Class-W weights even if a root token is presented.
    - `TIME_LOCKED`: Revocable during `[0, unlock_cycle)`; eligible for root-consented Class-W
      sleep consolidation once `current_cycle >= unlock_cycle`.
    - `PUBLIC_IRREVOCABLE`: Pre-cleared public/irrevocable skill eligible for immediate
      root-consented Class-W sleep consolidation.
    """

    SINGLE_RECORD_GDPR_EXACT_A2 = "SingleRecordGDPR_ExactA2"
    TIME_LOCKED = "TimeLocked"
    PUBLIC_IRREVOCABLE = "PublicIrrevocable"


def _require_strict_int(value: Any, name: str) -> int:
    """Validate that `value` is a true integer (`M1` total fail-closed quotient)."""
    return _guards_require_strict_int(value, name)


def can_graduate_to_class_w(
    current_cycle: int,
    tier: RevocabilityTier | str,
    unlock_cycle: int,
    consent_valid: bool,
) -> Tuple[bool, str]:
    """Fail-closed graduation gate matching Lean `LifelongJubileeTrack4.canGraduateToClassW`."""
    tier_enum = RevocabilityTier(tier)
    if tier_enum == RevocabilityTier.SINGLE_RECORD_GDPR_EXACT_A2:
        return False, "REJECT_GDPR_TIER_IMMUTABLY_REVOCABLE"
    if not isinstance(consent_valid, bool) or not consent_valid:
        return False, "REJECT_INVALID_OR_MISSING_ROOT_CONSENT"
    cur_c = _require_strict_int(current_cycle, "current_cycle")
    unl_c = _require_strict_int(unlock_cycle, "unlock_cycle")
    if tier_enum == RevocabilityTier.TIME_LOCKED and cur_c < unl_c:
        return False, f"REJECT_TIMELOCK_ACTIVE:{cur_c}<{unl_c}"
    if tier_enum in (RevocabilityTier.TIME_LOCKED, RevocabilityTier.PUBLIC_IRREVOCABLE):
        return True, "ELIGIBLE_FOR_CLASS_W"
    return False, "REJECT_UNKNOWN_TIER"


def sanitize_for_json(obj: Any) -> Any:
    """Recursively convert NumPy scalars/arrays and validate finiteness for strict RFC-8259 JSON.

    Enforces strict `str`-only dictionary keys (closing int/bool/None key collisions and
    silent key overwrite during `{str(k): ...}` coercion).
    """
    if isinstance(obj, dict):
        out: Dict[str, Any] = {}
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(
                    f"Canonical JSON requires str dictionary keys to prevent key-collision smuggling; "
                    f"got {type(k).__name__}: {k!r}."
                )
            out[k] = sanitize_for_json(v)
        return out
    if isinstance(obj, (list, tuple)):
        return [sanitize_for_json(v) for v in obj]
    if isinstance(obj, (set, frozenset)):
        return sorted(sanitize_for_json(v) for v in obj)
    if isinstance(obj, bool):
        return bool(obj)
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float {obj!r} forbidden in canonical JSON receipts.")
        return 0.0 if obj == 0.0 else obj
    np_mod = sys.modules.get("numpy")
    if np_mod is not None:
        if isinstance(obj, np_mod.ndarray):
            if obj.dtype.hasobject:
                raise TypeError("dtype=object NumPy arrays are forbidden in canonical JSON receipts.")
            return sanitize_for_json(obj.tolist())
        if isinstance(obj, np_mod.bool_):
            return bool(obj)
        if isinstance(obj, np_mod.integer):
            return int(obj)
        if isinstance(obj, np_mod.floating):
            val = float(obj)
            if not math.isfinite(val):
                raise ValueError(f"Non-finite float {val!r} forbidden in canonical JSON receipts.")
            return 0.0 if val == 0.0 else val
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic sorted-key strict ASCII JSON with trailing LF."""
    clean = sanitize_for_json(obj)
    return (
        json.dumps(clean, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"
    ).encode("ascii")


def sha256_bytes(data: bytes) -> str:
    """Hex SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def _pack_canonical_fields(*fields: bytes | str) -> bytes:
    """Injective length-prefixed framing for HMAC/hash inputs (zero delimiter collisions)."""
    parts: List[bytes] = [struct.pack("<I", len(fields))]
    for item in fields:
        raw = item if isinstance(item, bytes) else str(item).encode("utf-8")
        parts.append(struct.pack("<I", len(raw)))
        parts.append(raw)
    return b"".join(parts)


def sha256_array(arr: "np.ndarray", normalize_signed_zero: bool = False) -> str:
    """Deterministic SHA-256 digest of a NumPy array's canonical contiguous bytes + length-prefixed shape/dtype."""
    import numpy as np

    a = np.ascontiguousarray(arr)
    if a.dtype.hasobject:
        raise ValueError("sha256_array forbids dtype=object (non-deterministic raw memory pointers).")
    if normalize_signed_zero and np.issubdtype(a.dtype, np.floating):
        a = np.where(a == 0.0, a.dtype.type(0.0), a)
        a = np.ascontiguousarray(a)
    dtype_bytes = str(a.dtype).encode("utf-8")
    shape_bytes = repr(tuple(int(x) for x in a.shape)).encode("ascii")
    h = hashlib.sha256()
    h.update(b"ARR1")
    h.update(struct.pack("<II", len(dtype_bytes), len(shape_bytes)))
    h.update(dtype_bytes)
    h.update(shape_bytes)
    h.update(a.tobytes())
    return h.hexdigest()


def floats_canonical_sha256(values: Sequence[float]) -> str:
    """Bit-exact IEEE-754 binary64 little-endian SHA-256 (normalizes -0.0 -> +0.0)."""
    buf = bytearray()
    for x in values:
        v = 0.0 if x == 0.0 else float(x)
        buf.extend(struct.pack("<d", v))
    return hashlib.sha256(bytes(buf)).hexdigest()


def _fsync_dir_if_posix(dir_path: Path) -> bool:
    """Fsync parent directory on POSIX filesystems (no-op on Windows where dir fsync is N/A)."""
    if os.name == "nt":
        return False
    try:
        fd = os.open(str(dir_path), os.O_RDONLY)
        try:
            os.fsync(fd)
            return True
        finally:
            os.close(fd)
    except OSError:
        return False


@dataclass(frozen=True)
class RootCredential:
    """Immutable audit-plane root credential (never exposed to D_serve or Zone-U proposers).

    Powers:
      1. Cryptographic consent tokens for irreversible Class-W consolidation.
      2. Blinded HMAC-SHA256 VRF seeds for Wall-3 fresh evaluation draws (`T4I_blinded_bound`).
      3. Root-scoped Sybil-invariant metering (`RootSybilMeter`).
    """

    root_id: str
    secret_key: bytes = field(repr=False)

    @classmethod
    def generate(cls, root_id: str = "jubilee-root-v1") -> "RootCredential":
        return cls(root_id=root_id, secret_key=secrets.token_bytes(32))

    @classmethod
    def from_seed(cls, seed_material: bytes, root_id: str = "jubilee-root-v1") -> "RootCredential":
        key = hashlib.sha256(b"jubilee_ai:root_key:v1:" + seed_material).digest()
        return cls(root_id=root_id, secret_key=key)

    def _derive_domain_key(self, domain: bytes) -> bytes:
        """HKDF-style domain-separated 256-bit subkey so protocol domains never share raw key material."""
        return hmac.new(self.secret_key, _pack_canonical_fields(b"jubilee_ai:kdf:v2", domain), hashlib.sha256).digest()

    def public_key_fingerprint(self) -> str:
        """Non-secret HMAC commitment to `(root_id, secret_key)` with length-prefixed framing."""
        key = self._derive_domain_key(b"pub_fingerprint")
        msg = _pack_canonical_fields("pub:v2", self.root_id)
        return hmac.new(key, msg, hashlib.sha256).hexdigest()

    def issue_consent_token(self, scope: str, payload_sha256: str) -> str:
        """Sign an irreversible-operation consent token bound to `(scope, payload_sha256)` via
        injective length-prefixed framing (zero delimiter collisions).
        """
        if not isinstance(scope, str) or not isinstance(payload_sha256, str):
            raise TypeError("scope and payload_sha256 must be strings.")
        key = self._derive_domain_key(b"consent")
        msg = _pack_canonical_fields("consent:v2", self.root_id, scope, payload_sha256)
        return hmac.new(key, msg, hashlib.sha256).hexdigest()

    def verify_consent_token(self, scope: str, payload_sha256: str, token: Optional[str]) -> bool:
        """Constant-time verification of a consent token."""
        if not isinstance(token, str) or len(token) != 64:
            return False
        if not isinstance(scope, str) or not isinstance(payload_sha256, str):
            return False
        expected = self.issue_consent_token(scope, payload_sha256)
        return hmac.compare_digest(expected, token)

    def derive_vrf_seed(
        self,
        candidate_sha256: str,
        slot_index: int,
        branch_id: int,
        *,
        domain_tag: str = "default",
    ) -> bytes:
        """Blinded HMAC-SHA256 VRF digest bound to `(domain_tag, candidate_sha256, slot_index, branch_id)`."""
        key = self._derive_domain_key(b"vrf")
        msg = _pack_canonical_fields(
            "vrf:v2",
            self.root_id,
            str(domain_tag),
            str(candidate_sha256),
            str(int(slot_index)),
            str(int(branch_id)),
        )
        return hmac.new(key, msg, hashlib.sha256).digest()

    def sign_receipt_payload(self, canonical_payload_sha256: str) -> str:
        """Emit an HMAC-SHA256 signature over a canonical audit receipt digest."""
        key = self._derive_domain_key(b"receipt")
        msg = _pack_canonical_fields("receipt:v2", self.root_id, str(canonical_payload_sha256))
        return hmac.new(key, msg, hashlib.sha256).hexdigest()

    def verify_receipt_signature(self, canonical_payload_sha256: str, signature: Optional[str]) -> bool:
        """Constant-time verification of a receipt HMAC-SHA256 signature."""
        if not isinstance(signature, str) or len(signature) != 64:
            return False
        expected = self.sign_receipt_payload(canonical_payload_sha256)
        return hmac.compare_digest(expected, signature)

    def sign_event_hash(self, entry_hash: str) -> str:
        """Emit a root-keyed HMAC-SHA256 authenticator over a single `LedgerEvent.entry_hash`."""
        key = self._derive_domain_key(b"ledger_event")
        msg = _pack_canonical_fields("ledger_event:v1", self.root_id, str(entry_hash))
        return hmac.new(key, msg, hashlib.sha256).hexdigest()

    def verify_event_mac(self, entry_hash: str, mac: Optional[str]) -> bool:
        """Constant-time verification of a `LedgerEvent` HMAC authenticator."""
        if not isinstance(mac, str) or len(mac) != 64:
            return False
        expected = self.sign_event_hash(entry_hash)
        return hmac.compare_digest(expected, mac)

    def sign_ledger_state(self, canonical_state_bytes: bytes) -> str:
        """Emit a root-keyed HMAC-SHA256 authenticator over serialized persisted WAL state bytes."""
        key = self._derive_domain_key(b"wal_snapshot")
        msg = _pack_canonical_fields("wal_snapshot:v1", self.root_id, canonical_state_bytes)
        return hmac.new(key, msg, hashlib.sha256).hexdigest()

    def verify_ledger_state(self, canonical_state_bytes: bytes, mac: Optional[str]) -> bool:
        """Constant-time verification of a persisted WAL state HMAC authenticator."""
        if not isinstance(mac, str) or len(mac) != 64:
            return False
        expected = self.sign_ledger_state(canonical_state_bytes)
        return hmac.compare_digest(expected, mac)


@dataclass(frozen=True)
class LedgerEvent:
    """Single hash-chained, root-authenticated immutable record in the D_audit append-only log."""

    seq: int
    event_type: str
    skill_id: str
    role_key: Optional[str]
    payload_sha256: str
    prev_hash: str
    entry_hash: str
    metadata: Dict[str, Any] = field(default_factory=dict)
    event_mac: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return {
            "seq": self.seq,
            "event_type": self.event_type,
            "skill_id": self.skill_id,
            "role_key": self.role_key,
            "payload_sha256": self.payload_sha256,
            "prev_hash": self.prev_hash,
            "entry_hash": self.entry_hash,
            "metadata": self.metadata,
            "event_mac": self.event_mac,
        }

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "LedgerEvent":
        return cls(
            seq=int(data["seq"]),
            event_type=str(data["event_type"]),
            skill_id=str(data["skill_id"]),
            role_key=None if data.get("role_key") is None else str(data["role_key"]),
            payload_sha256=str(data["payload_sha256"]),
            prev_hash=str(data["prev_hash"]),
            entry_hash=str(data["entry_hash"]),
            metadata=dict(data.get("metadata") or {}),
            event_mac=str(data.get("event_mac") or ""),
        )

    @staticmethod
    def compute_hash(
        seq: int,
        event_type: str,
        skill_id: str,
        role_key: Optional[str],
        payload_sha256: str,
        prev_hash: str,
        metadata: Dict[str, Any],
    ) -> str:
        body = {
            "seq": int(seq),
            "event_type": str(event_type),
            "skill_id": str(skill_id),
            "role_key": role_key,
            "payload_sha256": str(payload_sha256),
            "prev_hash": str(prev_hash),
            "metadata": metadata,
        }
        return sha256_bytes(canonical_json_bytes(body))


class CStarTwoPhaseSemilattice:
    """Two-Phase C* Semilattice `(Active, StickyTombstones, RoleOwners, TombstonedRoles, StickyRefused)`.

    Implements the single declared comparator `C* = <replayStickyRoleTombstones, chronological,
    canonical, exactThenRound>` verified in `lean/JubileeAlgebraicArmor.lean` (`cstar4_join_comm_live`,
    `cstar4_join_assoc_live`, `cstar4_join_idem_live`, `cstar4_role_loser_blocked_forever`),
    `lean/MaxwellUnificationKernel.lean`, and `lean/JubileeV1Capstone.lean`
    (`p1_cstar_sticky_no_readmission`, `p1_hot_eq_cold`, `p1_enrollment_order_invariance`).

    Key invariants:
      1. `tombstoned_skills`, `tombstoned_roles`, and `sticky_refused_skills` grow monotonically.
      2. Remove-wins: an excised skill ID can NEVER be readmitted.
      3. Anti-shadowing: any decoy refused due to an occupied or tombstoned role is permanently
         pinned in `sticky_refused_skills` and the excised victim's role is permanently added to
         `tombstoned_roles`, ensuring 0 post-excision decoy admissions!
      4. Strict `D_audit -> D_serve` separation: `project_to_serve()` exposes ONLY canonical live
         skill IDs (`tombstone_two_observer_strict`).
    """

    def __init__(self) -> None:
        self.enrolled_ever: Set[str] = set()
        self.active_skills: Set[str] = set()
        self.tombstoned_skills: Set[str] = set()
        self.graduated_skills: Set[str] = set()
        self.role_owners: Dict[str, str] = {}
        self.skill_roles: Dict[str, str] = {}
        self.tombstoned_roles: Set[str] = set()
        self.sticky_refused_skills: Set[str] = set()
        # M2 Pure G-Set monotonic role-claim history: `(role -> set of all enrolled skill_ids)`.
        # Guarantees unconditional 3-replica associativity `(A ⊔ B) ⊔ C == A ⊔ (B ⊔ C)`!
        self.role_claims: Dict[str, Set[str]] = {}

    def check_sticky_guard(self, skill_id: str, role_key: Optional[str] = None) -> Tuple[bool, str]:
        """Enforce irreversible C* sticky invariants even on internal `check_cstar=False` paths.

        Blocks tombstoned skills, graduated Class-W skills, sticky-refused decoys, tombstoned
        roles, and role collisions owned by a DIFFERENT active skill, while still permitting
        internal synchronized mirror enrollment for an already-admitted `skill_id`.
        """
        role = role_key if role_key is not None else f"skill_role:{skill_id}"
        if skill_id in self.tombstoned_skills:
            return False, "REJECT_TOMBSTONED_SKILL"
        if skill_id in self.graduated_skills:
            return False, "REJECT_ALREADY_GRADUATED_SKILL"
        if skill_id in self.sticky_refused_skills:
            return False, "REJECT_STICKY_REFUSED_DECOY"
        if role in self.tombstoned_roles:
            self.sticky_refused_skills.add(skill_id)
            return False, "REJECT_TOMBSTONED_ROLE"
        owner = self.role_owners.get(role)
        if owner is not None and owner != skill_id:
            self.sticky_refused_skills.add(skill_id)
            return False, "REJECT_ROLE_CONFLICT_STICKY"
        return True, "ALLOWED"

    def enroll(self, skill_id: str, role_key: Optional[str] = None) -> Tuple[bool, str]:
        """Attempt chronological enrollment under C* sticky-tombstone & role-conflict rules."""
        role = role_key if role_key is not None else f"skill_role:{skill_id}"
        if skill_id in self.tombstoned_skills:
            return False, "REJECT_TOMBSTONED_SKILL"
        if skill_id in self.graduated_skills:
            return False, "REJECT_ALREADY_GRADUATED_SKILL"
        if skill_id in self.sticky_refused_skills:
            return False, "REJECT_STICKY_REFUSED_DECOY"
        if skill_id in self.active_skills:
            return False, "REJECT_ALREADY_ACTIVE"
        if skill_id in self.enrolled_ever:
            self.sticky_refused_skills.add(skill_id)
            return False, "REJECT_STICKY_REFUSED_DECOY"
        if role in self.tombstoned_roles:
            self.sticky_refused_skills.add(skill_id)
            return False, "REJECT_TOMBSTONED_ROLE"
        owner = self.role_owners.get(role)
        if owner is not None and owner != skill_id:
            # C* comparator: role-conflict refusals become sticky tombstones so a decoy can NEVER
            # capture the role after the original owner is later excised!
            self.sticky_refused_skills.add(skill_id)
            return False, "REJECT_ROLE_CONFLICT_STICKY"

        self.enrolled_ever.add(skill_id)
        self.active_skills.add(skill_id)
        self.role_owners[role] = skill_id
        self.skill_roles[skill_id] = role
        self.role_claims.setdefault(role, set()).add(skill_id)
        return True, "ADMITTED"

    def excise(self, skill_id: str) -> bool:
        """Permanently excise `skill_id` and tombstone both its skill ID and owned/default role."""
        was_active = skill_id in self.active_skills
        self.tombstoned_skills.add(skill_id)
        self.sticky_refused_skills.discard(skill_id)
        self.active_skills.discard(skill_id)
        role = self.skill_roles.pop(skill_id, None)
        if role is not None:
            self.tombstoned_roles.add(role)
            if self.role_owners.get(role) == skill_id:
                del self.role_owners[role]
        else:
            default_role = f"skill_role:{skill_id}"
            self.tombstoned_roles.add(default_role)
            if self.role_owners.get(default_role) == skill_id:
                del self.role_owners[default_role]
        return was_active

    def graduate_to_class_w(self, skill_id: str) -> bool:
        """Retire a root-consented mature skill from active revocable C* table into Class-W.

        Locks both the graduated `skill_id` (in `graduated_skills`, preventing cross-cycle
        re-enrollment & double-graduation via role rotation) and its role (in `tombstoned_roles`),
        without branding the skill ID as a poisoned excision.
        """
        was_active = skill_id in self.active_skills
        self.graduated_skills.add(skill_id)
        self.sticky_refused_skills.discard(skill_id)
        self.active_skills.discard(skill_id)
        role = self.skill_roles.pop(skill_id, None)
        if role is not None:
            self.tombstoned_roles.add(role)
            if self.role_owners.get(role) == skill_id:
                del self.role_owners[role]
        else:
            default_role = f"skill_role:{skill_id}"
            self.tombstoned_roles.add(default_role)
            if self.role_owners.get(default_role) == skill_id:
                del self.role_owners[default_role]
        return was_active

    def is_live(self, skill_id: str) -> bool:
        return (
            skill_id in self.active_skills
            and skill_id not in self.tombstoned_skills
            and skill_id not in self.sticky_refused_skills
            and skill_id not in self.graduated_skills
        )

    def project_to_serve(self) -> FrozenSet[str]:
        """Projection `pi : D_audit ->> D_serve` exposing ONLY live surviving skill IDs."""
        return frozenset(
            self.active_skills - self.tombstoned_skills - self.sticky_refused_skills - self.graduated_skills
        )

    def join(self, other: "CStarTwoPhaseSemilattice") -> "CStarTwoPhaseSemilattice":
        """Idempotent, commutative, unconditionally 3-replica associative remove-wins G-Set CRDT join
        (`lean/JubileeUnificationM1M5.lean: m2_cstar_gset_join_{comm,assoc,idem}`)."""
        out = CStarTwoPhaseSemilattice()
        out.enrolled_ever = self.enrolled_ever | other.enrolled_ever
        out.tombstoned_skills = self.tombstoned_skills | other.tombstoned_skills
        out.graduated_skills = self.graduated_skills | other.graduated_skills
        out.tombstoned_roles = self.tombstoned_roles | other.tombstoned_roles
        out.sticky_refused_skills = self.sticky_refused_skills | other.sticky_refused_skills

        # Pure G-Set union of all historical role claims (including currently active owners).
        merged_claims: Dict[str, Set[str]] = {}
        for src in (self, other):
            for role_k, sids in src.role_claims.items():
                merged_claims.setdefault(role_k, set()).update(sids)
            for sid_k, role_k in src.skill_roles.items():
                merged_claims.setdefault(role_k, set()).add(sid_k)
        out.role_claims = {r: set(sids) for r, sids in merged_claims.items() if sids}

        # Deterministic per-skill role map from pure G-Set claims (`min` role if same sid claimed 2 roles)
        sid_to_roles: Dict[str, Set[str]] = {}
        for role_k, sids in out.role_claims.items():
            for sid_k in sids:
                sid_to_roles.setdefault(sid_k, set()).add(role_k)

        # Canonical role winner per role is strictly `min(out.role_claims[role])`, independent of
        # whether the winner was tombstoned in a 3rd replica -> guarantees `(A ⊔ B) ⊔ C == A ⊔ (B ⊔ C)`!
        # Together with checking ALL claimed roles against `tombstoned_roles` and subtracting
        # `tombstoned_skills | graduated_skills` (since `((X \ D1) ∪ Y) \ (D1 ∪ D2) = (X ∪ Y) \ (D1 ∪ D2)`),
        # this forms an exact idempotent, commutative, unconditionally 3-replica associative CRDT join!
        dead_skills = out.tombstoned_skills | out.graduated_skills
        role_winner: Dict[str, str] = {r: min(sids) for r, sids in out.role_claims.items()}
        for role_k, sids in out.role_claims.items():
            winner = role_winner[role_k]
            role_dead = role_k in out.tombstoned_roles
            for sid_k in sids:
                if sid_k != winner or role_dead:
                    out.sticky_refused_skills.add(sid_k)
        out.sticky_refused_skills -= dead_skills

        merged_roles: Dict[str, str] = {}
        for sid in sorted(out.enrolled_ever):
            if sid in dead_skills or sid in out.sticky_refused_skills:
                continue
            cand_roles = sorted(sid_to_roles.get(sid, ()))
            role = cand_roles[0] if cand_roles else f"skill_role:{sid}"
            if role in out.tombstoned_roles:
                out.sticky_refused_skills.add(sid)
                continue
            if role not in merged_roles:
                merged_roles[role] = sid
                out.active_skills.add(sid)
                out.skill_roles[sid] = role
                out.role_owners[role] = sid
            else:
                out.sticky_refused_skills.add(sid)
        out.sticky_refused_skills -= dead_skills
        return out

    @classmethod
    def replay_from_history(
        cls,
        ops: Sequence[Tuple[str, str, Optional[str]]],
    ) -> "CStarTwoPhaseSemilattice":
        """Chronological replay of `('enroll'|'excise', skill_id, role_key)` events."""
        bank = cls()
        for op, sid, role in ops:
            if op == "enroll":
                bank.enroll(sid, role_key=role)
            elif op == "excise":
                bank.excise(sid)
            else:
                raise ValueError(f"Unknown C* operation: {op!r}")
        return bank

    def serve_digest(self) -> str:
        """Canonical D_serve digest (strictly invariant to tombstones & enrollment order)."""
        return sha256_bytes(canonical_json_bytes({"live_skills": sorted(self.project_to_serve())}))

    def audit_digest(self) -> str:
        """Canonical D_audit digest (includes sticky tombstones, roles, and refused decoys)."""
        return sha256_bytes(canonical_json_bytes(self.to_dict()))

    def to_dict(self) -> Dict[str, Any]:
        return {
            "enrolled_ever": sorted(self.enrolled_ever),
            "active_skills": sorted(self.active_skills),
            "tombstoned_skills": sorted(self.tombstoned_skills),
            "graduated_skills": sorted(self.graduated_skills),
            "role_owners": {k: self.role_owners[k] for k in sorted(self.role_owners)},
            "skill_roles": {k: self.skill_roles[k] for k in sorted(self.skill_roles)},
            "tombstoned_roles": sorted(self.tombstoned_roles),
            "sticky_refused_skills": sorted(self.sticky_refused_skills),
            "role_claims": {k: sorted(self.role_claims[k]) for k in sorted(self.role_claims) if self.role_claims[k]},
        }

    def validate_invariants(self) -> bool:
        """Verify internal C* structural invariants (fail closed on malformed deserialized dicts)."""
        if not self.active_skills.issubset(self.enrolled_ever):
            return False
        if self.active_skills & (self.tombstoned_skills | self.graduated_skills | self.sticky_refused_skills):
            return False
        if set(self.skill_roles.keys()) != self.active_skills:
            return False
        if set(self.role_owners.values()) != self.active_skills:
            return False
        if len(self.role_owners) != len(self.skill_roles):
            return False
        for sid, role in self.skill_roles.items():
            if role in self.tombstoned_roles or self.role_owners.get(role) != sid:
                return False
        return True

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "CStarTwoPhaseSemilattice":
        obj = cls()
        obj.enrolled_ever = set(str(x) for x in data.get("enrolled_ever", ()))
        obj.active_skills = set(str(x) for x in data.get("active_skills", ()))
        obj.tombstoned_skills = set(str(x) for x in data.get("tombstoned_skills", ()))
        obj.graduated_skills = set(str(x) for x in data.get("graduated_skills", ()))
        obj.role_owners = {str(k): str(v) for k, v in (data.get("role_owners") or {}).items()}
        obj.skill_roles = {str(k): str(v) for k, v in (data.get("skill_roles") or {}).items()}
        obj.tombstoned_roles = set(str(x) for x in data.get("tombstoned_roles", ()))
        obj.sticky_refused_skills = set(str(x) for x in data.get("sticky_refused_skills", ()))
        raw_claims = data.get("role_claims")
        if isinstance(raw_claims, dict):
            obj.role_claims = {str(k): set(str(s) for s in v) for k, v in raw_claims.items() if v}
        else:
            obj.role_claims = {}
        for sid_k, role_k in obj.skill_roles.items():
            obj.role_claims.setdefault(role_k, set()).add(sid_k)
        if not obj.validate_invariants():
            raise ValueError("CStarTwoPhaseSemilattice deserialization violated structural invariants.")
        return obj

    def project_serve_clone(self) -> "CStarTwoPhaseSemilattice":
        """Build a clean D_serve-only clone containing ONLY live skills (zero D_audit tombstones)."""
        clean = CStarTwoPhaseSemilattice()
        for sid in sorted(self.project_to_serve()):
            role = self.skill_roles.get(sid, f"skill_role:{sid}")
            clean.enrolled_ever.add(sid)
            clean.active_skills.add(sid)
            clean.skill_roles[sid] = role
            clean.role_owners[role] = sid
            clean.role_claims[role] = {sid}
        return clean


@dataclass
class HomeostaticFuelAccount:
    """Three-verb livelock-free homeostatic account (`HAcct` — bounded rescue/promotion fuel).

    Every active verb (`promote`, `rollback`, `resuscitate`) strictly decreases
    `fuel = 2 * (capacity - high_water) + depth + rescue_fuel`, guaranteeing
    `run_length <= initial_fuel` (`fuel_strictly_decreases`, `run_length_le_fuel`).
    """

    capacity: int
    eta: int = 1
    high_water: int = 0
    depth: int = 0
    rescue_fuel: int = 3

    def __post_init__(self) -> None:
        self.capacity = _require_strict_int(self.capacity, "capacity")
        self.eta = _require_strict_int(self.eta, "eta")
        self.high_water = _require_strict_int(self.high_water, "high_water")
        self.depth = _require_strict_int(self.depth, "depth")
        self.rescue_fuel = _require_strict_int(self.rescue_fuel, "rescue_fuel")
        if self.capacity < 0:
            raise ValueError("capacity must be non-negative.")
        if self.eta <= 0:
            raise ValueError("eta must be a strictly positive integer (>= 1) for livelock-freedom.")
        if self.high_water < 0 or self.high_water > self.capacity:
            raise ValueError("high_water must satisfy 0 <= high_water <= capacity.")
        if self.depth < 0:
            raise ValueError("depth must be non-negative.")
        if self.rescue_fuel < 0:
            raise ValueError("rescue_fuel must be non-negative.")

    def fuel(self) -> int:
        return 2 * (self.capacity - self.high_water) + self.depth + self.rescue_fuel

    def promote(self, new_high_water: int) -> int:
        eta_int = _require_strict_int(self.eta, "eta")
        if eta_int <= 0:
            raise ValueError("eta must be a strictly positive integer (>= 1) for livelock-freedom.")
        v = _require_strict_int(new_high_water, "new_high_water")
        if v < self.high_water + eta_int or v > self.capacity:
            raise ValueError(
                f"promote requires high_water + eta ({self.high_water + eta_int}) <= v <= capacity ({self.capacity})."
            )
        prev = self.fuel()
        next_fuel = 2 * (self.capacity - v) + (self.depth + 1) + self.rescue_fuel
        if not (0 <= next_fuel < prev):
            raise RuntimeError(
                f"HomeostaticFuelAccount monotonic fuel invariant violated on promote ({next_fuel} not in [0, {prev}))."
            )
        self.high_water = v
        self.depth += 1
        return next_fuel

    def rollback(self) -> int:
        if self.depth <= 0:
            raise ValueError("Cannot rollback when promotion depth is 0.")
        prev = self.fuel()
        next_fuel = 2 * (self.capacity - self.high_water) + (self.depth - 1) + self.rescue_fuel
        if not (0 <= next_fuel < prev):
            raise RuntimeError(
                f"HomeostaticFuelAccount monotonic fuel invariant violated on rollback ({next_fuel} not in [0, {prev}))."
            )
        self.depth -= 1
        return next_fuel

    def resuscitate(self) -> int:
        if self.rescue_fuel <= 0:
            raise ValueError("Rescue fuel exhausted.")
        prev = self.fuel()
        next_fuel = 2 * (self.capacity - self.high_water) + self.depth + (self.rescue_fuel - 1)
        if not (0 <= next_fuel < prev):
            raise RuntimeError(
                f"HomeostaticFuelAccount monotonic fuel invariant violated on resuscitate ({next_fuel} not in [0, {prev}))."
            )
        self.rescue_fuel -= 1
        return next_fuel


class AtomicWALStore:
    """Crash-safe, thread-safe atomic WAL + snapshot store using `os.fsync` + `os.replace` (Experiment C.6).

    Transaction protocol (serialized per directory via a process-wide reentrant mutex and unique
    per-write staging files so concurrent callers cannot collide on shared `.tmp` paths or cause
    TOCTOU anti-rollback regressions):
      1. Recover any unapplied committed `wal.log` before checking committed state.
      2. Enforce strict framing, `tx_id == image_epoch`, anti-rollback monotonicity, and refusal
         to silently overwrite corrupted `state.bin` or conflicting same-epoch payloads.
      3. Stage framed SHA-256 WAL record to unique `wal.tmp.*`, flush + `os.fsync`, `os.replace` -> `wal.log`.
      4. Stage image to unique `state.tmp.*`, flush + `os.fsync`, `os.replace` -> `state.bin`.
      5. Remove `wal.log` (GC) + POSIX dir fsync.

    On crash at ANY byte boundary in any of the 4 phases (`PRE_WRITE`, `WAL_WRITTEN_UNSYNCED`,
    `WAL_COMMITTED_PRE_APPLY`, `POST_APPLY_PRE_GC`), `recover()` yields EITHER the exact
    pre-transaction committed image OR the exact post-transaction committed image — ZERO torn states!
    """

    def __init__(self, work_dir: Path | str) -> None:
        self.work_dir = Path(work_dir)
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.state_path = self.work_dir / "state.bin"
        self.state_tmp = self.work_dir / "state.tmp"
        self.wal_path = self.work_dir / "wal.log"
        self.wal_tmp = self.work_dir / "wal.tmp"
        self.hwm_path = self.work_dir / "epoch.hwm"
        self.hwm_tmp = self.work_dir / "epoch.hwm.tmp"
        self.delta_path = self.work_dir / "events.wal"
        self._lock: threading.RLock = _get_wal_dir_lock(self.work_dir)
        self._last_recovery_corrupt: bool = False

    @staticmethod
    def encode_delta_frame(seq: int, tx_id: int, payload: bytes) -> bytes:
        """Encode an authenticated incremental event-delta WAL frame (`CATHDEL1`, `O(1)` per event)."""
        s = AtomicWALStore._validate_u64(seq, "seq")
        tx = AtomicWALStore._validate_u64(tx_id, "tx_id")
        raw_payload = AtomicWALStore._validate_bytes_payload(payload, "payload")
        header = DELTA_MAGIC + struct.pack("<QQI", s, tx, len(raw_payload))
        digest = hashlib.sha256(header + raw_payload).digest()
        return header + raw_payload + digest

    @staticmethod
    def iter_valid_delta_frames(raw_bytes: bytes) -> List[Tuple[int, int, bytes]]:
        """Parse sequential `CATHDEL1` delta frames, discarding an incomplete EOF crash tail.

        Raises `ValueError` if corruption is detected in a non-tail frame (mid-log tampering).
        """
        if not isinstance(raw_bytes, (bytes, bytearray, memoryview)):
            raise ValueError("events.wal buffer must be bytes-like.")
        raw = bytes(raw_bytes)
        frames: List[Tuple[int, int, bytes]] = []
        hdr_len = len(DELTA_MAGIC) + 20  # 8B magic + Q seq + Q tx_id + I len
        pos = 0
        total = len(raw)
        while pos < total:
            rem = total - pos
            if rem < hdr_len + 32:
                # Truncated trailing frame at EOF from mid-append power cut -> ignore torn tail
                break
            if raw[pos : pos + len(DELTA_MAGIC)] != DELTA_MAGIC:
                raise ValueError(f"WAL_DELTA_CORRUPTED: invalid magic at offset {pos}.")
            seq, tx_id, pay_len = struct.unpack("<QQI", raw[pos + len(DELTA_MAGIC) : pos + hdr_len])
            frame_len = hdr_len + pay_len + 32
            if pos + frame_len > total:
                # Partial frame at EOF from mid-append power cut -> ignore torn tail
                break
            body = raw[pos : pos + hdr_len + pay_len]
            stored_sha = raw[pos + hdr_len + pay_len : pos + frame_len]
            if not hmac.compare_digest(hashlib.sha256(body).digest(), stored_sha):
                if pos + frame_len == total:
                    # Torn final frame at EOF -> discard cleanly
                    break
                raise ValueError(f"WAL_DELTA_CORRUPTED: checksum mismatch at non-tail frame offset {pos}.")
            frames.append((int(seq), int(tx_id), raw[pos + hdr_len : pos + hdr_len + pay_len]))
            pos += frame_len
        return frames

    def append_delta_frame(self, seq: int, tx_id: int, payload: bytes) -> str:
        """Append one `O(1)` `CATHDEL1` event delta frame with `flush` + `os.fsync`."""
        frame = self.encode_delta_frame(seq, tx_id, payload)
        with self._lock:
            with open(self.delta_path, "ab") as f:
                f.write(frame)
                f.flush()
                os.fsync(f.fileno())
            _fsync_dir_if_posix(self.work_dir)
        return sha256_bytes(frame)

    def truncate_deltas(self) -> None:
        """Remove compacted `events.wal` after a full snapshot checkpoint commits."""
        with self._lock:
            if self.delta_path.exists():
                self._unlink_safe(self.delta_path)
                _fsync_dir_if_posix(self.work_dir)

    @staticmethod
    def encode_hwm(epoch: int) -> bytes:
        """Encode checksummed monotonic high-water-mark epoch anchor (`Law 5`, `epoch.hwm`)."""
        ep = AtomicWALStore._validate_u64(epoch, "epoch")
        body = HWM_MAGIC + struct.pack("<Q", ep)
        return body + hashlib.sha256(body).digest()

    @staticmethod
    def decode_hwm(raw_bytes: bytes) -> Optional[int]:
        """Validate `epoch.hwm` integrity and return epoch or `None`."""
        if not isinstance(raw_bytes, (bytes, bytearray, memoryview)):
            return None
        raw = bytes(raw_bytes)
        if len(raw) != len(HWM_MAGIC) + 8 + 32 or not raw.startswith(HWM_MAGIC):
            return None
        body = raw[:-32]
        if not hmac.compare_digest(hashlib.sha256(body).digest(), raw[-32:]):
            return None
        return int(struct.unpack("<Q", raw[len(HWM_MAGIC) : len(HWM_MAGIC) + 8])[0])

    def _read_valid_hwm_locked(self) -> Optional[int]:
        if not self.hwm_path.exists():
            return None
        return self.decode_hwm(self._read_bytes_safe(self.hwm_path))

    def _advance_hwm_locked(self, epoch: int) -> None:
        cur = self._read_valid_hwm_locked()
        if cur is None or int(epoch) > cur:
            self._atomic_write_replace(self.hwm_path, self.hwm_tmp, self.encode_hwm(int(epoch)))

    @staticmethod
    def _validate_u64(value: Any, name: str) -> int:
        if isinstance(value, bool):
            raise ValueError(f"{name} must be an int (got bool {value!r}).")
        np_mod = sys.modules.get("numpy")
        is_int = isinstance(value, int) or (np_mod is not None and isinstance(value, np_mod.integer))
        if not is_int:
            raise ValueError(f"{name} must be an int (got {type(value).__name__}: {value!r}).")
        v = int(value)
        if v < 0 or v > _U64_MAX:
            raise ValueError(f"{name} out of uint64 range [0, 2^64-1]: {v}.")
        return v

    @staticmethod
    def _validate_bytes_payload(payload: Any, name: str) -> bytes:
        if not isinstance(payload, (bytes, bytearray, memoryview)):
            raise ValueError(f"{name} must be bytes-like (got {type(payload).__name__}).")
        raw = bytes(payload)
        if len(raw) > _U32_MAX:
            raise ValueError(f"{name} exceeds uint32 length cap ({len(raw)} > {_U32_MAX}).")
        return raw

    @staticmethod
    def encode_image(epoch: int, payload: bytes) -> bytes:
        ep = AtomicWALStore._validate_u64(epoch, "epoch")
        raw_payload = AtomicWALStore._validate_bytes_payload(payload, "payload")
        header = IMG_MAGIC + struct.pack("<QI", ep, len(raw_payload))
        digest = hashlib.sha256(header + raw_payload).digest()
        return header + raw_payload + digest

    @staticmethod
    def decode_image(image_bytes: bytes) -> Optional[Tuple[int, bytes]]:
        if not isinstance(image_bytes, (bytes, bytearray, memoryview)):
            return None
        raw = bytes(image_bytes)
        min_len = len(IMG_MAGIC) + 12 + 32
        if len(raw) < min_len or not raw.startswith(IMG_MAGIC):
            return None
        epoch, payload_len = struct.unpack("<QI", raw[len(IMG_MAGIC) : len(IMG_MAGIC) + 12])
        if len(raw) != len(IMG_MAGIC) + 12 + payload_len + 32:
            return None
        body = raw[:-32]
        if not hmac.compare_digest(hashlib.sha256(body).digest(), raw[-32:]):
            return None
        payload = raw[len(IMG_MAGIC) + 12 : len(IMG_MAGIC) + 12 + payload_len]
        return int(epoch), payload

    @staticmethod
    def encode_wal_record(tx_id: int, image_bytes: bytes) -> bytes:
        tx = AtomicWALStore._validate_u64(tx_id, "tx_id")
        raw_img = AtomicWALStore._validate_bytes_payload(image_bytes, "image_bytes")
        header = WAL_MAGIC + struct.pack("<QI", tx, len(raw_img))
        digest = hashlib.sha256(header + raw_img).digest()
        return header + raw_img + digest

    @staticmethod
    def parse_valid_wal_with_tx(wal_bytes: bytes) -> Optional[Tuple[int, bytes]]:
        """Validate WAL frame integrity and return `(tx_id, wrapped_image_bytes)` or `None`."""
        if not isinstance(wal_bytes, (bytes, bytearray, memoryview)):
            return None
        raw = bytes(wal_bytes)
        min_len = len(WAL_MAGIC) + 12 + 32
        if len(raw) < min_len or not raw.startswith(WAL_MAGIC):
            return None
        tx_id, img_len = struct.unpack("<QI", raw[len(WAL_MAGIC) : len(WAL_MAGIC) + 12])
        if len(raw) != len(WAL_MAGIC) + 12 + img_len + 32:
            return None
        body = raw[:-32]
        if not hmac.compare_digest(hashlib.sha256(body).digest(), raw[-32:]):
            return None
        return int(tx_id), raw[len(WAL_MAGIC) + 12 : len(WAL_MAGIC) + 12 + img_len]

    @staticmethod
    def parse_valid_wal(wal_bytes: bytes) -> Optional[bytes]:
        parsed = AtomicWALStore.parse_valid_wal_with_tx(wal_bytes)
        if parsed is None:
            return None
        return parsed[1]

    @staticmethod
    def _read_bytes_safe(path: Path) -> bytes:
        """Read bytes with bounded retry for transient Windows sharing violations."""
        delay = 0.0005
        for attempt in range(25):
            try:
                return path.read_bytes()
            except PermissionError:
                if os.name != "nt" or attempt == 24:
                    raise
                time.sleep(delay)
                delay = min(delay * 1.5, 0.01)
        return path.read_bytes()

    @staticmethod
    def _unlink_safe(path: Path) -> None:
        delay = 0.0005
        for attempt in range(25):
            try:
                path.unlink()
                return
            except FileNotFoundError:
                return
            except PermissionError:
                if os.name != "nt" or attempt == 24:
                    raise
                time.sleep(delay)
                delay = min(delay * 1.5, 0.01)

    @staticmethod
    def _atomic_write_replace(target: Path, tmp: Path, data: bytes) -> None:
        stage_tmp = target.parent / f"{tmp.name}.{os.getpid()}.{threading.get_ident()}.{secrets.token_hex(4)}"
        try:
            with open(stage_tmp, "wb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            delay = 0.0005
            for attempt in range(25):
                try:
                    os.replace(stage_tmp, target)
                    break
                except PermissionError:
                    if os.name != "nt" or attempt == 24:
                        raise
                    time.sleep(delay)
                    delay = min(delay * 1.5, 0.01)
            _fsync_dir_if_posix(target.parent)
        except Exception:
            AtomicWALStore._unlink_safe(stage_tmp)
            raise

    def has_corrupt_state(self) -> bool:
        """Return True iff `state.bin` exists on disk but fails `decode_image` integrity verification."""
        with self._lock:
            if not self.state_path.exists():
                return False
            return self.decode_image(self._read_bytes_safe(self.state_path)) is None

    def read_committed(self) -> Optional[bytes]:
        """Thread-safe read of the currently committed `state.bin` image bytes (or `None` if absent/invalid)."""
        with self._lock:
            if not self.state_path.exists():
                return None
            raw = self._read_bytes_safe(self.state_path)
            return raw if self.decode_image(raw) is not None else None

    def commit_image(self, tx_id: int, image_bytes: bytes) -> str:
        """Atomically commit `image_bytes` via WAL -> fsync -> replace -> apply -> GC.

        Enforces:
          - valid `CATHIMG1` framing and uint64 `tx_id`,
          - strict `tx_id == image_epoch` binding,
          - pre-commit recovery of any unapplied valid `wal.log` so committed WAL state is never clobbered,
          - fail-closed refusal to overwrite corrupted `state.bin`,
          - strict anti-rollback monotonicity (`epoch_new > epoch_cur`, or byte-identical idempotent retry),
          - full per-directory serialization under `self._lock` (zero TOCTOU regressions or `.tmp` races).
        """
        tx_id_int = self._validate_u64(tx_id, "tx_id")
        decoded_new = self.decode_image(image_bytes)
        if decoded_new is None:
            raise ValueError(
                "AtomicWALStore.commit_image requires validly framed AtomicWALStore.encode_image() bytes."
            )
        img_bytes = bytes(image_bytes)
        new_epoch = decoded_new[0]
        if tx_id_int != new_epoch:
            raise ValueError(
                f"TX_EPOCH_DESYNC: WAL tx_id {tx_id_int} != wrapped image epoch {new_epoch}."
            )
        wal_rec = self.encode_wal_record(tx_id_int, img_bytes)

        with self._lock:
            # Never clobber an unrecovered committed WAL record from a prior crash.
            if (
                self.wal_path.exists()
                or any(self.work_dir.glob("wal.tmp*"))
                or any(self.work_dir.glob("state.tmp*"))
                or any(self.work_dir.glob("epoch.hwm.tmp*"))
            ):
                self._recover_locked()

            hwm_epoch = self._read_valid_hwm_locked()
            if hwm_epoch is not None and new_epoch < hwm_epoch:
                raise ValueError(
                    f"ANTI_ROLLBACK_VIOLATION: commit epoch {new_epoch} < monotonic HWM epoch {hwm_epoch}."
                )

            if self.state_path.exists():
                cur_raw = self._read_bytes_safe(self.state_path)
                decoded_cur = self.decode_image(cur_raw)
                if decoded_cur is None:
                    raise ValueError(
                        "CORRUPTED_STATE_ON_DISK: state.bin failed integrity check with no valid WAL; "
                        "refusing to overwrite corrupted state."
                    )
                cur_epoch = decoded_cur[0]
                if new_epoch < cur_epoch:
                    raise ValueError(
                        f"ANTI_ROLLBACK_VIOLATION: commit epoch {new_epoch} < committed epoch {cur_epoch}."
                    )
                if new_epoch == cur_epoch:
                    if img_bytes != cur_raw:
                        raise ValueError(
                            f"ANTI_ROLLBACK_VIOLATION: conflicting payload for already-committed epoch {new_epoch}."
                        )
                    self._advance_hwm_locked(cur_epoch)
                    return sha256_bytes(img_bytes)

            self._atomic_write_replace(self.wal_path, self.wal_tmp, wal_rec)
            self._advance_hwm_locked(new_epoch)
            self._atomic_write_replace(self.state_path, self.state_tmp, img_bytes)
            if self.wal_path.exists():
                self._unlink_safe(self.wal_path)
                _fsync_dir_if_posix(self.work_dir)
            self._last_recovery_corrupt = False
            return sha256_bytes(img_bytes)

    def _recover_locked(self) -> Optional[bytes]:
        for pattern in ("wal.tmp*", "state.tmp*", "epoch.hwm.tmp*"):
            for junk in list(self.work_dir.glob(pattern)):
                if junk.is_file():
                    self._unlink_safe(junk)

        valid_state_raw: Optional[bytes] = None
        valid_state_epoch: Optional[int] = None
        state_existed_corrupt = False
        if self.state_path.exists():
            raw_state = self._read_bytes_safe(self.state_path)
            decoded_state = self.decode_image(raw_state)
            if decoded_state is not None:
                valid_state_epoch = decoded_state[0]
                valid_state_raw = raw_state
            else:
                state_existed_corrupt = True

        valid_hwm_epoch = self._read_valid_hwm_locked()
        if valid_state_epoch is not None and (valid_hwm_epoch is None or valid_state_epoch > valid_hwm_epoch):
            self._advance_hwm_locked(valid_state_epoch)
            valid_hwm_epoch = valid_state_epoch

        if self.wal_path.exists():
            raw_wal = self._read_bytes_safe(self.wal_path)
            parsed_wal = self.parse_valid_wal_with_tx(raw_wal)
            if parsed_wal is not None:
                wal_tx_id, committed_img = parsed_wal
                decoded_wal = self.decode_image(committed_img)
                if decoded_wal is not None and wal_tx_id == decoded_wal[0]:
                    wal_epoch = decoded_wal[0]
                    # Law 5 (corrupt_state_stale_wal_rollback_impossible):
                    # NEVER replay a stale WAL whose epoch < valid monotonic high-water mark,
                    # even when state.bin is corrupted or absent!
                    if valid_hwm_epoch is not None and wal_epoch < valid_hwm_epoch:
                        pass
                    elif valid_state_epoch is None or wal_epoch > valid_state_epoch:
                        self._advance_hwm_locked(wal_epoch)
                        self._atomic_write_replace(self.state_path, self.state_tmp, committed_img)
                        valid_state_raw = committed_img
                        valid_state_epoch = wal_epoch
                        state_existed_corrupt = False
                    elif wal_epoch == valid_state_epoch and committed_img == valid_state_raw:
                        # Idempotent POST_APPLY_PRE_GC: state.bin already holds exact committed image.
                        pass
            self._unlink_safe(self.wal_path)
            _fsync_dir_if_posix(self.work_dir)

        self._last_recovery_corrupt = valid_state_raw is None and state_existed_corrupt
        return valid_state_raw

    def recover(self) -> Optional[bytes]:
        """Fail-closed monotonic crash recovery (`recoverAtomic` in `SR47SiliconCertification.lean`):
          1. Discard any torn `wal.tmp*` / `state.tmp*` staging files.
          2. Decode any existing `state.bin` (treating torn/corrupted bytes as invalid).
          3. Replay `wal.log` ONLY if its WAL frame SHA-256 AND wrapped image SHA-256 are valid,
             `wal_tx_id == wal_epoch`, AND `wal_epoch > state_epoch` (or `state.bin` is absent/corrupt).
             Conflicting same-epoch WAL payloads never overwrite already-committed `state.bin`.
          4. Return `state.bin` bytes ONLY if `decode_image` succeeds; else fail closed (`None`).
        """
        with self._lock:
            return self._recover_locked()


class TwoWorldLedger:
    """Unified Plane-1 Two-World Ledger enforcing `D_audit ->> D_serve` separation.

    Maintains:
      - `D_audit`: hash-chained append-only event log, sticky C* two-phase semilattice,
        content-independent rejection counters (`T5C_zero_bits`), root consent receipts,
        and optional atomic WAL persistence.
      - `D_serve`: pure projection (`project_serve_manifest`, `serve_digest`) depending
        EXCLUSIVELY on the canonical live skill set (zero tombstones, zero decoy history).
    """

    def __init__(
        self,
        root_credential: Optional[RootCredential] = None,
        wal_dir: Optional[Path | str] = None,
        *,
        wal_checkpoint_interval: int = 64,
    ) -> None:
        self.root_credential: RootCredential = root_credential or RootCredential.generate()
        self.cstar: CStarTwoPhaseSemilattice = CStarTwoPhaseSemilattice()
        self.events: List[LedgerEvent] = []
        self.live_payload_digests: Dict[str, str] = {}
        self.skill_tiers: Dict[str, str] = {}
        self.skill_unlock_cycles: Dict[str, int] = {}
        self.skill_pinned_epochs: Dict[str, int] = {}
        self.consolidated_skills: Set[str] = set()
        self.used_consent_tokens: Set[str] = set()
        self.sleep_cycle: int = 0
        self.rejection_tick_count: int = 0  # Content-independent monotonic meter (T5.C)
        self.wal: Optional[AtomicWALStore] = AtomicWALStore(wal_dir) if wal_dir is not None else None
        self._tx_counter: int = 0
        self._wal_checkpoint_interval: int = max(1, int(wal_checkpoint_interval))
        self._events_since_checkpoint: int = 0

    def _append_event(
        self,
        event_type: str,
        skill_id: str,
        role_key: Optional[str],
        payload_sha256: str,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> LedgerEvent:
        seq = len(self.events)
        prev_hash = self.events[-1].entry_hash if self.events else GENESIS_HASH
        meta = dict(metadata or {})
        entry_hash = LedgerEvent.compute_hash(
            seq=seq,
            event_type=event_type,
            skill_id=skill_id,
            role_key=role_key,
            payload_sha256=payload_sha256,
            prev_hash=prev_hash,
            metadata=meta,
        )
        event_mac = self.root_credential.sign_event_hash(entry_hash)
        ev = LedgerEvent(
            seq=seq,
            event_type=event_type,
            skill_id=skill_id,
            role_key=role_key,
            payload_sha256=payload_sha256,
            prev_hash=prev_hash,
            entry_hash=entry_hash,
            metadata=meta,
            event_mac=event_mac,
        )
        self.events.append(ev)
        if self.wal is not None:
            # Small histories (<= 8 events), consolidation boundaries, and periodic checkpoints
            # commit a compacted snapshot (`state.bin`); intermediate events append O(1) `CATHDEL1`
            # delta frames to `events.wal`, eliminating O(T^2) WAL write amplification (`B15`).
            if (
                len(self.events) <= 8
                or self._events_since_checkpoint >= self._wal_checkpoint_interval
                or event_type == "CONSOLIDATE"
            ):
                self.persist()
            else:
                self._tx_counter += 1
                ev_dict = ev.to_dict()
                delta_unsigned = {"tx_id": int(self._tx_counter), "event": ev_dict}
                delta_mac = self.root_credential.sign_ledger_state(canonical_json_bytes(delta_unsigned))
                delta_payload = canonical_json_bytes({**delta_unsigned, "delta_mac": delta_mac})
                self.wal.append_delta_frame(ev.seq, self._tx_counter, delta_payload)
                self._events_since_checkpoint += 1
        return ev

    def _snapshot_state(self) -> Dict[str, Any]:
        return {
            "cstar": self.cstar.to_dict(),
            "events_len": len(self.events),
            "live_payload_digests": dict(self.live_payload_digests),
            "skill_tiers": dict(self.skill_tiers),
            "skill_unlock_cycles": dict(self.skill_unlock_cycles),
            "skill_pinned_epochs": dict(self.skill_pinned_epochs),
            "consolidated_skills": set(self.consolidated_skills),
            "used_consent_tokens": set(self.used_consent_tokens),
            "sleep_cycle": self.sleep_cycle,
            "rejection_tick_count": self.rejection_tick_count,
            "tx_counter": self._tx_counter,
            "events_since_checkpoint": self._events_since_checkpoint,
        }

    def _restore_state(self, snap: Dict[str, Any]) -> None:
        restored_cstar = CStarTwoPhaseSemilattice.from_dict(snap["cstar"])
        self.cstar.enrolled_ever = restored_cstar.enrolled_ever
        self.cstar.active_skills = restored_cstar.active_skills
        self.cstar.tombstoned_skills = restored_cstar.tombstoned_skills
        self.cstar.graduated_skills = restored_cstar.graduated_skills
        self.cstar.role_owners = restored_cstar.role_owners
        self.cstar.skill_roles = restored_cstar.skill_roles
        self.cstar.tombstoned_roles = restored_cstar.tombstoned_roles
        self.cstar.sticky_refused_skills = restored_cstar.sticky_refused_skills
        self.cstar.role_claims = {k: set(v) for k, v in restored_cstar.role_claims.items()}
        del self.events[snap["events_len"] :]
        self.live_payload_digests = snap["live_payload_digests"]
        self.skill_tiers = snap["skill_tiers"]
        self.skill_unlock_cycles = snap["skill_unlock_cycles"]
        self.skill_pinned_epochs = snap["skill_pinned_epochs"]
        self.consolidated_skills = snap["consolidated_skills"]
        self.used_consent_tokens = snap["used_consent_tokens"]
        self.sleep_cycle = snap["sleep_cycle"]
        self.rejection_tick_count = snap["rejection_tick_count"]
        self._tx_counter = snap["tx_counter"]
        self._events_since_checkpoint = snap["events_since_checkpoint"]

    def enroll_skill(
        self,
        skill_id: str,
        payload_sha256: str,
        role_key: Optional[str] = None,
        metadata: Optional[Dict[str, Any]] = None,
        *,
        tier: RevocabilityTier | str = RevocabilityTier.TIME_LOCKED,
        unlock_cycle: int = 0,
        pinned_epoch_id: int = 0,
    ) -> Tuple[bool, str, LedgerEvent]:
        """Enroll a skill in D_audit atomically; rejected attempts increment a content-independent tick."""
        tier_enum = RevocabilityTier(tier)
        snap = self._snapshot_state()
        try:
            admitted, reason = self.cstar.enroll(skill_id, role_key=role_key)
            resolved_role = role_key if role_key is not None else f"skill_role:{skill_id}"
            if admitted:
                self.live_payload_digests[skill_id] = str(payload_sha256)
                self.skill_tiers[skill_id] = tier_enum.value
                self.skill_unlock_cycles[skill_id] = int(unlock_cycle)
                self.skill_pinned_epochs[skill_id] = int(pinned_epoch_id)
                ev = self._append_event(
                    event_type="ENROLL",
                    skill_id=skill_id,
                    role_key=resolved_role,
                    payload_sha256=str(payload_sha256),
                    metadata={
                        "reason": reason,
                        "tier": tier_enum.value,
                        "unlock_cycle": int(unlock_cycle),
                        "pinned_epoch_id": int(pinned_epoch_id),
                        **(metadata or {}),
                    },
                )
                return True, reason, ev

            # T5.C (`T5C_zero_bits`): record content-independent refusal digest (no artifact secret bits).
            self.rejection_tick_count += 1
            ev = self._append_event(
                event_type="ROLE_REFUSE",
                skill_id=skill_id,
                role_key=resolved_role,
                payload_sha256=sha256_bytes(b"CONTENT_INDEPENDENT_REJECTION"),
                metadata={"reason": reason, "rejection_tick": self.rejection_tick_count},
            )
            return False, reason, ev
        except Exception:
            self._restore_state(snap)
            raise

    def excise_skill(self, skill_id: str) -> LedgerEvent:
        """Excise `skill_id` atomically, permanently recording sticky skill + role tombstones.

        Fails closed if `skill_id` was already irreversibly consolidated into Class-W.
        """
        if skill_id in self.consolidated_skills or skill_id in self.cstar.graduated_skills:
            raise ValueError(
                f"CANNOT_EXCISE_GRADUATED_CLASS_W_SKILL: {skill_id!r} was already irreversibly consolidated into Class-W."
            )
        snap = self._snapshot_state()
        try:
            prev_role = self.cstar.skill_roles.get(skill_id)
            was_active = self.cstar.excise(skill_id)
            self.live_payload_digests.pop(skill_id, None)
            self.skill_tiers.pop(skill_id, None)
            self.skill_unlock_cycles.pop(skill_id, None)
            self.skill_pinned_epochs.pop(skill_id, None)
            return self._append_event(
                event_type="EXCISE",
                skill_id=skill_id,
                role_key=prev_role,
                payload_sha256=sha256_bytes(f"excise:{skill_id}".encode("utf-8")),
                metadata={"was_active": was_active},
            )
        except Exception:
            self._restore_state(snap)
            raise

    def consolidation_consent_payload(
        self,
        skill_ids: Sequence[str],
        class_w_digest: str,
        *,
        graduate_from_revocable: bool = False,
    ) -> str:
        """Compute canonical consolidation consent digest bound to `(mature_ids, class_w_digest,
        sleep_cycle, chain_tip, graduate_from_revocable)` to prevent cross-cycle replay,
        time-lock acceleration, and unauthorized graduation escalation.
        """
        canonical_ids = sorted(set(str(s) for s in skill_ids))
        chain_tip = self.events[-1].entry_hash if self.events else GENESIS_HASH
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "sleep_cycle": int(self.sleep_cycle),
                    "chain_tip": chain_tip,
                    "mature_ids": canonical_ids,
                    "class_w_digest": str(class_w_digest),
                    "graduate_from_revocable": bool(graduate_from_revocable),
                }
            )
        )

    def record_consolidation(
        self,
        skill_ids: Sequence[str],
        consent_token: Optional[str],
        class_w_digest: str,
        *,
        graduate_from_revocable: bool = False,
    ) -> LedgerEvent:
        """Record an irreversible Class-W sleep consolidation gated by RootCredential consent,
        anti-replay binding (`sleep_cycle` + `chain_tip` + `graduate_from_revocable` +
        `used_consent_tokens`), and `RevocabilityTier` governance (`can_graduate_to_class_w`).
        """
        canonical_ids = sorted(set(str(s) for s in skill_ids))
        if not canonical_ids:
            raise ValueError("Cannot consolidate an empty skill set.")
        for sid in canonical_ids:
            if sid in self.consolidated_skills or sid in self.cstar.graduated_skills:
                raise ValueError(f"Skill {sid!r} was already consolidated into Class-W.")
            if not self.cstar.is_live(sid):
                raise ValueError(f"Skill {sid!r} is not live (active & untombstoned); cannot consolidate.")
        token_digest = (
            sha256_bytes(consent_token.encode("utf-8"))
            if isinstance(consent_token, str) and len(consent_token) == 64
            else ""
        )
        if isinstance(consent_token, str) and (
            consent_token in self.used_consent_tokens
            or (bool(token_digest) and token_digest in self.used_consent_tokens)
        ):
            raise PermissionError("REPLAY_DETECTED: consent token for consolidate_to_class_w was already consumed.")
        payload_digest = self.consolidation_consent_payload(
            canonical_ids,
            class_w_digest,
            graduate_from_revocable=graduate_from_revocable,
        )
        consent_ok = self.root_credential.verify_consent_token(
            "consolidate_to_class_w", payload_digest, consent_token
        )
        for sid in canonical_ids:
            tier_val = self.skill_tiers.get(sid, RevocabilityTier.TIME_LOCKED.value)
            unlock_cyc = self.skill_unlock_cycles.get(sid, 0)
            ok, reason = can_graduate_to_class_w(
                current_cycle=self.sleep_cycle,
                tier=tier_val,
                unlock_cycle=unlock_cyc,
                consent_valid=consent_ok,
            )
            if not ok:
                raise PermissionError(
                    f"Irreversible consolidate_to_class_w blocked for {sid!r}: {reason}"
                )
        if not consent_ok or not isinstance(consent_token, str):
            raise PermissionError(
                "Invalid or missing root consent token for irreversible consolidate_to_class_w."
            )
        self.used_consent_tokens.add(token_digest)
        self.consolidated_skills.update(canonical_ids)
        self.sleep_cycle += 1
        if graduate_from_revocable:
            for sid in canonical_ids:
                self.cstar.graduate_to_class_w(sid)
                self.live_payload_digests.pop(sid, None)
                self.skill_tiers.pop(sid, None)
                self.skill_unlock_cycles.pop(sid, None)
                self.skill_pinned_epochs.pop(sid, None)
        return self._append_event(
            event_type="CONSOLIDATE",
            skill_id=",".join(canonical_ids),
            role_key=None,
            payload_sha256=payload_digest,
            metadata={
                "mature_ids": canonical_ids,
                "class_w_digest": class_w_digest,
                "sleep_cycle": self.sleep_cycle,
                "graduated_from_revocable": bool(graduate_from_revocable),
                "consent_token_digest": token_digest,
            },
        )

    def record_sleep_quarantine(
        self,
        skill_ids: Sequence[str],
        attempted_cycle: int,
        cumulative_drift: float,
        max_drift_limit: float,
    ) -> LedgerEvent:
        """Record a fail-closed Class-W sleep quarantine event in D_audit (0 mutation in D_serve)."""
        canonical_ids = sorted(set(str(s) for s in skill_ids))
        return self._append_event(
            event_type="SLEEP_QUARANTINE",
            skill_id=",".join(canonical_ids),
            role_key=None,
            payload_sha256=sha256_bytes(b"SLEEP_DRIFT_QUARANTINED"),
            metadata={
                "attempted_cycle": int(attempted_cycle),
                "cumulative_drift": round(float(cumulative_drift), 8),
                "max_drift_limit": round(float(max_drift_limit), 8),
            },
        )

    def project_serve_manifest(self) -> Dict[str, Any]:
        """Pure `D_serve` projection: canonical sorted live skills and payload digests ONLY."""
        live = sorted(self.cstar.project_to_serve())
        return {
            "live_skills": live,
            "live_payload_digests": {sid: self.live_payload_digests[sid] for sid in live if sid in self.live_payload_digests},
        }

    def serve_digest(self) -> str:
        """SHA-256 of the serving projection `D_serve` (Hot == Cold invariant!)."""
        return sha256_bytes(canonical_json_bytes(self.project_serve_manifest()))

    def audit_digest(self) -> str:
        """SHA-256 of the full `D_audit` state (chain tip + C* tombstones + consolidation log)."""
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "chain_tip": self.events[-1].entry_hash if self.events else GENESIS_HASH,
                    "event_count": len(self.events),
                    "cstar": self.cstar.to_dict(),
                    "consolidated_skills": sorted(self.consolidated_skills),
                    "sleep_cycle": self.sleep_cycle,
                    "rejection_tick_count": self.rejection_tick_count,
                }
            )
        )

    def verify_chain(self) -> bool:
        """Cryptographically audit every SHA-256 link, per-event RootCredential HMAC, AND full
        chronological event-to-state replay parity (`cstar`, `skill_tiers`, `live_payload_digests`,
        `consolidated_skills`, `used_consent_tokens`, `sleep_cycle`, `rejection_tick_count`).
        """
        if not self.cstar.validate_invariants():
            return False

        prev = GENESIS_HASH
        replayed_cstar = CStarTwoPhaseSemilattice()
        replayed_digests: Dict[str, str] = {}
        replayed_tiers: Dict[str, str] = {}
        replayed_unlocks: Dict[str, int] = {}
        replayed_pinned: Dict[str, int] = {}
        replayed_consolidated: Set[str] = set()
        replayed_used_tokens: Set[str] = set()
        replayed_sleep_cycle: int = 0
        replayed_rejections: int = 0

        for idx, ev in enumerate(self.events):
            if ev.seq != idx or ev.prev_hash != prev:
                return False
            expected = LedgerEvent.compute_hash(
                seq=ev.seq,
                event_type=ev.event_type,
                skill_id=ev.skill_id,
                role_key=ev.role_key,
                payload_sha256=ev.payload_sha256,
                prev_hash=ev.prev_hash,
                metadata=ev.metadata,
            )
            if not hmac.compare_digest(expected, ev.entry_hash):
                return False
            if not self.root_credential.verify_event_mac(ev.entry_hash, ev.event_mac):
                return False

            meta = ev.metadata or {}
            if ev.event_type == "ENROLL":
                admitted, _ = replayed_cstar.enroll(ev.skill_id, role_key=ev.role_key)
                if not admitted:
                    return False
                try:
                    tier_enum = RevocabilityTier(meta.get("tier", RevocabilityTier.TIME_LOCKED.value))
                except ValueError:
                    return False
                replayed_digests[ev.skill_id] = str(ev.payload_sha256)
                replayed_tiers[ev.skill_id] = tier_enum.value
                replayed_unlocks[ev.skill_id] = int(meta.get("unlock_cycle", 0))
                replayed_pinned[ev.skill_id] = int(meta.get("pinned_epoch_id", 0))
            elif ev.event_type == "ROLE_REFUSE":
                admitted, _ = replayed_cstar.enroll(ev.skill_id, role_key=ev.role_key)
                if admitted:
                    return False
                replayed_rejections += 1
            elif ev.event_type == "EXCISE":
                if ev.skill_id in replayed_consolidated or ev.skill_id in replayed_cstar.graduated_skills:
                    return False
                replayed_cstar.excise(ev.skill_id)
                replayed_digests.pop(ev.skill_id, None)
                replayed_tiers.pop(ev.skill_id, None)
                replayed_unlocks.pop(ev.skill_id, None)
                replayed_pinned.pop(ev.skill_id, None)
            elif ev.event_type == "CONSOLIDATE":
                mature_ids = sorted(set(str(s) for s in (meta.get("mature_ids") or [])))
                if not mature_ids:
                    return False
                grad = bool(meta.get("graduated_from_revocable", False))
                for sid in mature_ids:
                    if sid in replayed_consolidated or sid in replayed_cstar.graduated_skills:
                        return False
                    if not replayed_cstar.is_live(sid):
                        return False
                    tier_val = replayed_tiers.get(sid, RevocabilityTier.TIME_LOCKED.value)
                    unlock_cyc = replayed_unlocks.get(sid, 0)
                    ok, _ = can_graduate_to_class_w(
                        current_cycle=replayed_sleep_cycle,
                        tier=tier_val,
                        unlock_cycle=unlock_cyc,
                        consent_valid=True,
                    )
                    if not ok:
                        return False
                tok_dig = str(meta.get("consent_token_digest") or "")
                if tok_dig:
                    if tok_dig in replayed_used_tokens:
                        return False
                    replayed_used_tokens.add(tok_dig)
                replayed_consolidated.update(mature_ids)
                replayed_sleep_cycle += 1
                if int(meta.get("sleep_cycle", replayed_sleep_cycle)) != replayed_sleep_cycle:
                    return False
                if grad:
                    for sid in mature_ids:
                        replayed_cstar.graduate_to_class_w(sid)
                        replayed_digests.pop(sid, None)
                        replayed_tiers.pop(sid, None)
                        replayed_unlocks.pop(sid, None)
                        replayed_pinned.pop(sid, None)
            elif ev.event_type == "SLEEP_QUARANTINE":
                pass
            else:
                return False

            prev = ev.entry_hash

        if replayed_cstar.to_dict() != self.cstar.to_dict():
            return False
        if replayed_digests != self.live_payload_digests:
            return False
        if replayed_tiers != self.skill_tiers:
            return False
        if replayed_unlocks != self.skill_unlock_cycles:
            return False
        if replayed_pinned != self.skill_pinned_epochs:
            return False
        if replayed_consolidated != self.consolidated_skills:
            return False
        if replayed_used_tokens != self.used_consent_tokens:
            return False
        if replayed_sleep_cycle != self.sleep_cycle:
            return False
        if replayed_rejections != self.rejection_tick_count:
            return False
        return True

    def _unsigned_state_dict(self) -> Dict[str, Any]:
        return {
            "root_id": self.root_credential.root_id,
            "root_fingerprint": self.root_credential.public_key_fingerprint(),
            "cstar": self.cstar.to_dict(),
            "events": [ev.to_dict() for ev in self.events],
            "live_payload_digests": {k: self.live_payload_digests[k] for k in sorted(self.live_payload_digests)},
            "skill_tiers": {k: self.skill_tiers[k] for k in sorted(self.skill_tiers)},
            "skill_unlock_cycles": {k: self.skill_unlock_cycles[k] for k in sorted(self.skill_unlock_cycles)},
            "skill_pinned_epochs": {k: self.skill_pinned_epochs[k] for k in sorted(self.skill_pinned_epochs)},
            "consolidated_skills": sorted(self.consolidated_skills),
            "used_consent_tokens": sorted(self.used_consent_tokens),
            "sleep_cycle": self.sleep_cycle,
            "rejection_tick_count": self.rejection_tick_count,
            "tx_counter": self._tx_counter,
        }

    def typed_audit_digest(self) -> str:
        """Collision-free `M3` type-tagged TLV digest over full `D_audit` state (`encode_typed_tlv`)."""
        return sha256_typed_tlv(self._unsigned_state_dict())

    def serialize_state(self) -> bytes:
        unsigned_dict = self._unsigned_state_dict()
        unsigned_bytes = canonical_json_bytes(unsigned_dict)
        payload = dict(unsigned_dict)
        payload["state_mac"] = self.root_credential.sign_ledger_state(unsigned_bytes)
        return canonical_json_bytes(payload)

    def persist(self, wal_dir: Optional[Path | str] = None) -> str:
        store = AtomicWALStore(wal_dir) if wal_dir is not None else self.wal
        if store is None:
            raise ValueError("No wal_dir configured on TwoWorldLedger.")
        self._tx_counter += 1
        img = AtomicWALStore.encode_image(epoch=self._tx_counter, payload=self.serialize_state())
        digest = store.commit_image(tx_id=self._tx_counter, image_bytes=img)
        store.truncate_deltas()
        self._events_since_checkpoint = 0
        return digest

    def _apply_replayed_event(self, ev: LedgerEvent) -> None:
        """Deterministically apply one verified `LedgerEvent` delta onto live ledger state."""
        meta = ev.metadata or {}
        if ev.event_type == "ENROLL":
            admitted, _ = self.cstar.enroll(ev.skill_id, role_key=ev.role_key)
            if not admitted:
                raise ValueError(f"WAL_DELTA_REPLAY_ERROR: ENROLL rejected for {ev.skill_id!r}.")
            tier_enum = RevocabilityTier(meta.get("tier", RevocabilityTier.TIME_LOCKED.value))
            self.live_payload_digests[ev.skill_id] = str(ev.payload_sha256)
            self.skill_tiers[ev.skill_id] = tier_enum.value
            self.skill_unlock_cycles[ev.skill_id] = int(meta.get("unlock_cycle", 0))
            self.skill_pinned_epochs[ev.skill_id] = int(meta.get("pinned_epoch_id", 0))
        elif ev.event_type == "ROLE_REFUSE":
            admitted, _ = self.cstar.enroll(ev.skill_id, role_key=ev.role_key)
            if admitted:
                raise ValueError(f"WAL_DELTA_REPLAY_ERROR: ROLE_REFUSE unexpectedly admitted {ev.skill_id!r}.")
            self.rejection_tick_count += 1
        elif ev.event_type == "EXCISE":
            if ev.skill_id in self.consolidated_skills or ev.skill_id in self.cstar.graduated_skills:
                raise ValueError(f"WAL_DELTA_REPLAY_ERROR: cannot excise graduated skill {ev.skill_id!r}.")
            self.cstar.excise(ev.skill_id)
            self.live_payload_digests.pop(ev.skill_id, None)
            self.skill_tiers.pop(ev.skill_id, None)
            self.skill_unlock_cycles.pop(ev.skill_id, None)
            self.skill_pinned_epochs.pop(ev.skill_id, None)
        elif ev.event_type == "CONSOLIDATE":
            mature_ids = sorted(set(str(s) for s in (meta.get("mature_ids") or [])))
            if not mature_ids:
                raise ValueError("WAL_DELTA_REPLAY_ERROR: empty mature_ids in CONSOLIDATE.")
            grad = bool(meta.get("graduated_from_revocable", False))
            for sid in mature_ids:
                if sid in self.consolidated_skills or sid in self.cstar.graduated_skills:
                    raise ValueError(f"WAL_DELTA_REPLAY_ERROR: duplicate graduation for {sid!r}.")
                if not self.cstar.is_live(sid):
                    raise ValueError(f"WAL_DELTA_REPLAY_ERROR: non-live consolidation for {sid!r}.")
                tier_val = self.skill_tiers.get(sid, RevocabilityTier.TIME_LOCKED.value)
                unlock_cyc = self.skill_unlock_cycles.get(sid, 0)
                ok, reason = can_graduate_to_class_w(
                    current_cycle=self.sleep_cycle,
                    tier=tier_val,
                    unlock_cycle=unlock_cyc,
                    consent_valid=True,
                )
                if not ok:
                    raise ValueError(f"WAL_DELTA_REPLAY_ERROR: {reason}")
            tok_dig = str(meta.get("consent_token_digest") or "")
            if tok_dig:
                if tok_dig in self.used_consent_tokens:
                    raise ValueError("WAL_DELTA_REPLAY_ERROR: duplicate consent_token_digest.")
                self.used_consent_tokens.add(tok_dig)
            self.consolidated_skills.update(mature_ids)
            self.sleep_cycle += 1
            if grad:
                for sid in mature_ids:
                    self.cstar.graduate_to_class_w(sid)
                    self.live_payload_digests.pop(sid, None)
                    self.skill_tiers.pop(sid, None)
                    self.skill_unlock_cycles.pop(sid, None)
                    self.skill_pinned_epochs.pop(sid, None)
        elif ev.event_type == "SLEEP_QUARANTINE":
            pass
        else:
            raise ValueError(f"WAL_DELTA_REPLAY_ERROR: unknown event_type {ev.event_type!r}.")
        self.events.append(ev)

    @classmethod
    def load(
        cls,
        wal_dir: Path | str,
        root_credential: Optional[RootCredential] = None,
    ) -> "TwoWorldLedger":
        store = AtomicWALStore(wal_dir)
        img = store.recover()
        if img is None:
            if store.has_corrupt_state():
                raise ValueError(
                    "CORRUPTED_LEDGER_STATE: state.bin exists on disk but failed integrity verification "
                    "with no valid WAL; refusing to reset TwoWorldLedger and wipe sticky tombstones."
                )
            return cls(root_credential=root_credential, wal_dir=wal_dir)
        if root_credential is None:
            raise ValueError(
                "TwoWorldLedger.load requires the matching RootCredential to authenticate persisted WAL state."
            )
        decoded = AtomicWALStore.decode_image(img)
        if decoded is None:
            raise ValueError("Corrupted WAL snapshot image detected during recovery.")
        epoch, payload_bytes = decoded
        data = json.loads(payload_bytes.decode("ascii"))
        if not isinstance(data, dict):
            raise ValueError("Persisted WAL snapshot payload must be a JSON object.")

        stored_root_id = data.get("root_id")
        stored_fp = data.get("root_fingerprint")
        if (
            stored_root_id != root_credential.root_id
            or not isinstance(stored_fp, str)
            or not hmac.compare_digest(stored_fp, root_credential.public_key_fingerprint())
        ):
            raise ValueError(
                "ROOT_CREDENTIAL_MISMATCH: persisted WAL root_id/root_fingerprint does not match RootCredential."
            )

        state_mac = data.get("state_mac")
        unsigned_data = {k: v for k, v in data.items() if k != "state_mac"}
        unsigned_bytes = canonical_json_bytes(unsigned_data)
        if not root_credential.verify_ledger_state(unsigned_bytes, state_mac):
            raise ValueError("WAL_STATE_MAC_INVALID: persisted ledger state failed RootCredential HMAC verification.")

        ledger = cls(root_credential=root_credential, wal_dir=wal_dir)
        ledger.cstar = CStarTwoPhaseSemilattice.from_dict(data["cstar"])
        ledger.events = [LedgerEvent.from_dict(e) for e in data["events"]]
        ledger.live_payload_digests = {str(k): str(v) for k, v in data["live_payload_digests"].items()}
        ledger.skill_tiers = {str(k): str(v) for k, v in (data.get("skill_tiers") or {}).items()}
        ledger.skill_unlock_cycles = {
            str(k): int(v) for k, v in (data.get("skill_unlock_cycles") or {}).items()
        }
        ledger.skill_pinned_epochs = {
            str(k): int(v) for k, v in (data.get("skill_pinned_epochs") or {}).items()
        }
        ledger.consolidated_skills = set(str(x) for x in data.get("consolidated_skills", ()))
        ledger.used_consent_tokens = set(str(x) for x in data.get("used_consent_tokens", ()))
        ledger.sleep_cycle = int(data.get("sleep_cycle", 0))
        ledger.rejection_tick_count = int(data.get("rejection_tick_count", 0))
        ledger._tx_counter = max(int(data.get("tx_counter", epoch)), epoch)

        # Replay any authenticated incremental `CATHDEL1` event deltas appended after the snapshot
        if store.delta_path.exists():
            raw_deltas = store._read_bytes_safe(store.delta_path)
            delta_frames = AtomicWALStore.iter_valid_delta_frames(raw_deltas)
            for f_seq, f_tx_id, dbytes in delta_frames:
                dobj = json.loads(dbytes.decode("ascii"))
                if not isinstance(dobj, dict) or not isinstance(dobj.get("event"), dict):
                    raise ValueError("WAL_DELTA_CORRUPTED: delta payload must be a JSON object with event.")
                d_mac = dobj.get("delta_mac")
                d_unsigned = {"tx_id": int(f_tx_id), "event": dobj["event"]}
                if not root_credential.verify_ledger_state(canonical_json_bytes(d_unsigned), d_mac):
                    raise ValueError(
                        "WAL_DELTA_MAC_INVALID: incremental WAL delta failed RootCredential HMAC verification."
                    )
                ev = LedgerEvent.from_dict(dobj["event"])
                if ev.seq != f_seq:
                    raise ValueError(f"WAL_DELTA_CORRUPTED: frame seq {f_seq} != event seq {ev.seq}.")
                if ev.seq < len(ledger.events):
                    # Already included in the compacted snapshot -> verify exact digest match idempotently
                    if not hmac.compare_digest(ledger.events[ev.seq].entry_hash, ev.entry_hash):
                        raise ValueError("WAL_DELTA_CONFLICT: delta frame conflicts with compacted snapshot.")
                    continue
                if ev.seq != len(ledger.events):
                    raise ValueError(
                        f"WAL_DELTA_GAP: expected next event seq {len(ledger.events)}, got {ev.seq}."
                    )
                ledger._apply_replayed_event(ev)
                ledger._tx_counter = max(ledger._tx_counter, int(f_tx_id))
                ledger._events_since_checkpoint += 1

        if not ledger.verify_chain():
            raise ValueError("Recovered ledger failed cryptographic hash-chain / event-replay verification.")
        return ledger
