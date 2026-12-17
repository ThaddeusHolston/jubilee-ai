"""Jubilee AI v5.0 — Pillar 3: Bitemporal Supersession-Excision Lattice, Monotonic
Publication Fence, Orthonormal Paraphrase Quotient, Conformal OOD Gate & Silent Drift Monitor.

Pure NumPy + standard library (zero `assert` statements, `-O` safe).
Mirrors:
  - `lean/V5M13BitemporalSupersessionHeap.lean`
  - `lean/V5M14MonotonicPublicationFence.lean`
  - `lean/V5M15ParaphraseOrthonormalQuotient.lean`
  - `lean/V5M16CappedConditionalSPRT.lean`
  - `lean/V5M17ComposedOODCertificate.lean`
  - `lean/V5M18SilentDriftFrontierMonitor.lean`
  - `lean/V5M39GeneralLeCamPinskerDriftFloor.lean`
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import heapq
import math
import threading
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import numpy as np

from ._guards import (
    encode_typed_tlv,
    require_finite_array,
    require_finite_float,
    require_strict_int,
    require_utf8_str,
)


def _require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


# ============================================================================
# 1. Bitemporal Supersession-Excision Store (`V5-M13`) & Publication Fence (`V5-M14`)
# ============================================================================


@dataclass(frozen=True)
class BitemporalFactRecord:
    """Immutable versioned fact in `(valid_time x transaction_time)` (`V5-M13`)."""

    key: str
    valid_time: int
    tx_time: int
    event_id: int
    payload: bytes

    def __post_init__(self) -> None:
        k = require_utf8_str(self.key, "key", allow_empty=False)
        vt = require_strict_int(self.valid_time, "valid_time")
        tt = require_strict_int(self.tx_time, "tx_time")
        eid = require_strict_int(self.event_id, "event_id")
        if not isinstance(self.payload, (bytes, bytearray, memoryview)):
            raise TypeError(f"payload must be bytes-like, got {type(self.payload).__name__}.")
        object.__setattr__(self, "key", k)
        object.__setattr__(self, "valid_time", vt)
        object.__setattr__(self, "tx_time", tt)
        object.__setattr__(self, "event_id", eid)
        object.__setattr__(self, "payload", bytes(self.payload))


@dataclass(frozen=True)
class ReadPin:
    """Opaque single-use publication-fence capability preventing ABA & check/emit TOCTOU (`V5-M14`)."""

    generation: int
    pin_id: int
    fence_id: int
    snapshot: Any = None


class MonotonicPublicationFence:
    """Thread-safe monotonic commit-generation fence preventing stale KV/logit escape under ABA (`V5-M14`)."""

    def __init__(self, initial_gen: int = 0) -> None:
        gen = require_strict_int(initial_gen, "initial_gen", min_value=0)
        self._gen = gen
        self._next_pin_id = 1
        self._consumed_pins: Set[int] = set()
        self._lock = threading.RLock()

    @property
    def current_generation(self) -> int:
        with self._lock:
            return self._gen

    def advance_commit(self) -> int:
        with self._lock:
            self._gen += 1
            return self._gen

    def begin_read_pin(self) -> int:
        with self._lock:
            return self._gen

    def can_publish(self, pinned_gen: int) -> bool:
        """Accept emission iff `pinned_gen == current_generation` (rejects strictly older pins & ABA)."""
        pg = require_strict_int(pinned_gen, "pinned_gen", min_value=0)
        with self._lock:
            return pg == self._gen

    def begin_fenced_pin(self, snapshot: Any = None) -> ReadPin:
        """Issue a single-use fence-bound `ReadPin` capability pinned to `current_generation`."""
        with self._lock:
            pid = self._next_pin_id
            self._next_pin_id += 1
            return ReadPin(generation=self._gen, pin_id=pid, fence_id=id(self), snapshot=snapshot)

    def publish_if_current(
        self,
        pin: ReadPin,
        emit_fn: Callable[[Any], Any],
    ) -> Tuple[bool, Any]:
        """Atomically verify `pin` is unconsumed & current under lock, consume it, and run `emit_fn(pin.snapshot)`."""
        if not isinstance(pin, ReadPin):
            raise TypeError(f"pin must be ReadPin, got {type(pin).__name__}.")
        if not callable(emit_fn):
            raise TypeError("emit_fn must be callable.")
        with self._lock:
            if pin.fence_id != id(self) or pin.pin_id in self._consumed_pins or pin.generation != self._gen:
                return False, None
            self._consumed_pins.add(pin.pin_id)
            return True, emit_fn(pin.snapshot)


class BitemporalSupersessionStore:
    """Church-Rosser confluent bitemporal supersession + sticky excision store (`V5-M13`).

    - Serves the highest surviving `(valid_time, tx_time, event_id)` per key in `O(1)` amortized
      via per-key max-heap with eager & lazy sticky-tombstone purging (`O(log n)` insert/excise).
    - Supports BOTH `excise_id(event_id)` AND `excise_key_range(key, tx_cutoff)`, immediately
      scrubbing excised records from live heaps & history maps (`0` GDPR zombie retention!).
    - Retroactively excising a superseder restores the prior surviving version bit-identically
      (`Hot == Cold`), surfaces equal-`(vt, tt)` write conflicts explicitly, and tracks an
      embedded `MonotonicPublicationFence` (`V5-M14`) preventing ABA stale publications!
    """

    def __init__(self) -> None:
        self._records_by_id: Dict[int, BitemporalFactRecord] = {}
        self._live_by_key: Dict[str, Dict[int, BitemporalFactRecord]] = {}
        self._heaps: Dict[str, List[Tuple[int, int, int, int]]] = {}  # key -> max-heap of (-vt, -tt, -id, id)
        self._excised_ids: Set[int] = set()
        self._excised_ranges: Dict[str, int] = {}  # key -> max excised tx_time cutoff
        self._fence = MonotonicPublicationFence(0)
        self._lock = threading.RLock()

    @property
    def publication_generation(self) -> int:
        return self._fence.current_generation

    @property
    def fence(self) -> MonotonicPublicationFence:
        return self._fence

    def begin_read_pin(self) -> int:
        return self._fence.begin_read_pin()

    def can_publish(self, pinned_gen: int) -> bool:
        return self._fence.can_publish(pinned_gen)

    def _is_excised(self, rec: BitemporalFactRecord) -> bool:
        if rec.event_id in self._excised_ids:
            return True
        cutoff = self._excised_ranges.get(rec.key)
        return cutoff is not None and rec.tx_time <= cutoff

    def supersede(
        self,
        key: str,
        valid_time: int,
        tx_time: int,
        event_id: int,
        payload: bytes,
    ) -> bool:
        """Append immutable versioned fact (idempotent on identical event_id; rejects conflicting duplicate event_id)."""
        k = require_utf8_str(key, "key", allow_empty=False)
        vt = require_strict_int(valid_time, "valid_time")
        tt = require_strict_int(tx_time, "tx_time")
        eid = require_strict_int(event_id, "event_id")
        if not isinstance(payload, (bytes, bytearray, memoryview)):
            raise TypeError(f"payload must be bytes-like, got {type(payload).__name__}.")
        rec = BitemporalFactRecord(k, vt, tt, eid, bytes(payload))
        with self._lock:
            if self._is_excised(rec):
                return False
            existing = self._records_by_id.get(eid)
            if existing is not None:
                if existing == rec:
                    return False
                raise ValueError(f"CONFLICTING_DUPLICATE_EVENT_ID: event_id={eid} already bound to a different record.")
            self._records_by_id[eid] = rec
            self._live_by_key.setdefault(rec.key, {})[eid] = rec
            heap = self._heaps.setdefault(rec.key, [])
            heapq.heappush(heap, (-rec.valid_time, -rec.tx_time, -rec.event_id, rec.event_id))
            self._fence.advance_commit()
            return True

    def _cleanup_empty_key_locked(self, key: str) -> None:
        live_map = self._live_by_key.get(key)
        if not live_map:
            self._live_by_key.pop(key, None)
            self._heaps.pop(key, None)
            return
        heap = self._heaps.get(key)
        if heap is not None and len(heap) > 2 * len(live_map) + 8:
            rebuilt = [(-r.valid_time, -r.tx_time, -r.event_id, r.event_id) for r in live_map.values()]
            heapq.heapify(rebuilt)
            self._heaps[key] = rebuilt

    def excise_id(self, event_id: int) -> bool:
        """Sticky retroactive excision of `event_id` (restores prior superseded version `Hot == Cold`)."""
        eid = require_strict_int(event_id, "event_id")
        with self._lock:
            self._excised_ids.add(eid)
            rec = self._records_by_id.pop(eid, None)
            if rec is not None:
                live_map = self._live_by_key.get(rec.key)
                if live_map is not None:
                    live_map.pop(eid, None)
                self._cleanup_empty_key_locked(rec.key)
            self._fence.advance_commit()
            return rec is not None

    def excise_key_range(self, key: str, tx_time_cutoff: int) -> int:
        """Subject-level sticky excision of all events on `key` with `tx_time <= tx_time_cutoff`."""
        k = require_utf8_str(key, "key", allow_empty=False)
        cutoff = require_strict_int(tx_time_cutoff, "tx_time_cutoff")
        with self._lock:
            prev = self._excised_ranges.get(k)
            eff_cut = cutoff if prev is None else max(prev, cutoff)
            self._excised_ranges[k] = eff_cut
            removed = 0
            live_map = self._live_by_key.get(k)
            if live_map is not None:
                to_drop = [eid for eid, r in live_map.items() if r.tx_time <= eff_cut]
                for eid in to_drop:
                    live_map.pop(eid, None)
                    self._records_by_id.pop(eid, None)
                    removed += 1
                self._cleanup_empty_key_locked(k)
            self._fence.advance_commit()
            return removed

    def _prune_heap_top_locked(self, key: str) -> Optional[BitemporalFactRecord]:
        heap = self._heaps.get(key)
        live_map = self._live_by_key.get(key)
        if not heap or not live_map:
            self._heaps.pop(key, None)
            self._live_by_key.pop(key, None)
            return None
        while heap:
            _nvt, _ntt, _nid, eid = heap[0]
            rec = live_map.get(eid)
            if (
                rec is None
                or rec.key != key
                or self._is_excised(rec)
                or (-rec.valid_time, -rec.tx_time, -rec.event_id) != (_nvt, _ntt, _nid)
            ):
                heapq.heappop(heap)
                continue
            return rec
        self._heaps.pop(key, None)
        return None

    def serve(self, key: str) -> Optional[BitemporalFactRecord]:
        """Return latest surviving version for `key` (`0%` stale bleed)."""
        k = require_utf8_str(key, "key", allow_empty=False)
        with self._lock:
            return self._prune_heap_top_locked(k)

    def serve_fenced(self, key: str) -> Tuple[Optional[BitemporalFactRecord], ReadPin]:
        """Atomically read `serve(key)` paired with a single-use `ReadPin` on the store's publication fence."""
        k = require_utf8_str(key, "key", allow_empty=False)
        with self._lock:
            rec = self._prune_heap_top_locked(k)
            pin = self._fence.begin_fenced_pin(snapshot=rec)
            return rec, pin

    def has_equal_version_conflict(self, key: str) -> bool:
        """Surface whether >= 2 distinct surviving payloads tie on the top `(valid_time, tx_time)`."""
        k = require_utf8_str(key, "key", allow_empty=False)
        with self._lock:
            top = self._prune_heap_top_locked(k)
            if top is None:
                return False
            live_map = self._live_by_key.get(k, {})
            payloads = {
                r.payload
                for r in live_map.values()
                if not self._is_excised(r) and r.valid_time == top.valid_time and r.tx_time == top.tx_time
            }
            return len(payloads) >= 2

    def as_of(self, key: str, max_valid_time: int, max_tx_time: int) -> Optional[BitemporalFactRecord]:
        """Bitemporal `(vt x tt)` point-in-time query over surviving records."""
        k = require_utf8_str(key, "key", allow_empty=False)
        mvt = require_strict_int(max_valid_time, "max_valid_time")
        mtt = require_strict_int(max_tx_time, "max_tx_time")
        with self._lock:
            live_map = self._live_by_key.get(k)
            if not live_map:
                return None
            cands = [
                r
                for r in live_map.values()
                if not self._is_excised(r) and r.valid_time <= mvt and r.tx_time <= mtt
            ]
            if not cands:
                return None
            return max(cands, key=lambda r: (r.valid_time, r.tx_time, r.event_id))

    def serving_digest(self) -> str:
        """Canonical collision-free TLV SHA-256 over the live serving map (invariant to arrival/excision order)."""
        with self._lock:
            items: List[Tuple[str, int, int, int, bytes]] = []
            for k in sorted(list(self._live_by_key.keys())):
                rec = self._prune_heap_top_locked(k)
                if rec is not None:
                    items.append((k, rec.valid_time, rec.tx_time, rec.event_id, rec.payload))
            max_it = max(100_000, len(items) * 8 + 64)
            return hashlib.sha256(
                encode_typed_tlv(("BITEMPORAL_SERVE_V5_M13", tuple(items)), max_items=max_it)
            ).hexdigest()


# ============================================================================
# 2. Orthonormal Paraphrase Quotient Router (`V5-M15`) & Composed OOD Gate (`V5-M17`)
# ============================================================================


class OrthonormalParaphraseQuotientRouter:
    """Paraphrase-equivariant affine quotient router `(I - U_k U_k^T)(x - c_k)` (`V5-M15`)
    with optional Compact Ellipsoid Penalty defending against white-box `U_k c` runaway aliasing."""

    def __init__(self) -> None:
        # sid -> (center c_k, ortho basis U_k, subspace stds D_k, max Mahalanobis radius R_k)
        self._skills: Dict[int, Tuple[np.ndarray, np.ndarray, np.ndarray, float]] = {}

    def fit_skill(self, skill_id: int, train_embeddings: np.ndarray, *, max_rank: int = 8) -> None:
        """Fit per-skill affine paraphrase subspace & compact ellipsoid envelope strictly from training embeddings."""
        sid = require_strict_int(skill_id, "skill_id")
        mrank = require_strict_int(max_rank, "max_rank", min_value=0)
        X = require_finite_array(train_embeddings, "train_embeddings", ndim=2, normalize_signed_zero=True)
        _require(X.shape[0] >= 2 and X.shape[1] >= 1, "need at least 2 training embeddings with d >= 1")
        d = int(X.shape[1])
        x_abs_max = float(np.max(np.abs(X)))
        if x_abs_max > 0.0:
            _, exp_m = math.frexp(x_abs_max)
            Xs = np.ldexp(X, -exp_m)
        else:
            exp_m = 0
            Xs = X
        center_s = np.mean(Xs, axis=0)
        Xc_s = Xs - center_s[None, :]
        _u, s_s, vt = np.linalg.svd(Xc_s, full_matrices=False)
        # Never allow rank r >= d (which would collapse quotient R^d / span(U_k) to {0}!)
        max_safe_rank = max(0, d - 1)
        if exp_m >= 0:
            thresh_s = math.ldexp(1e-10, -exp_m)
            r_nonzero = int(np.sum(s_s > thresh_s))
        else:
            r_nonzero = int(np.sum(np.ldexp(s_s, exp_m) > 1e-10))
        r = min(mrank, r_nonzero, max_safe_rank)
        U = vt[:r, :].T.copy()  # (d, r), exact U^T U = I_r
        center = np.ldexp(center_s, exp_m)
        _require(bool(np.all(np.isfinite(center))) and bool(np.all(np.isfinite(U))), "fit_skill non-finite model")
        if r > 0:
            coords_s = Xc_s @ U  # (n, r)
            std_s = np.std(coords_s, axis=0)
            coord_stds = np.ldexp(std_s, exp_m) + 1e-3
            _require(bool(np.all(np.isfinite(coord_stds))) and bool(np.all(coord_stds > 0.0)), "fit_skill non-finite scales")
            # Evaluate radii in scaled coordinates to avoid overflow/underflow at extreme scales (`B03-03`)
            eps_s = math.ldexp(1e-3, -exp_m) if exp_m > -1000 else float("inf")
            denom_s = std_s + eps_s if math.isfinite(eps_s) else np.ldexp(coord_stds, -exp_m)
            radii = np.linalg.norm(coords_s / denom_s[None, :], axis=1)
            max_rad = float(np.max(radii))
            _require(math.isfinite(max_rad), "fit_skill non-finite radius")
        else:
            coord_stds = np.zeros((0,), dtype=np.float64)
            max_rad = 0.0
        for arr in (center, U, coord_stds):
            arr.setflags(write=False)
        self._skills[sid] = (center, U, coord_stds, max_rad)

    def excise_skill(self, skill_id: int) -> bool:
        sid = require_strict_int(skill_id, "skill_id")
        return self._skills.pop(sid, None) is not None

    def orthogonal_residual_sq(self, skill_id: int, x: np.ndarray) -> float:
        """Compute `||(I - U_k U_k^T)(x - c_k)||_2^2` (exact coset invariant on `R^d / span(U_k)`)."""
        sid = require_strict_int(skill_id, "skill_id")
        center, U, _stds, _rmax = self._skills[sid]
        xv = require_finite_array(x, "x", normalize_signed_zero=True).reshape(-1)
        _require(xv.shape == center.shape, f"x dim mismatch: expected {center.shape}, got {xv.shape}")
        with np.errstate(over="ignore", invalid="ignore"):
            diff = xv - center
        _require(bool(np.all(np.isfinite(diff))), "orthogonal_residual_sq diff overflowed")
        d_max = float(np.max(np.abs(diff))) if diff.size > 0 else 0.0
        if d_max == 0.0:
            return 0.0
        if U.shape[1] > 0:
            _, exp_d = math.frexp(d_max)
            diff_s = np.ldexp(diff, -exp_d)
            res_s = diff_s - (U @ (U.T @ diff_s))
            r_s_norm = float(np.linalg.norm(res_s))
            if r_s_norm == 0.0:
                return 0.0
            res_norm = math.ldexp(r_s_norm, exp_d) if exp_d < 1020 else float("inf")
            val = res_norm * res_norm if math.isfinite(res_norm) and res_norm < 1e154 else float("inf")
        else:
            val = float(np.dot(diff, diff))
        _require(math.isfinite(val), "orthogonal_residual_sq overflowed")
        return val

    def compact_ellipsoid_penalty(
        self,
        skill_id: int,
        x: np.ndarray,
        *,
        radius_slack: float = 1.25,
    ) -> float:
        """Compact in-subspace ellipsoid penalty `max(0, ||D_k^-1 U_k^T (x - c_k)||^2 - (slack * R_k)^2)`.

        Zero inside the skill's observed paraphrase envelope; grows quadratically outside to
        block white-box `x = c_k + U_k c` runaway coset aliasing (`W06-A39-F01` / `W06-A40-F01`).
        """
        sid = require_strict_int(skill_id, "skill_id")
        slack = require_finite_float(radius_slack, "radius_slack", min_value=1.0)
        center, U, coord_stds, max_rad = self._skills[sid]
        xv = require_finite_array(x, "x", normalize_signed_zero=True).reshape(-1)
        _require(xv.shape == center.shape, f"x dim mismatch: expected {center.shape}, got {xv.shape}")
        if U.shape[1] == 0:
            return 0.0
        with np.errstate(over="ignore", invalid="ignore"):
            diff = xv - center
        _require(bool(np.all(np.isfinite(diff))), "compact_ellipsoid_penalty diff overflowed")
        d_max = float(np.max(np.abs(diff)))
        if d_max == 0.0:
            return 0.0
        _, exp_d = math.frexp(d_max)
        diff_s = np.ldexp(diff, -exp_d)
        coords_s = U.T @ diff_s
        # Scale coord_stds by the same 2^-exp_d factor to avoid overflow/underflow (`B03-03`)
        stds_s = np.ldexp(coord_stds, -exp_d)
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            scaled = coords_s / stds_s
        _require(bool(np.all(np.isfinite(scaled))), "compact_ellipsoid_penalty scaled overflowed")
        norm_sq = float(np.dot(scaled, scaled))
        bound_sq = (slack * max_rad) ** 2
        pen = max(0.0, norm_sq - bound_sq)
        _require(math.isfinite(pen), "compact_ellipsoid_penalty overflowed")
        return pen

    def compact_tube_residual_sq(
        self,
        skill_id: int,
        x: np.ndarray,
        *,
        radius_slack: float = 1.25,
    ) -> float:
        """Combined orthogonal quotient residual + compact in-subspace ellipsoid penalty."""
        return self.orthogonal_residual_sq(skill_id, x) + self.compact_ellipsoid_penalty(
            skill_id, x, radius_slack=radius_slack
        )

    def route(
        self,
        x: np.ndarray,
        *,
        compact_ellipsoid: bool = False,
        radius_slack: float = 1.25,
    ) -> Tuple[int, float, float]:
        """Return `(best_skill_id, best_resid_sq, second_minus_first_gap)`."""
        _require(len(self._skills) >= 1, "no skills enrolled")
        if type(compact_ellipsoid) is not bool:
            raise ValueError("compact_ellipsoid must be a literal bool.")
        score_fn = (
            (lambda sid: self.compact_tube_residual_sq(sid, x, radius_slack=radius_slack))
            if compact_ellipsoid
            else (lambda sid: self.orthogonal_residual_sq(sid, x))
        )
        scored = sorted(
            ((score_fn(sid), sid) for sid in sorted(self._skills.keys())),
            key=lambda pair: (pair[0], pair[1]),
        )
        best_r, best_sid = scored[0]
        gap = (math.sqrt(scored[1][0]) - math.sqrt(best_r)) if len(scored) >= 2 else float("inf")
        return best_sid, best_r, gap


@dataclass(frozen=True)
class ComposedOODDecision:
    """Composed Conformal + Widened Residual Tube + Wald SPRT + SAFETY OOD decision (`V5-M17`)."""

    admitted: bool
    reason: str
    residual_sq: float
    widened_residual_sq: float
    threshold_tau: float
    sprt_log_lr: float


def calibrate_conformal_threshold(
    calibration_residuals: Sequence[float],
    alpha: float = 0.05,
    *,
    strict_finite_sample: bool = False,
) -> float:
    """Exact finite-sample split-conformal quantile (`k = ceil((1-alpha)*(m+1))`, `V5-M17`).

    When `ceil((1 - alpha) * (m + 1)) > m` (sample size `m` too small for finite-sample
    `1 - alpha` coverage), returns `float('inf')` (or raises `ValueError` if `strict_finite_sample=True`)
    instead of silently clamping to `max(vals)` (`W06-A39-F03`).
    """
    a = require_finite_float(alpha, "alpha")
    _require(0.0 < a < 1.0, "alpha must lie strictly in (0, 1)")
    vals = sorted(require_finite_float(v, "calibration_residuals[]", min_value=0.0) for v in calibration_residuals)
    _require(len(vals) >= 1, "calibration_residuals must be non-empty")
    m = len(vals)
    alpha_frac = Fraction(str(a))
    target = (Fraction(1) - alpha_frac) * (m + 1)
    k = (target.numerator + target.denominator - 1) // target.denominator
    if k > m:
        if strict_finite_sample:
            raise ValueError(f"insufficient calibration samples m={m} for alpha={a} (need k={k} <= m)")
        return float("inf")
    return float(vals[max(1, k) - 1])


def evaluate_composed_ood_gate(
    residual_sq: float,
    precision_error_e: float,
    conformal_tau: float,
    sprt_log_lr: float,
    sprt_accept_threshold: float,
    *,
    safety_veto: bool = False,
) -> ComposedOODDecision:
    """Evaluate `SAFETY > Widened Residual Tube (r + e <= tau) > Wald SPRT` (`V5-M17`) with Kleene finiteness."""
    if type(safety_veto) is not bool:
        raise ValueError(f"safety_veto must be a literal bool, got {type(safety_veto).__name__}.")
    r = require_finite_float(residual_sq, "residual_sq", min_value=0.0)
    e = require_finite_float(precision_error_e, "precision_error_e", min_value=0.0)
    if isinstance(conformal_tau, bool) or not isinstance(conformal_tau, (int, float, np.floating, np.integer)):
        raise ValueError(f"conformal_tau must be numeric, got {type(conformal_tau).__name__}.")
    tau = float(conformal_tau)
    if math.isnan(tau) or tau < 0.0:
        raise ValueError(f"conformal_tau must be non-negative (or +inf), got {conformal_tau!r}.")
    llr = require_finite_float(sprt_log_lr, "sprt_log_lr")
    thr = require_finite_float(sprt_accept_threshold, "sprt_accept_threshold")
    # Exact dyadic widened comparison prevents float64 rounding from consuming error allowance `e` (`B03-02`)
    widened_q = Fraction(r) + Fraction(e)
    widened = r + e
    if math.isfinite(widened) and Fraction(widened) < widened_q:
        widened = math.nextafter(widened, math.inf)
    in_tube = True if math.isinf(tau) else (widened_q <= Fraction(tau))
    if safety_veto:
        return ComposedOODDecision(False, "SAFETY_VETO", r, widened, tau, llr)
    if not in_tube:
        return ComposedOODDecision(False, "OFF_MANIFOLD_RESIDUAL", r, widened, tau, llr)
    if not (llr >= thr):
        return ComposedOODDecision(False, "SPRT_ABSTAIN", r, widened, tau, llr)
    return ComposedOODDecision(True, "ADMIT", r, widened, tau, llr)


# ============================================================================
# 3. Anytime-Valid Silent-Drift Monitor & Le Cam/Pinsker Floor (`V5-M18` + `V5-M39`)
# ============================================================================


def le_cam_bernoulli_drift_window_floor(eps: float, alpha: float = 0.05, beta: float = 0.10) -> int:
    """Exact `V5-M39` Mathlib-proved Pinsker drift window lower bound `ceil(3*(1-a-b)^2 / (4*eps^2))`."""
    e = require_finite_float(eps, "eps")
    a = require_finite_float(alpha, "alpha")
    b = require_finite_float(beta, "beta")
    _require(0.0 < e <= 0.25 and 0.0 < a < 1.0 and 0.0 < b < 1.0 and a + b < 1.0, "invalid Le Cam parameters")
    ef = Fraction(str(e))
    af = Fraction(str(a))
    bf = Fraction(str(b))
    num = Fraction(3) * ((Fraction(1) - af - bf) ** 2)
    den = Fraction(4) * ef * ef
    q = num / den
    return int((q.numerator + q.denominator - 1) // q.denominator)


class OnsetMixtureDriftMonitor:
    """True anytime-valid onset-mixture supermartingale drift monitor (`V5-M18`).

    Maintains a proper fixed onset prior `pi_1 = 3/4`, `pi_s = (1/4) / (s * (s - 1))` (`s >= 2`,
    `sum_{s >= 1} pi_s = 1`) split into active betting capital `A_t` and dormant capital `D_t`:
      - `A_t = (A_{t-1} + pi_t) * (1 + bet * X_t)`, `D_t = D_{t-1} - pi_t`, `W_t = A_t + D_t`.
    Under any fair null (`E[X_t | F_{t-1}] <= 0`), `E[W_t | F_{t-1}] <= W_{t-1}` (`W_0 = 1`, `W_t >= 0`),
    satisfying Ville's anytime-valid inequality `P(exists t: W_t >= 1/alpha) <= alpha`, while
    eliminating IEEE-754 underflow traps on arbitrarily late-onset silent drift (`W06-A39-F04`).
    """

    def __init__(self, *, alpha: float = 0.05, bet_fraction: float = 0.25) -> None:
        a = require_finite_float(alpha, "alpha")
        bet = require_finite_float(bet_fraction, "bet_fraction")
        _require(0.0 < a < 1.0 and 0.0 < bet < 1.0, "invalid alpha or bet_fraction")
        self._alpha_d = Decimal.from_float(a)
        self._bet_d = Decimal.from_float(bet)
        self._threshold = 1.0 / a
        self._bet = bet
        self._active_d = Decimal(0)
        self._dormant_d = Decimal(1)
        self._wealth_d = Decimal(1)
        self._wealth = 1.0
        self._steps = 0
        self._alarmed = False

    @property
    def wealth(self) -> float:
        return self._wealth

    @property
    def alarmed(self) -> bool:
        return self._alarmed

    def update(self, signed_obs: int) -> bool:
        """Feed one bounded signed observation in `{-1, +1}`; returns True iff directed-lower e-process >= 1/alpha."""
        obs = require_strict_int(signed_obs, "signed_obs")
        _require(obs in (-1, 1), "signed_obs must be -1 or +1")
        self._steps += 1
        t = self._steps
        # Directed downward Decimal arithmetic guarantees conservative supermartingale lower bound W_lb <= W_exact
        # and exact `W_lb * alpha >= 1` crossing without reciprocal rounding (`B03-21`).
        with localcontext() as ctx:
            ctx.prec = 40
            if t == 1:
                pi_dn = Decimal("0.75")
                pi_up = Decimal("0.75")
            else:
                denom_d = Decimal(t * (t - 1))
                ctx.rounding = ROUND_FLOOR
                pi_dn = Decimal("0.25") / denom_d
                ctx.rounding = ROUND_CEILING
                pi_up = Decimal("0.25") / denom_d
            ctx.rounding = ROUND_FLOOR
            if pi_dn > self._dormant_d:
                pi_dn = self._dormant_d
            if pi_up > self._dormant_d:
                pi_up = self._dormant_d
            self._dormant_d = max(Decimal(0), self._dormant_d - pi_up)
            mult_d = Decimal(1) + self._bet_d if obs == 1 else (Decimal(1) - self._bet_d)
            self._active_d = (self._active_d + pi_dn) * mult_d
            self._wealth_d = self._active_d + self._dormant_d
            prod_lb = self._wealth_d * self._alpha_d
            if prod_lb >= Decimal(1):
                self._alarmed = True
        w_f = float(self._wealth_d)
        if math.isfinite(w_f) and Decimal.from_float(w_f) > self._wealth_d:
            w_f = math.nextafter(w_f, -math.inf)
        self._wealth = max(0.0, w_f)
        return self._alarmed


__all__ = [
    "BitemporalFactRecord",
    "ReadPin",
    "BitemporalSupersessionStore",
    "MonotonicPublicationFence",
    "OrthonormalParaphraseQuotientRouter",
    "ComposedOODDecision",
    "calibrate_conformal_threshold",
    "evaluate_composed_ood_gate",
    "le_cam_bernoulli_drift_window_floor",
    "OnsetMixtureDriftMonitor",
]
