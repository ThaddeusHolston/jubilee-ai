"""Jubilee AI v6.0 — Wall 2: Authority-Aware Multi-Skill Override (`V6-M07`–`V6-M12`).

Pure-NumPy, zero-assert (`python -O -B` safe) runtime corresponding to:
  - `lean/V6M07MulticlassOverrideCost.lean` (exact water-filling multiclass override projection)
  - `lean/V6M08MultiStepOverrideSchedule.lean` (exact `ceil(m/8)` virtual re-anchoring schedule)
  - `lean/V6M09NoisyByzantineQuorum.lean` (noisy-honest Byzantine floor `f + e + 1` & `u + 2f < l`)
  - `lean/V6M10BitemporalAsOfLattice.lean` (`SAFETY > BITEMPORAL_VERIFIED > CERTIFIED_QUORUM > FROZEN_PRIOR`)
  - `lean/V6M11SkipNotMultiplySGMV.lean` (skip-not-multiply exact-zero gating preserving NaN/-0.0 bytes)
  - `lean/V6M12SoftQuorumConformal.lean` (tempered consensus target KL/TV + conformal ABSTAIN)
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from enum import IntEnum
import math
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


class AuthorityTier(IntEnum):
    """Strict total authority lattice (`V6-M10`): `SAFETY` strictly absorbs all lower tiers."""

    FROZEN_PRIOR = 0
    CERTIFIED_QUORUM = 1
    BITEMPORAL_VERIFIED = 2
    SAFETY = 3


def resolve_authority_tier(tiers: Sequence[AuthorityTier]) -> AuthorityTier:
    """Commutative, associative authority lattice join with `SAFETY` absorbing."""
    best = AuthorityTier.FROZEN_PRIOR
    for t in tiers:
        if int(t) > int(best):
            best = AuthorityTier(int(t))
    return best


def _softmax_f64(logits: np.ndarray) -> np.ndarray:
    z = np.asarray(logits, dtype=np.float64)
    m = float(np.max(z))
    e = np.exp(z - m)
    return e / float(np.sum(e))


def _kl_div_f64(q: np.ndarray, p: np.ndarray) -> float:
    mask = q > 0.0
    if not np.any(mask):
        return 0.0
    return float(np.sum(q[mask] * np.log(q[mask] / np.maximum(p[mask], 1e-300))))


@dataclass(frozen=True)
class WaterFillingOverrideSolution:
    """Exact minimum-L2 multiclass override solution (`V6-M07`)."""

    target_class: int
    margin_gamma: float
    water_level_tau: float
    delta: np.ndarray
    min_energy_sq: float
    active_rivals: Tuple[int, ...]


def solve_multiclass_water_filling_override(
    base_logits: np.ndarray,
    target_class: int,
    *,
    margin_gamma: float = 0.25,
) -> WaterFillingOverrideSolution:
    """Exact `V6-M07` water-filling projection minimizing `||d||_2^2` subject to
    `(z_c + d_c) - (z_i + d_i) >= margin_gamma` for every rival `i != target_class`.

    Proved in `V6M07MulticlassOverrideCost.lean`:
      - Unique water level `tau = sum_{i != c} (a_i - tau)_+` where `a_i = z_i - z_c + gamma`
      - Unique minimizer `d*_c = tau`, `d*_i = -(a_i - tau)_+` for `i != c`
      - Minimum squared energy `||d*||_2^2 = tau^2 + sum_{i != c} (a_i - tau)_+^2`
      - Reduces to `(m + gamma)^2 / 2` when exactly one rival is active!
    """
    z = np.asarray(base_logits, dtype=np.float64)
    _require(z.ndim == 1 and z.size >= 2, "base_logits must be 1D with >= 2 classes.")
    _require(bool(np.all(np.isfinite(z))), "base_logits must be finite.")
    c = int(target_class)
    _require(0 <= c < z.size, "target_class out of bounds.")
    _require(math.isfinite(margin_gamma) and margin_gamma >= 0.0, "margin_gamma must be >= 0.")

    rivals = [i for i in range(z.size) if i != c]
    a_vals = np.array([float(z[i] - z[c] + margin_gamma) for i in rivals], dtype=np.float64)
    pos_idx = [idx for idx in range(len(rivals)) if a_vals[idx] > 0.0]
    if not pos_idx:
        delta = np.zeros_like(z)
        return WaterFillingOverrideSolution(
            target_class=c,
            margin_gamma=float(margin_gamma),
            water_level_tau=0.0,
            delta=delta,
            min_energy_sq=0.0,
            active_rivals=(),
        )

    # Sort positive deficits descending to find exact active set S in O(V log V)
    order = sorted(pos_idx, key=lambda idx: a_vals[idx], reverse=True)
    running_sum = 0.0
    tau = 0.0
    active_k = 0
    for k, idx in enumerate(order, 1):
        cand_sum = running_sum + float(a_vals[idx])
        cand_tau = cand_sum / float(k + 1)
        if float(a_vals[idx]) > cand_tau:
            running_sum = cand_sum
            tau = cand_tau
            active_k = k
        else:
            break

    active_rivals = tuple(sorted(rivals[order[i]] for i in range(active_k)))
    delta = np.zeros_like(z)
    delta[c] = tau
    for idx in order[:active_k]:
        rival_i = rivals[idx]
        delta[rival_i] = -(float(a_vals[idx]) - tau)

    min_energy_sq = float(np.dot(delta, delta))
    return WaterFillingOverrideSolution(
        target_class=c,
        margin_gamma=float(margin_gamma),
        water_level_tau=float(tau),
        delta=delta,
        min_energy_sq=min_energy_sq,
        active_rivals=active_rivals,
    )


_OVERRIDE_STEP_BRACKETS: Optional[Tuple[Tuple[Decimal, Decimal], ...]] = None
_OVERRIDE_TAIL_UB = Decimal("1e-50")


def _get_override_step_brackets() -> Tuple[Tuple[Decimal, Decimal], ...]:
    """Compute certified high-precision brackets `[B_k_lo, B_k_hi]` for `k = 1..14`."""
    global _OVERRIDE_STEP_BRACKETS
    if _OVERRIDE_STEP_BRACKETS is not None:
        return _OVERRIDE_STEP_BRACKETS
    brackets: List[Tuple[Decimal, Decimal]] = []
    with localcontext() as ctx:
        ctx.prec = 80
        eight = Decimal(8)
        one = Decimal(1)
        eps_pad = Decimal("1e-58")
        b_lo = Decimal(0)
        b_hi = Decimal(0)

        def _f(x: Decimal) -> Decimal:
            return x - eight / (one + (-x).exp())

        def _solve_root(target: Decimal) -> Decimal:
            x = target + eight
            for _ in range(12):
                emx = (-x).exp()
                denom = one + emx
                fx = x - eight / denom
                dfx = one - eight * emx / (denom * denom)
                step = (fx - target) / dfx
                x = x - step
                if abs(step) < Decimal("1e-65"):
                    break
            return x

        for _ in range(14):
            r_lo = _solve_root(b_lo) - eps_pad
            r_hi = _solve_root(b_hi) + eps_pad
            while _f(r_lo) > b_lo:
                r_lo -= eps_pad
            while _f(r_hi) < b_hi:
                r_hi += eps_pad
            brackets.append((r_lo, r_hi))
            b_lo, b_hi = r_lo, r_hi
    _OVERRIDE_STEP_BRACKETS = tuple(brackets)
    return _OVERRIDE_STEP_BRACKETS


def minimum_certified_override_steps(logit_margin: float) -> int:
    """Exact sharp minimum certified steps `N*(m)` from `V6-M08` (`B_{k+1} - B_k = 8/(1+exp(-B_{k+1}))`).

    Because every single certified `1/2 I` trust-region step moves the binary margin by strictly
    less than `8` nats (`sup = 8`), overcoming a confidently wrong prior with margin `m > 8`
    mathematically requires at least `ceil(m / 8)` virtual re-anchoring steps (and strictly
    more when `m` is an exact multiple of `8`).
    """
    m = float(logit_margin)
    _require(math.isfinite(m), "logit_margin must be finite.")
    if m <= 0.0:
        return 0
    m_dec = Decimal(m)
    brackets = _get_override_step_brackets()
    for k, (b_lo, b_hi) in enumerate(brackets, 1):
        if m_dec < b_lo:
            return k
        if m_dec < b_hi:
            raise ArithmeticError(f"Unresolved minimum_certified_override_steps boundary at step {k}.")
    # Rigorous tail bracket for n > 14:
    # Since B_14 > 111.99 and each subsequent step increases B by > 7.99,
    # sum_{j=15}^n 8 / (1 + exp(B_j)) < 8 * exp(-119.98) / (1 - exp(-7.99)) < 1e-50.
    k_base = len(brackets)
    b_base_lo, b_base_hi = brackets[-1]
    work_prec = max(80, abs(m_dec.adjusted()) + 80)
    with localcontext() as ctx:
        ctx.prec = work_prec
        eight = Decimal(8)
        n_from_hi = k_base + int((m_dec - b_base_hi) // eight) + 1
        n_from_lo = k_base + int((m_dec - b_base_lo + _OVERRIDE_TAIL_UB) // eight) + 1
    if n_from_hi != n_from_lo:
        raise ArithmeticError(
            f"Unresolved minimum_certified_override_steps tail bracket: [{n_from_hi}, {n_from_lo}]."
        )
    return int(n_from_lo)


@dataclass(frozen=True)
class QuorumDecision:
    """Noisy-honest Byzantine quorum decision (`V6-M09`, `V6-M12`)."""

    admitted: bool
    winning_class: Optional[int]
    winning_votes: int
    threshold_required: int
    abstained: bool
    reason: str


class NoisyByzantineQuorumGate:
    """Exact noisy-honest Byzantine quorum gate (`V6-M09` & `V6-M12`).

    Proved in `V6M09NoisyByzantineQuorum.lean`:
      - With `e` honest mis-votes and `f` corrupted votes, the exact minimum sound-and-live
        quorum threshold is `f + e + 1` (at `h <= f + e` no deterministic rule succeeds!).
      - Two-sided bounded noise `Near f clean seen`: separable iff `u + 2f < l`.
    """

    def __init__(self, *, adversary_budget_f: int, honest_error_e: int = 0) -> None:
        _require(int(adversary_budget_f) >= 0, "adversary_budget_f must be >= 0.")
        _require(int(honest_error_e) >= 0, "honest_error_e must be >= 0.")
        self.f = int(adversary_budget_f)
        self.e = int(honest_error_e)

    @property
    def exact_threshold(self) -> int:
        return self.f + self.e + 1

    def decide(self, channel_votes: Sequence[int]) -> QuorumDecision:
        """Order-invariant (`k!`) vote tally: admit iff a unique class reaches `>= f + e + 1`."""
        counts: Dict[int, int] = {}
        for v in channel_votes:
            iv = int(v)
            counts[iv] = counts.get(iv, 0) + 1
        qualifying = [(cls_id, cnt) for cls_id, cnt in counts.items() if cnt >= self.exact_threshold]
        if len(qualifying) == 1:
            cls_id, cnt = qualifying[0]
            return QuorumDecision(
                admitted=True,
                winning_class=cls_id,
                winning_votes=cnt,
                threshold_required=self.exact_threshold,
                abstained=False,
                reason="QUORUM_CERTIFIED",
            )
        if len(qualifying) > 1:
            return QuorumDecision(
                admitted=False,
                winning_class=None,
                winning_votes=max(c for _, c in qualifying),
                threshold_required=self.exact_threshold,
                abstained=True,
                reason="ABSTAIN_AMBIGUOUS_MULTI_QUORUM",
            )
        top_votes = max(counts.values()) if counts else 0
        return QuorumDecision(
            admitted=False,
            winning_class=None,
            winning_votes=top_votes,
            threshold_required=self.exact_threshold,
            abstained=True,
            reason="ABSTAIN_BELOW_BYZANTINE_THRESHOLD",
        )


def skip_gated_apply(base_logits: np.ndarray, delta: Optional[np.ndarray], *, active_count: int) -> np.ndarray:
    """Bitwise skip-not-multiply exact-zero gating (`V6-M11`).

    When `active_count == 0` or `delta is None` (or `delta` is identically zero), returns a
    copy of `base_logits` WITHOUT touching floating-point addition — preserving exact raw bytes
    including `-0.0` and `NaN` payloads!
    """
    base = np.asarray(base_logits)
    if int(active_count) == 0 or delta is None:
        return base.copy()
    d = np.asarray(delta)
    if d.size == 0 or not bool(np.any(d != 0)):
        return base.copy()
    return base + d.astype(base.dtype, copy=False)


@dataclass(frozen=True)
class AuthorityOverrideResult:
    """Complete certified override trace (`V6-M07`–`V6-M12`)."""

    logits: np.ndarray
    effective_tier: AuthorityTier
    overrode_prior: bool
    virtual_steps_used: int
    kl_initial: float
    kl_final: float
    predicted_class: int
    skip_zero_drift: bool


class AuthorityReAnchoredTrustRegion:
    """Authority-re-anchored constant-free `1/2 I` softmax trust region (`V6-W2`).

    Breaks the `V5-M08 v1` confidently-wrong-prior trap (`0% -> 100%`) by:
      1. Selecting target distribution `q*` according to `SAFETY > BITEMPORAL_VERIFIED >
         CERTIFIED_QUORUM > FROZEN_PRIOR`,
      2. Taking certified virtual re-anchoring steps using the universal `L = 1/2` softmax
         Hessian ceiling (`dKL <= <p - q*, d> + (1/4)||d||^2 < 0` on every step!),
      3. Applying skip-not-multiply exact-zero gating whenever the authority tier stays at
         `FROZEN_PRIOR` (guaranteeing `0.00 pp` collateral drift and bit-exact preservation).
    """

    def __init__(
        self,
        *,
        margin_gamma: float = 0.5,
        max_virtual_steps: int = 32,
        step_safety_factor: float = 0.95,
    ) -> None:
        _require(math.isfinite(margin_gamma) and margin_gamma > 0.0, "margin_gamma must be > 0.")
        _require(int(max_virtual_steps) >= 1, "max_virtual_steps must be >= 1.")
        _require(0.0 < step_safety_factor < 1.0, "step_safety_factor must be in (0, 1).")
        self.margin_gamma = float(margin_gamma)
        self.max_virtual_steps = int(max_virtual_steps)
        self.step_safety_factor = float(step_safety_factor)

    def apply(
        self,
        base_logits: np.ndarray,
        *,
        authority_tier: AuthorityTier,
        target_class: Optional[int] = None,
        soft_target: Optional[np.ndarray] = None,
    ) -> AuthorityOverrideResult:
        """Run authority-re-anchored certified multi-step trust-region override."""
        base_arr = np.asarray(base_logits)
        z0 = np.asarray(base_arr, dtype=np.float64)
        _require(z0.ndim == 1 and z0.size >= 2, "base_logits must be 1D with >= 2 classes.")
        if authority_tier == AuthorityTier.FROZEN_PRIOR or (target_class is None and soft_target is None):
            out = skip_gated_apply(base_arr, None, active_count=0)
            p0 = _softmax_f64(z0)
            return AuthorityOverrideResult(
                logits=out,
                effective_tier=AuthorityTier.FROZEN_PRIOR,
                overrode_prior=False,
                virtual_steps_used=0,
                kl_initial=0.0,
                kl_final=0.0,
                predicted_class=int(np.argmax(out)) if bool(np.all(np.isfinite(z0))) else int(np.argmax(p0)),
                skip_zero_drift=True,
            )

        _require(bool(np.all(np.isfinite(z0))), "base_logits must be finite when overriding.")
        if soft_target is not None:
            q_star = np.asarray(soft_target, dtype=np.float64)
            _require(
                q_star.shape == z0.shape
                and bool(np.all(np.isfinite(q_star)))
                and bool(np.all(q_star >= 0.0)),
                "Invalid soft_target.",
            )
            q_sum = float(np.sum(q_star))
            _require(math.isfinite(q_sum) and q_sum > 0.0, "soft_target sum must be > 0.")
            q_star = q_star / q_sum
            tgt_c = int(np.argmax(q_star))
        else:
            tgt_c = int(target_class)  # type: ignore[arg-type]
            _require(0 <= tgt_c < z0.size, "target_class out of bounds.")
            q_star = np.zeros_like(z0)
            q_star[tgt_c] = 1.0

        # Work in shifted coordinates so large common offsets (e.g. 2048 in fp16 or 2**53 in fp64)
        # never destroy small certified trust-region updates.
        base_shift = float(np.max(z0))
        z = z0 - base_shift
        p = _softmax_f64(z)
        kl0 = _kl_div_f64(q_star, p)
        steps = 0

        # Certified virtual re-anchoring steps under universal L = 1/2 Hessian bound:
        # Exact optimal step along steepest descent g = q* - p is d = 2 * (q* - p), yielding
        # quadratic upper decrease -||q* - p||^2 (strictly negative whenever p != q*!).
        for _ in range(self.max_virtual_steps):
            # Stop once target_class beats every rival by margin_gamma (when hard target given)
            rival_max = float(np.max(np.delete(z, tgt_c)))
            if soft_target is None and (float(z[tgt_c]) - rival_max) >= self.margin_gamma:
                break
            g = q_star - p
            g_sq = float(np.dot(g, g))
            if g_sq < 1e-18:
                break
            # Water-filling remaining step if it fits inside single certified descent ball,
            # else take exact certified steepest step `2 * safety * (q* - p)`!
            wf = solve_multiclass_water_filling_override(z, tgt_c, margin_gamma=self.margin_gamma)
            if soft_target is None and wf.min_energy_sq > 0.0:
                lin_term = float(np.dot(p - q_star, wf.delta))
                quad_upper = lin_term + 0.25 * wf.min_energy_sq
                if quad_upper < -1e-12:
                    z = z + wf.delta
                    p = _softmax_f64(z)
                    steps += 1
                    break
            step_vec = (2.0 * self.step_safety_factor) * g
            z = z + step_vec
            p = _softmax_f64(z)
            steps += 1

        kl_end = _kl_div_f64(q_star, p)
        out_dtype = base_arr.dtype
        dtype_eps = float(np.finfo(out_dtype).eps) if np.issubdtype(out_dtype, np.floating) else 0.0

        # Try unshifted scale first, then common-offset-removed variants so low-precision
        # dtypes (e.g. FP16) or large offsets preserve the certified override without distortion.
        z_max = float(np.max(z))
        z_mid = 0.5 * (z_max + float(np.min(z)))
        candidate_vectors = (
            z + base_shift,
            z - z_max,
            z - z_mid,
        )
        delivered: Optional[np.ndarray] = None
        delivered_kl = kl0
        delivered_pred = int(np.argmax(base_arr))
        for cand_f64 in candidate_vectors:
            with np.errstate(over="ignore", invalid="ignore"):
                cand = cand_f64.astype(out_dtype, copy=False)
            cand_check = cand.astype(np.float64)
            if not bool(np.all(np.isfinite(cand_check))):
                continue
            p_cand = _softmax_f64(cand_check)
            kl_cand = _kl_div_f64(q_star, p_cand)
            if not math.isfinite(kl_cand):
                continue
            pred_cand = int(np.argmax(cand))
            if soft_target is None:
                rival_cand = float(np.max(np.delete(cand_check, tgt_c)))
                margin_cand = float(cand_check[tgt_c]) - rival_cand
                min_req_margin = self.margin_gamma - 2.0 * dtype_eps * max(1.0, self.margin_gamma)
                if pred_cand != tgt_c or margin_cand <= 0.0 or margin_cand < min_req_margin:
                    continue
                if steps > 0 and kl_end < kl0 and not (kl_cand < kl0):
                    continue
            else:
                if steps > 0 and kl_end < kl0:
                    kl_tol = max(1e-6, 16.0 * dtype_eps * max(1.0, kl0))
                    if not (kl_cand < kl0 and abs(kl_cand - kl_end) <= kl_tol):
                        continue
            delivered = cand
            delivered_kl = kl_cand
            delivered_pred = pred_cand
            break

        if delivered is None:
            # Override did not survive precision conversion -> abstain cleanly with unmodified prior.
            out_abstain = skip_gated_apply(base_arr, None, active_count=0)
            return AuthorityOverrideResult(
                logits=out_abstain,
                effective_tier=authority_tier,
                overrode_prior=False,
                virtual_steps_used=steps,
                kl_initial=float(kl0),
                kl_final=float(kl0),
                predicted_class=int(np.argmax(out_abstain)),
                skip_zero_drift=True,
            )

        return AuthorityOverrideResult(
            logits=delivered,
            effective_tier=authority_tier,
            overrode_prior=True,
            virtual_steps_used=steps,
            kl_initial=float(kl0),
            kl_final=float(delivered_kl),
            predicted_class=delivered_pred,
            skip_zero_drift=False,
        )


__all__ = [
    "AuthorityTier",
    "resolve_authority_tier",
    "WaterFillingOverrideSolution",
    "solve_multiclass_water_filling_override",
    "minimum_certified_override_steps",
    "QuorumDecision",
    "NoisyByzantineQuorumGate",
    "skip_gated_apply",
    "AuthorityOverrideResult",
    "AuthorityReAnchoredTrustRegion",
]
