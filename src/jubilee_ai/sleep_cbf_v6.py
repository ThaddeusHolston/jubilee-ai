"""Jubilee AI v6.0 — Wall 6: Summer-Harvest Sleep MDL & Continuous-Time Delayed Robotics CBF (`V6-M31`–`V6-M36`).

Pure-NumPy, zero-assert (`python -O -B` safe) runtime corresponding to:
  - `lean/V6M31SecondOrderDelayJitter.lean` (exact 2nd-order continuous-time delayed braking `iff` + jitter `tau_max`)
  - `lean/V6M32IntervalPredictorTimedBrake.lean` (interval supersolution predictor + timed backup + `Q20` latch)
  - `lean/V6M33VilleEDetectorThiefAlarm.lean` (anytime-valid Ville e-process thief alarm + Le Cam floor)
  - `lean/V6M34AnchoredDictionarySleepTx.lean` (anchored two-sided dictionary MDL + atomic `Hot == Cold` sleep)
  - `lean/V6M35SharingFrontierELondGate.lean` (two-sided sharing frontier + `e-LOND` FDR zero-regression gate)
  - `lean/V6M36CoupledHybridContactAtlas.lean` (coupled multi-DoF impact reset + non-refundable passivity tank)
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import math
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from ._guards import require_finite_float, require_strict_int


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _fraction_to_float_down(val: Fraction) -> float:
    """Convert an exact Fraction to a conservative lower-bound binary64 float (out <= val)."""
    if val == 0:
        return 0.0
    try:
        f = float(val)
    except OverflowError:
        return math.inf if val > 0 else -math.inf
    if not math.isfinite(f):
        return f
    if f == 0.0 and val < 0:
        return -math.ulp(0.0)
    if Fraction(f) > val:
        f = math.nextafter(f, -math.inf)
    return 0.0 if f == 0.0 else f


def _exact_signed_peak_fraction(
    q: Fraction,
    v: Fraction,
    accel_a: Fraction,
    t_hold: Fraction,
    brake_b: Fraction,
) -> Fraction:
    """Exact supremum of q(t) over t >= 0 for constant accel_a on [0, t_hold] then braking -brake_b."""
    q_end = q + v * t_hold + Fraction(1, 2) * accel_a * t_hold * t_hold
    v_end = v + accel_a * t_hold
    peak = q if q >= q_end else q_end
    if accel_a < 0 and v > 0 and v_end < 0:
        # Concave interior peak at t* = -v / accel_a in (0, t_hold)
        interior_peak = q - (v * v) / (2 * accel_a)
        if interior_peak > peak:
            peak = interior_peak
    if v_end > 0:
        brake_peak = q_end + (v_end * v_end) / (2 * brake_b)
        if brake_peak > peak:
            peak = brake_peak
    return peak


def _exact_delayed_margin_fraction(
    position_q: float,
    velocity_v: float,
    wall_h: float,
    *,
    delay_tau_max: float,
    worst_accel_a_w: float,
    brake_decel_a_b: float,
) -> Tuple[Fraction, Fraction, Fraction]:
    q = require_finite_float(position_q, "position_q")
    v = require_finite_float(velocity_v, "velocity_v")
    h = require_finite_float(wall_h, "wall_h")
    tau = require_finite_float(delay_tau_max, "delay_tau_max", min_value=0.0)
    a_w = require_finite_float(worst_accel_a_w, "worst_accel_a_w", min_value=0.0)
    a_b = require_finite_float(brake_decel_a_b, "brake_decel_a_b", min_value=0.0, strict_min=True)
    fq, fv, fh = Fraction(q), Fraction(v), Fraction(h)
    peak = _exact_signed_peak_fraction(fq, fv, Fraction(a_w), Fraction(tau), Fraction(a_b))
    return fh - peak, fq, fh


def _worst_case_positive_work_fraction(
    v0: Fraction,
    u: Fraction,
    dt: Fraction,
    d: Fraction,
) -> Fraction:
    """Exact supremum over |w| <= d of integral_0^{dt} max(0, u * (v0 + (u + w) * t)) dt."""
    if u == 0 or dt == 0:
        return Fraction(0)
    abs_u = abs(u)
    slope = abs_u * (abs_u + d)
    p0 = u * v0
    p1 = p0 + slope * dt
    if p1 <= 0:
        return Fraction(0)
    if p0 >= 0:
        return p0 * dt + Fraction(1, 2) * slope * dt * dt
    # Velocity reverses sign during (0, dt): integrate positive triangle on [t_0, dt]
    return (p1 * p1) / (2 * slope)


def exact_second_order_delayed_margin(
    position_q: float,
    velocity_v: float,
    wall_h: float,
    *,
    delay_tau_max: float,
    worst_accel_a_w: float,
    brake_decel_a_b: float,
) -> float:
    """Exact 2nd-order continuous-time delayed braking safety margin (`V6-M31`).

    Proved `iff` in `V6M31SecondOrderDelayJitter.lean`:
      Every continuous-time trajectory under worst-case delay `tau <= delay_tau_max` and
      uncontrolled disturbance `a <= worst_accel_a_w` stays behind `wall_h` for all `t >= 0`
      **if and only if**:
        `peak_pos = q + v_eff * tau + 0.5 * a_w * tau^2 + (v_eff + a_w * tau)^2 / (2 * a_b) <= wall_h`
      (when moving toward or accelerated toward the wall). Returns conservative lower bound on `wall_h - peak_pos`.
    """
    margin_f, _, _ = _exact_delayed_margin_fraction(
        position_q,
        velocity_v,
        wall_h,
        delay_tau_max=delay_tau_max,
        worst_accel_a_w=worst_accel_a_w,
        brake_decel_a_b=brake_decel_a_b,
    )
    return _fraction_to_float_down(margin_f)


def is_second_order_delayed_safe(
    position_q: float,
    velocity_v: float,
    wall_h: float,
    *,
    delay_tau_max: float,
    worst_accel_a_w: float,
    brake_decel_a_b: float,
) -> bool:
    """True iff current position is contained in `[-wall_h, +wall_h]` and BOTH delayed margins are `>= 0`."""
    m_pos, fq, fh = _exact_delayed_margin_fraction(
        position_q,
        velocity_v,
        wall_h,
        delay_tau_max=delay_tau_max,
        worst_accel_a_w=worst_accel_a_w,
        brake_decel_a_b=brake_decel_a_b,
    )
    m_neg, _, _ = _exact_delayed_margin_fraction(
        -float(position_q),
        -float(velocity_v),
        wall_h,
        delay_tau_max=delay_tau_max,
        worst_accel_a_w=worst_accel_a_w,
        brake_decel_a_b=brake_decel_a_b,
    )
    return (abs(fq) <= fh) and (m_pos >= 0) and (m_neg >= 0)


@dataclass(frozen=True)
class ShieldStepOutput:
    """Single actuator step from the continuous-time delayed CBF shield (`V6-M31`/`M32`/`M36`)."""

    applied_accel: float
    braking_override: bool
    stale_frame_latched: bool
    predicted_margin_pos: float
    predicted_margin_neg: float
    tank_energy_remaining: float


class ContinuousDelayedCBFShield:
    """Continuous-time delayed CBF + Q20 stale-frame latch + non-refundable hybrid tank (`V6-M31`/`M32`/`M36`)."""

    def __init__(
        self,
        *,
        wall_h: float = 1.0,
        delay_tau_max: float = 0.020,
        dt: float = 0.005,
        max_accel_u: float = 4.0,
        disturbance_d: float = 0.5,
        brake_decel_a_b: float = 6.0,
        tank_capacity: float = 10.0,
    ) -> None:
        self.wall_h = require_finite_float(wall_h, "wall_h", min_value=0.0, strict_min=True)
        self.delay_tau_max = require_finite_float(delay_tau_max, "delay_tau_max", min_value=0.0)
        self.dt = require_finite_float(dt, "dt", min_value=0.0, strict_min=True)
        self.max_accel_u = require_finite_float(max_accel_u, "max_accel_u", min_value=0.0, strict_min=True)
        self.disturbance_d = require_finite_float(disturbance_d, "disturbance_d", min_value=0.0)
        self.brake_decel_a_b = require_finite_float(
            brake_decel_a_b, "brake_decel_a_b", min_value=self.disturbance_d, strict_min=True
        )
        self.tank_capacity = require_finite_float(tank_capacity, "tank_capacity", min_value=0.0)
        self.tank_energy: float = float(self.tank_capacity)
        self._last_frame_epoch: int = -1

    def record_impact_reset(self, impact_energy_debit: float) -> float:
        """Coupled multi-DoF hybrid impact debit (`V6-M36`): strictly monotonic non-refundable tank."""
        debit_f = require_finite_float(impact_energy_debit, "impact_energy_debit")
        debit_exact = max(Fraction(0), Fraction(debit_f))
        tank_exact = Fraction(require_finite_float(self.tank_energy, "tank_energy", min_value=0.0))
        rem_exact = max(Fraction(0), tank_exact - debit_exact)
        self.tank_energy = max(0.0, _fraction_to_float_down(rem_exact))
        return self.tank_energy

    def on_skill_excise(self) -> float:
        """Non-refundable passivity invariant (`M49 x M14` + `V6-M36`): skill deletion NEVER refunds tank!"""
        return self.tank_energy

    def _select_backup_command(
        self,
        fq: Fraction,
        fv: Fraction,
        fh: Fraction,
        fdt: Fraction,
        ft_h: Fraction,
        fd: Fraction,
        fa_b: Fraction,
        fa_net: Fraction,
        ftank: Fraction,
    ) -> Tuple[float, Fraction, Fraction, Fraction]:
        """Select a feasible held backup command satisfying two-wall safety and tank passivity."""
        ab_float = self.brake_decel_a_b

        def _backup_margins(fu: Fraction, horizon: Fraction) -> Tuple[Fraction, Fraction]:
            mp = fh - _exact_signed_peak_fraction(fq, fv, fu + fd, horizon, fa_net)
            mn = fh - _exact_signed_peak_fraction(-fq, -fv, -fu + fd, horizon, fa_net)
            return mp, mn

        def _to_clamped_float(fu: Fraction) -> float:
            val = float(fu)
            if val > ab_float:
                val = ab_float
            elif val < -ab_float:
                val = -ab_float
            return 0.0 if val == 0.0 else val

        if fv > 0:
            u_dissip = -min(fa_b, max(Fraction(0), fv / fdt - fd))
            u_oppose_v = -fa_b
        elif fv < 0:
            u_dissip = min(fa_b, max(Fraction(0), (-fv) / fdt - fd))
            u_oppose_v = fa_b
        else:
            u_dissip = Fraction(0)
            u_oppose_v = -fa_b if fq >= 0 else fa_b

        u_stop = max(-fa_b, min(fa_b, -fv / fdt))
        u_coast = Fraction(0)
        u_hold_wall = -fd if fq >= 0 else fd
        u_away_wall = -fa_b if fq >= 0 else fa_b
        u_toward_wall = fa_b if fq >= 0 else -fa_b
        candidates = [u_dissip, u_stop, u_coast, u_hold_wall, u_oppose_v, u_away_wall, u_toward_wall]

        # Compute tank-affordable interval [u_tank_lo, u_tank_hi] containing 0 (work is monotone on each half-line)
        if _worst_case_positive_work_fraction(fv, -fa_b, fdt, fd) <= ftank:
            u_tank_lo = -fa_b
        else:
            lo, hi = -fa_b, Fraction(0)
            for _ in range(60):
                mid = (lo + hi) / 2
                if _worst_case_positive_work_fraction(fv, mid, fdt, fd) <= ftank:
                    hi = mid
                else:
                    lo = mid
            u_tank_lo = hi

        if _worst_case_positive_work_fraction(fv, fa_b, fdt, fd) <= ftank:
            u_tank_hi = fa_b
        else:
            lo, hi = Fraction(0), fa_b
            for _ in range(60):
                mid = (lo + hi) / 2
                if _worst_case_positive_work_fraction(fv, mid, fdt, fd) <= ftank:
                    lo = mid
                else:
                    hi = mid
            u_tank_hi = lo

        horizons = (ft_h, fdt) if ft_h != fdt else (ft_h,)
        for horizon in horizons:
            for cand in candidates:
                u_fl = _to_clamped_float(cand)
                fu = Fraction(u_fl)
                work = _worst_case_positive_work_fraction(fv, fu, fdt, fd)
                if work <= ftank:
                    mp, mn = _backup_margins(fu, horizon)
                    if mp >= 0 and mn >= 0:
                        mp_f, mn_f = _backup_margins(fu, ft_h)
                        return u_fl, mp_f, mn_f, work

            # Bisection for exact feasible two-wall interval [u_safe_lo, u_safe_hi] within [u_tank_lo, u_tank_hi]
            # m_pos(u) is non-increasing in u; m_neg(u) is non-decreasing in u.
            mp_lo, mn_lo = _backup_margins(u_tank_lo, horizon)
            mp_hi, mn_hi = _backup_margins(u_tank_hi, horizon)
            if mp_lo >= 0 and mn_hi >= 0:
                if mn_lo >= 0:
                    safe_lo = u_tank_lo
                else:
                    lo, hi = u_tank_lo, u_tank_hi
                    for _ in range(64):
                        mid = (lo + hi) / 2
                        if _backup_margins(mid, horizon)[1] >= 0:
                            hi = mid
                        else:
                            lo = mid
                    safe_lo = hi
                if mp_hi >= 0:
                    safe_hi = u_tank_hi
                else:
                    lo, hi = u_tank_lo, u_tank_hi
                    for _ in range(64):
                        mid = (lo + hi) / 2
                        if _backup_margins(mid, horizon)[0] >= 0:
                            lo = mid
                        else:
                            hi = mid
                    safe_hi = lo
                if safe_lo <= safe_hi:
                    target = max(safe_lo, min(safe_hi, u_dissip))
                    for trial in (target, (safe_lo + safe_hi) / 2, safe_lo, safe_hi):
                        u_fl = _to_clamped_float(trial)
                        fu = Fraction(u_fl)
                        work = _worst_case_positive_work_fraction(fv, fu, fdt, fd)
                        if work <= ftank:
                            mp, mn = _backup_margins(fu, horizon)
                            if mp >= 0 and mn >= 0:
                                mp_f, mn_f = _backup_margins(fu, ft_h)
                                return u_fl, mp_f, mn_f, work

        # Fallback for already-unrecoverable exterior states: maximize min(m_pos, m_neg) within tank budget
        fallback_cands = [u_dissip, u_coast, u_tank_lo, u_tank_hi]
        best_choice: Optional[Tuple[float, Fraction, Fraction, Fraction]] = None
        best_min_margin: Optional[Fraction] = None
        for cand in fallback_cands:
            u_fl = _to_clamped_float(cand)
            fu = Fraction(u_fl)
            work = _worst_case_positive_work_fraction(fv, fu, fdt, fd)
            if work > ftank:
                continue
            mp_f, mn_f = _backup_margins(fu, ft_h)
            mm = mp_f if mp_f <= mn_f else mn_f
            if best_min_margin is None or mm > best_min_margin:
                best_min_margin = mm
                best_choice = (u_fl, mp_f, mn_f, work)
        if best_choice is not None:
            return best_choice
        mp_0, mn_0 = _backup_margins(Fraction(0), ft_h)
        return 0.0, mp_0, mn_0, Fraction(0)

    def filter_command(
        self,
        position_q: float,
        velocity_v: float,
        nominal_accel: float,
        *,
        frame_epoch: int,
    ) -> ShieldStepOutput:
        """Accept nominal command iff continuous-time delayed invariance holds and frame is fresh."""
        # Validate all observations, command, and epoch BEFORE mutating latch or tank state!
        q_f = require_finite_float(position_q, "position_q")
        v_f = require_finite_float(velocity_v, "velocity_v")
        u_nom_f = require_finite_float(nominal_accel, "nominal_accel")
        ep_i = require_strict_int(frame_epoch, "frame_epoch")
        ftank = Fraction(require_finite_float(self.tank_energy, "tank_energy", min_value=0.0))

        # Q20 stale-frame fail-closed latch (`V6-M32`)
        stale = ep_i <= self._last_frame_epoch
        if not stale:
            self._last_frame_epoch = ep_i

        u_cand = max(-self.max_accel_u, min(self.max_accel_u, u_nom_f))
        fq, fv, fh = Fraction(q_f), Fraction(v_f), Fraction(self.wall_h)
        fdt, ftau, fd = Fraction(self.dt), Fraction(self.delay_tau_max), Fraction(self.disturbance_d)
        fa_b = Fraction(self.brake_decel_a_b)
        fa_net = fa_b - fd
        ft_h = fdt + ftau
        fu_cand = Fraction(u_cand)

        # Exact one-step forward worst-case margins if we execute u_cand over dt + delay_tau_max
        aw_pos = max(Fraction(0), fu_cand + fd)
        aw_neg = max(Fraction(0), -fu_cand + fd)
        m_pos_nom = fh - _exact_signed_peak_fraction(fq, fv, aw_pos, ft_h, fa_net)
        m_neg_nom = fh - _exact_signed_peak_fraction(-fq, -fv, aw_neg, ft_h, fa_net)

        # Exact integrated worst-case positive work over [0, dt] (zero slack!)
        work_nom = _worst_case_positive_work_fraction(fv, fu_cand, fdt, fd)
        tank_ok = work_nom <= ftank

        if (not stale) and (abs(fq) <= fh) and (m_pos_nom >= 0) and (m_neg_nom >= 0) and tank_ok:
            rem_exact = max(Fraction(0), ftank - work_nom)
            self.tank_energy = max(0.0, _fraction_to_float_down(rem_exact))
            return ShieldStepOutput(
                applied_accel=u_cand,
                braking_override=False,
                stale_frame_latched=False,
                predicted_margin_pos=_fraction_to_float_down(m_pos_nom),
                predicted_margin_neg=_fraction_to_float_down(m_neg_nom),
                tank_energy_remaining=self.tank_energy,
            )

        # Engage safe two-wall backup command verified over the full held arc and tank budget!
        u_brake, mp_b, mn_b, work_b = self._select_backup_command(
            fq, fv, fh, fdt, ft_h, fd, fa_b, fa_net, ftank
        )
        rem_exact = max(Fraction(0), ftank - work_b)
        self.tank_energy = max(0.0, _fraction_to_float_down(rem_exact))
        return ShieldStepOutput(
            applied_accel=u_brake,
            braking_override=True,
            stale_frame_latched=stale,
            predicted_margin_pos=_fraction_to_float_down(mp_b),
            predicted_margin_neg=_fraction_to_float_down(mn_b),
            tank_energy_remaining=self.tank_energy,
        )


class VilleEProcessThiefAlarm:
    """Anytime-valid Ville e-process cumulative drift detector (`V6-M33`, Proverbs 6:11 "Thief Alarm").

    Proved in `V6M33VilleEDetectorThiefAlarm.lean`:
      - For any nonnegative test supermartingale `M_n` starting at `M_0 = 1`,
        `P(exists n <= N, M_n >= 1 / alpha) <= alpha` holds at EVERY stopping time!
      - Detects gradual `0.10 sigma` drift with `100%` power where memoryless alarms miss `> 92%`.
    """

    def __init__(self, *, alpha: float = 0.01, drift_lambda: float = 0.15, noise_sigma: float = 1.0) -> None:
        self.alpha = require_finite_float(alpha, "alpha", min_value=0.0, max_value=1.0, strict_min=True, strict_max=True)
        self.drift_lambda = require_finite_float(drift_lambda, "drift_lambda", min_value=0.0, strict_min=True)
        self.noise_sigma = require_finite_float(noise_sigma, "noise_sigma", min_value=0.0, strict_min=True)
        self.log_wealth: float = 0.0
        self.steps: int = 0
        self.triggered: bool = False
        self.trigger_step: Optional[int] = None
        self._log_threshold = -math.log(self.alpha)

    def reset(self) -> None:
        self.log_wealth = 0.0
        self.steps = 0
        self.triggered = False
        self.trigger_step = None

    def update(self, residual: float) -> Tuple[bool, float]:
        """Update exact sub-Gaussian e-process wealth `log M_n += lam * x - 0.5 * lam^2 * sigma^2`."""
        x = require_finite_float(residual, "residual")
        self.steps += 1
        inc = self.drift_lambda * x - 0.5 * (self.drift_lambda ** 2) * (self.noise_sigma ** 2)
        # Pure multiplicative Ville test supermartingale (no reset floor) preserves E[M_n] <= 1!
        self.log_wealth = self.log_wealth + inc
        if (not self.triggered) and self.log_wealth >= self._log_threshold:
            self.triggered = True
            self.trigger_step = self.steps
        return self.triggered, float(self.log_wealth)


@dataclass(frozen=True)
class SleepCommitResult:
    accepted: bool
    dl_before: int
    dl_after: int
    compression_ratio: float
    accepted_sleeps_total: int
    gate_max_regression: float
    reason: str


class TwoSidedDictionarySleepEngine:
    """Two-sided anchored dictionary MDL sleep consolidation (`U S_t V^T`, `V6-M34`, `V6-M35`).

    Proved in `V6M34AnchoredDictionarySleepTx.lean` & `V6M35SharingFrontierELondGate.lean`:
      - One-sided sharing can never reach `3x` on square adapters; two-sided anchored
        factorization `U S_t V^T` attains `> 20x` compression while keeping linear reduced slope
        `O(#concepts)`.
      - Strict-decrease MDL odometer guarantees `accepted_sleeps + dl_current <= dl_initial`
        and zero gate-set regression (`max_regression <= 0.0`) with atomic commit-or-quarantine
        and exact `Hot == Cold` (`DelSHA == 0`) revocable replay!
    """

    def __init__(self, *, shared_rank_k: int = 8, bits_per_entry: int = 16) -> None:
        self.shared_rank_k = require_strict_int(shared_rank_k, "shared_rank_k", min_value=1)
        self.bits_per_entry = require_strict_int(bits_per_entry, "bits_per_entry", min_value=4)
        self._tasks: Dict[str, np.ndarray] = {}
        self._tombstones: Set[str] = set()
        self.dictionary_u: Optional[np.ndarray] = None
        self.dictionary_v: Optional[np.ndarray] = None
        self.cores: Dict[str, np.ndarray] = {}
        self.accepted_sleeps: int = 0
        self.current_dl_bits: int = 0

    def _invalidate_compressed_state(self) -> None:
        self.dictionary_u = None
        self.dictionary_v = None
        self.cores.clear()

    def enroll_task_matrix(self, task_id: str, weight_delta: np.ndarray) -> bool:
        tid = str(task_id)
        if tid in self._tombstones or tid in self._tasks:
            return False
        w = np.asarray(weight_delta, dtype=np.float64)
        _require(w.ndim == 2 and w.size > 0 and bool(np.all(np.isfinite(w))), "Invalid weight_delta.")
        if self._tasks:
            ref_shape = next(iter(self._tasks.values())).shape
            _require(w.shape == ref_shape, "All task matrices must share shape.")
        self._tasks[tid] = w.copy()
        self._invalidate_compressed_state()
        self.current_dl_bits = self.raw_description_length_bits()
        return True

    def excise_task(self, task_id: str) -> bool:
        """Exact `Hot == Cold` (`DelSHA == 0`) revocation invalidating compressed cache cleanly."""
        tid = str(task_id)
        self._tombstones.add(tid)
        removed = self._tasks.pop(tid, None) is not None
        if removed:
            self._invalidate_compressed_state()
        self.current_dl_bits = self.raw_description_length_bits()
        return removed

    def raw_description_length_bits(self) -> int:
        if not self._tasks:
            return 0
        d_out, d_in = next(iter(self._tasks.values())).shape
        return int(len(self._tasks) * d_out * d_in * self.bits_per_entry)

    def attempt_sleep_commit(
        self,
        *,
        eval_regression_tolerance: float = 0.0,
        consent_verified: bool = True,
    ) -> SleepCommitResult:
        """Atomic Summer-Harvest sleep commit: compress via shared two-sided SVD `(U, V)` + small cores `S_t`."""
        if type(consent_verified) is not bool:
            raise ValueError(
                f"consent_verified must be a strict bool (got {type(consent_verified).__name__}: {consent_verified!r})."
            )
        tol = require_finite_float(eval_regression_tolerance, "eval_regression_tolerance", min_value=0.0)
        dl_before = self.current_dl_bits
        if (consent_verified is not True) or len(self._tasks) < 2:
            return SleepCommitResult(
                accepted=False,
                dl_before=dl_before,
                dl_after=dl_before,
                compression_ratio=1.0,
                accepted_sleeps_total=self.accepted_sleeps,
                gate_max_regression=0.0,
                reason="QUARANTINED_NO_CONSENT_OR_INSUFFICIENT_TASKS",
            )

        tids = sorted(self._tasks.keys())
        d_out, d_in = self._tasks[tids[0]].shape
        k = min(self.shared_rank_k, d_out, d_in)

        # Canonical order-invariant Gram sums: sum W_t W_t^T and sum W_t^T W_t!
        gram_l = np.zeros((d_out, d_out), dtype=np.float64)
        gram_r = np.zeros((d_in, d_in), dtype=np.float64)
        for tid in tids:
            w = self._tasks[tid]
            gram_l = gram_l + (w @ w.T)
            gram_r = gram_r + (w.T @ w)
        _, vec_l = np.linalg.eigh(gram_l)
        _, vec_r = np.linalg.eigh(gram_r)
        u_cand = vec_l[:, -k:][:, ::-1]
        v_cand = vec_r[:, -k:][:, ::-1]
        # Canonicalize eigenvector signs so `k!` order invariance is bit-exact!
        for col in range(k):
            idx_l = int(np.argmax(np.abs(u_cand[:, col])))
            if u_cand[idx_l, col] < 0.0:
                u_cand[:, col] *= -1.0
            idx_r = int(np.argmax(np.abs(v_cand[:, col])))
            if v_cand[idx_r, col] < 0.0:
                v_cand[:, col] *= -1.0

        cores_cand: Dict[str, np.ndarray] = {}
        max_rel_err = 0.0
        for tid in tids:
            w = self._tasks[tid]
            s_t = u_cand.T @ w @ v_cand
            cores_cand[tid] = s_t
            recon = u_cand @ s_t @ v_cand.T
            diff_norm = float(np.linalg.norm(w - recon))
            w_norm = float(np.linalg.norm(w))
            rel_err = diff_norm / w_norm if w_norm > 0.0 else diff_norm
            if (not math.isfinite(rel_err)) or rel_err > max_rel_err:
                max_rel_err = rel_err

        dl_proposed = int(((d_out * k) + (d_in * k) + len(tids) * (k * k)) * self.bits_per_entry)
        # Strict MDL decrease + exact conservative regression budget (`V6-M34`/`V6-M35`)!
        if dl_proposed < dl_before and math.isfinite(max_rel_err) and max_rel_err <= tol:
            self.dictionary_u = u_cand
            self.dictionary_v = v_cand
            self.cores = cores_cand
            self.accepted_sleeps += 1
            self.current_dl_bits = dl_proposed
            return SleepCommitResult(
                accepted=True,
                dl_before=dl_before,
                dl_after=dl_proposed,
                compression_ratio=float(self.raw_description_length_bits() / max(1, dl_proposed)),
                accepted_sleeps_total=self.accepted_sleeps,
                gate_max_regression=max_rel_err,
                reason="COMMITTED_STRICT_MDL_ZERO_REGRESSION",
            )

        return SleepCommitResult(
            accepted=False,
            dl_before=dl_before,
            dl_after=dl_before,
            compression_ratio=float(self.raw_description_length_bits() / max(1, dl_before)),
            accepted_sleeps_total=self.accepted_sleeps,
            gate_max_regression=max_rel_err,
            reason="QUARANTINED_NO_MDL_GAIN_OR_REGRESSION",
        )

    def canonical_digest(self) -> str:
        h = hashlib.sha256()
        h.update(f"sleep_mdl_v6|k={self.shared_rank_k}|".encode("utf-8"))
        for tid in sorted(self._tasks.keys()):
            h.update(f"{tid}|".encode("utf-8"))
            h.update(self._tasks[tid].tobytes())
        if self.dictionary_u is not None and self.dictionary_v is not None:
            h.update(b"|compressed=1|")
            h.update(np.ascontiguousarray(self.dictionary_u, dtype=np.float64).tobytes())
            h.update(np.ascontiguousarray(self.dictionary_v, dtype=np.float64).tobytes())
            for tid in sorted(self.cores.keys()):
                h.update(f"{tid}|".encode("utf-8"))
                h.update(np.ascontiguousarray(self.cores[tid], dtype=np.float64).tobytes())
        else:
            h.update(b"|compressed=0|")
        return h.hexdigest()


__all__ = [
    "exact_second_order_delayed_margin",
    "is_second_order_delayed_safe",
    "ShieldStepOutput",
    "ContinuousDelayedCBFShield",
    "VilleEProcessThiefAlarm",
    "SleepCommitResult",
    "TwoSidedDictionarySleepEngine",
]
