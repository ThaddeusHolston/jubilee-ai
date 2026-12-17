"""Jubilee v2.0 — NeuroGenesis: Certified 1-Parameter Early-Trunk Growth & Dense-to-Sparse Partitioning.

Integrates the kernel-verified `NeuroGenesisGrowthVerified.lean` (15 pure-Init theorems) and
`NeuroGenesisReal.lean` (6 Mathlib real-analysis theorems) primitives:
  - `compensated_rms`: Exact RMSNorm zero-padded width expansion law (`eps' = (d/D)*eps`, `g'_{1:d} = sqrt(d/D)*g`).
  - `ScalarUnit` & `LiveBank` (`NG1` typed TLV serving manifest): 1-parameter gated SwiGLU branch
    preserving exact bitwise identity whenever `gate_open=False` or `alpha == 0.0`.
  - `partition_boxes` & `sparse_swiglu`: Certified rational Dense-to-MoE SwiGLU channel partitioning.
  - `attention_lip`, `swiglu_lip`, `radii`: Exact rational multi-layer nonlinear drift-tube certificates.
  - `CStarNeuroGenesisController` & `fit_neurogenesis_scalar_unit`: Two-World (`D_audit ->> D_serve`)
    sticky-`C*` growth controller and own-route local 1-parameter scalar trainer (`DelSHA == 0`).

Zero `assert` statements (`python -O` safe) and 100% pure-NumPy + stdlib at import time.
"""
from __future__ import annotations

import hashlib
import math
import threading
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from typing import Any, Callable, Dict, Iterable, Optional, Sequence, Tuple

import numpy as np

from ._guards import (
    encode_typed_tlv,
    require_finite_array,
    require_finite_float,
    require_strict_int,
    sha256_typed_tlv,
)
from .audit_ledger import CStarTwoPhaseSemilattice
from .data_plane import rmsnorm_fp64


def _array(x: Any, n: int | None = None) -> np.ndarray:
    if np.asarray(x).dtype.kind not in "ifu":
        raise ValueError("expected a real numeric array")
    return require_finite_array(x, ndim=n, non_empty=True)


def _positive(x: float) -> float:
    return require_finite_float(x, min_value=0, strict_min=True)


def _bool(x: bool) -> bool:
    if type(x) is not bool:
        raise ValueError("expected a literal bool")
    return x


_LN2_DEC_50: Optional[Decimal] = None


def _get_ln2_dec() -> Decimal:
    global _LN2_DEC_50
    if _LN2_DEC_50 is None:
        with localcontext() as ctx:
            ctx.prec = 55
            _LN2_DEC_50 = Decimal(2).ln()
    return _LN2_DEC_50


def _silu_frexp(val: float) -> Tuple[float, int]:
    """Return exact binary64 mantissa/exponent `(m, e)` for `SiLU(val) = m * 2^e`.

    For deep negative tails (`val < -700`), avoids premature binary64 underflow of `exp(val)`
    so subsequent scaling by large `alpha`, `u`, or `v` preserves representable updates (`B05-39`).
    """
    if val >= 0.0:
        if val > 709.0:
            return math.frexp(val)
        return math.frexp(val / (1.0 + math.exp(-val)))
    if val >= -700.0:
        ez = math.exp(val)
        return math.frexp(val * (ez / (1.0 + ez)))
    # For val < -700, exp(val) < 1e-304 so 1 + exp(val) == 1 to >300 digits: SiLU(val) == val * exp(val).
    # Binary64 products of 3 other finite factors have total exponent <= 3 * 1024 = 3072,
    # so any k < -5000 must underflow below 2^-1900 regardless of finite multipliers.
    k = int(math.floor(val / math.log(2.0)))
    if k < -5000:
        return 0.0, 0
    ln2 = _get_ln2_dec()
    with localcontext() as ctx:
        ctx.prec = 55
        v_dec = Decimal(val)
        rem = v_dec - Decimal(k) * ln2
        mant_val = float(v_dec * rem.exp())
    ms, e_extra = math.frexp(mant_val)
    return ms, k + e_extra


def _silu_scalar(val: float) -> float:
    """Overflow/underflow-safe scalar SiLU evaluation."""
    if val >= 0.0:
        if val > 709.0:
            return val
        return val / (1.0 + math.exp(-val))
    if val >= -700.0:
        ez = math.exp(val)
        return val * (ez / (1.0 + ez))
    ms, es = _silu_frexp(val)
    if ms == 0.0 or es < -1100:
        return 0.0
    return math.ldexp(ms, es)


def _canonical_dot_row(a: np.ndarray, b: np.ndarray) -> float:
    """Layout- and batch-size-invariant exact Shewchuk inner product (`VF-0295`)."""
    a1 = np.ascontiguousarray(a, dtype=np.float64).ravel()
    b1 = np.ascontiguousarray(b, dtype=np.float64).ravel()
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        prods = a1 * b1
    return float(math.fsum(prods.tolist()))


def _canonical_rmsnorm_row(x_row: np.ndarray, g: np.ndarray, eps: float) -> np.ndarray:
    """Layout-invariant canonical RMSNorm per row with unified cliff-free rescaling (`VF-0295`, `W05-A31-R2-F05`)."""
    xr = np.ascontiguousarray(x_row, dtype=np.float64).ravel()
    d = xr.size
    m_x = float(np.max(np.abs(xr))) if d > 0 else 0.0
    if m_x == 0.0:
        return np.zeros(d, dtype=np.float64)
    # Unified scale `max(max(|x|), sqrt(eps))` avoids BOTH `m_x^2` overflow (`1e200`) and
    # `m_x <= 1e-150` cliff discontinuities smoothly across all finite binary64 inputs!
    sqrt_eps = math.sqrt(eps)
    scale = m_x if m_x >= sqrt_eps else sqrt_eps
    xs = xr / scale
    s_eps = sqrt_eps / scale
    ms_scaled = math.fsum((xs * xs).tolist()) / float(d)
    denom_unit = math.sqrt(ms_scaled + s_eps * s_eps)
    # Divide `xs = xr / scale` by `denom_unit` directly so `scale * denom_unit` never overflows!
    normed = (xs / denom_unit) * g
    if not np.all(np.isfinite(normed)):
        raise ValueError("non-finite RMSNorm result")
    return normed


def _scaled_scalar_update_frexp(
    alpha: float, ms: float, es: int, u_val: float, v: np.ndarray
) -> np.ndarray:
    """Elementwise exponent-scaled product `(alpha * (ms * 2^es) * u_val) * v` avoiding spurious
    intermediate overflow, underflow on negative-tail SiLU or mixed-scale vectors, or false ceiling rejects.
    """
    v64 = np.asarray(v, dtype=np.float64)
    if alpha == 0.0 or ms == 0.0 or u_val == 0.0 or v64.size == 0:
        return np.zeros_like(v64, dtype=np.float64)
    ma, ea = math.frexp(alpha)
    mu, eu = math.frexp(u_val)
    m_s, e_s = math.frexp(ma * ms * mu)
    if m_s == 0.0:
        return np.zeros_like(v64, dtype=np.float64)
    e_base = ea + int(es) + eu + e_s
    mv, ev = np.frexp(v64)
    m_prod, e_prod = np.frexp(m_s * mv)
    e_final = e_base + ev.astype(np.int64) + e_prod.astype(np.int64)
    nz = v64 != 0.0
    if bool(np.any(nz & (e_final > 1024))):
        raise ValueError("scalar update exceeds finite binary64 range")
    # Clamp tiny underflowing exponents cleanly to -1100 before int32 ldexp
    e_safe = np.clip(e_final, -1100, 1024).astype(np.int32)
    with np.errstate(over="ignore", under="ignore", invalid="ignore"):
        out = np.where(nz, np.ldexp(m_prod, e_safe), 0.0)
    if not np.all(np.isfinite(out)):
        raise ValueError("scalar update exceeds finite binary64 range")
    return out


def _scaled_scalar_update(alpha: float, s_val: float, u_val: float, v: np.ndarray) -> np.ndarray:
    """Elementwise exponent-scaled product `(alpha * s_val * u_val) * v` avoiding spurious
    intermediate overflow, underflow on mixed-scale vectors, or false ceiling rejects (`W05-A31-R2-F04`).
    """
    if s_val == 0.0:
        return np.zeros_like(np.asarray(v, dtype=np.float64), dtype=np.float64)
    ms, es = math.frexp(s_val)
    return _scaled_scalar_update_frexp(alpha, ms, es, u_val, v)


def _silu(x: np.ndarray) -> np.ndarray:
    arr = np.asarray(x, dtype=np.float64)
    pos = arr >= 0.0
    out = np.empty_like(arr, dtype=np.float64)
    if np.any(pos):
        ap = arr[pos]
        out[pos] = np.where(ap > 709.0, ap, ap / (1.0 + np.exp(-np.minimum(ap, 709.0))))
    if np.any(~pos):
        an = arr[~pos]
        ez = np.exp(np.maximum(an, -745.0))
        out[~pos] = np.where(an < -745.0, 0.0, an * (ez / (1.0 + ez)))
    return out


def compensated_rms(gain: np.ndarray, eps: float, width: int) -> tuple[np.ndarray, float]:
    """Exact real-arithmetic RMSNorm width-compensation parameters for zero padding from `d` to `width`."""
    g = _array(gain, 1)
    width = require_strict_int(width, min_value=g.size)
    ratio = g.size / width
    return np.pad(g * math.sqrt(ratio), (0, width - g.size)), _positive(_positive(eps) * ratio)


@dataclass(frozen=True)
class ScalarUnit:
    """Immutable 1-parameter gated structural growth payload (`rows`: gain, gate, up, direction)."""

    key: str
    layer: int
    alpha: float
    eps: float
    rows: bytes

    def __post_init__(self) -> None:
        if type(self.key) is not str or not self.key or not self.key.isascii():
            raise ValueError("expected a nonempty ASCII key")
        object.__setattr__(self, "layer", require_strict_int(self.layer, min_value=0))
        object.__setattr__(self, "alpha", require_finite_float(self.alpha))
        object.__setattr__(self, "eps", _positive(self.eps))
        if type(self.rows) is not bytes or not self.rows or len(self.rows) % 32:
            raise ValueError("invalid payload length")
        _array(self.factors(), 2)

    @classmethod
    def freeze(
        cls,
        key: str,
        layer: int,
        alpha: float,
        eps: float,
        gain: np.ndarray,
        gate: np.ndarray,
        up: np.ndarray,
        direction: np.ndarray,
    ) -> ScalarUnit:
        a = np.stack([_array(t, 1) for t in (gain, gate, up, direction)])
        return cls(key, layer, alpha, eps, a.astype("<f8").tobytes())

    def factors(self) -> np.ndarray:
        return np.frombuffer(self.rows, dtype="<f8").reshape(4, -1)

    def persistent_bytes(self) -> int:
        return len(encode_typed_tlv((self.key, self.layer, self.alpha, self.eps, self.rows)))

    def apply(self, h: np.ndarray, *, gate_open: bool) -> np.ndarray:
        """Apply once at the chosen block exit; returns `h` untouched if `gate_open=False` or `alpha==0`.

        Uses layout-invariant canonical per-row Shewchuk reductions (`VF-0295`) and exponent-scaled
        products (`VF-0296`) so C/F layout, batch size, and wide dynamic ranges stay exact.
        """
        if not _bool(gate_open) or self.alpha == 0:
            return h
        g, w, u, v = self.factors()
        x = _array(h)
        if x.ndim < 1 or x.shape[-1] != g.size:
            raise ValueError("residual width mismatch")
        orig_shape = x.shape
        x_2d = np.ascontiguousarray(x, dtype=np.float64).reshape(-1, g.size)
        out_2d = np.empty_like(x_2d, dtype=np.float64)
        with np.errstate(over="raise", invalid="raise", divide="raise"):
            for i in range(x_2d.shape[0]):
                z_i = _canonical_rmsnorm_row(x_2d[i], g, self.eps)
                zw_i = _canonical_dot_row(z_i, w)
                zu_i = _canonical_dot_row(z_i, u)
                ms_i, es_i = _silu_frexp(zw_i)
                delta_i = _scaled_scalar_update_frexp(self.alpha, ms_i, es_i, zu_i, v)
                row_out = x_2d[i] + delta_i
                if not np.all(np.isfinite(row_out)):
                    raise ValueError("non-finite ScalarUnit output")
                out_2d[i] = row_out
        return _array(out_2d.reshape(orig_shape))


@dataclass(frozen=True)
class LiveBank:
    """Canonical `D_serve` view of active structural growth units (`0` tombstone leakage)."""

    units: tuple[ScalarUnit, ...] = ()

    def __post_init__(self) -> None:
        units = tuple(sorted(self.units, key=lambda u: u.key))
        if len({u.key for u in units}) != len(units):
            raise ValueError("duplicate key")
        object.__setattr__(self, "units", units)

    def without(self, key: str) -> LiveBank:
        return LiveBank(tuple(u for u in self.units if u.key != key))

    def manifest(self) -> bytes:
        return encode_typed_tlv(
            ("NG1", tuple((u.key, u.layer, u.alpha, u.eps, u.rows) for u in self.units))
        )

    def manifest_sha256(self) -> str:
        return hashlib.sha256(self.manifest()).hexdigest()


class CStarNeuroGenesisController:
    """Two-World (`D_audit ->> D_serve`) controller for revocable `ScalarUnit` early-trunk growth.

    Enforces sticky `C*` anti-resurrection (`p2_excised_growth_unit_never_resurrected`) and
    own-route locality (`p2_growth_excision_own_route_delsha_zero`): excising any growth unit
    never perturbs surviving growth units and produces a bit-identical `LiveBank` to a fresh
    cold build over surviving units in any `k!` order.
    """

    def __init__(self, cstar: Optional[CStarTwoPhaseSemilattice] = None) -> None:
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self._active: Dict[str, ScalarUnit] = {}
        self._lock = threading.RLock()

    def __getstate__(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            st = dict(self.__dict__)
            st.pop("_lock", None)
            return st

    def __setstate__(self, state: Dict[str, Any]) -> None:
        self.__dict__.update(state)
        self._lock = threading.RLock()

    def _sync_cstar_locked(self) -> Tuple[int, Any, Dict[str, str]]:
        """Remove any units peer-excised, graduated, or refused on shared C* (properly locking C* and including refused_history)."""
        rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
        with self.cstar._lock:
            tomb_roles = frozenset(self.cstar.tombstoned_roles)
        roles_map = getattr(self, "_roles", {})
        stale = [
            k
            for k in self._active
            if k not in live_ids
            or roles_map.get(k, f"neurogenesis:{k}") in tomb_roles
            or (k in live_roles and k in roles_map and live_roles[k] != roles_map[k])
        ]
        for k in stale:
            self._active.pop(k, None)
            roles_map.pop(k, None)
        return rev, live_ids, live_roles

    def enroll(
        self,
        unit: ScalarUnit,
        *,
        role_key: Optional[str] = None,
        check_cstar: bool = True,
        _allow_pre_ledger_stage: bool = False,
    ) -> bool:
        _bool(check_cstar)
        if not isinstance(unit, ScalarUnit):
            raise ValueError("expected ScalarUnit")
        rk = f"neurogenesis:{unit.key}" if role_key is None else str(role_key)
        with self._lock, self.cstar._lock:
            if not hasattr(self, "_roles"):
                self._roles: Dict[str, str] = {}
            self._sync_cstar_locked()
            if unit.key in self._active:
                return False
            if any(existing_rk == rk for existing_rk in self._roles.values()):
                return False
            if check_cstar:
                ok, _ = self.cstar.enroll(unit.key, role_key=rk)
                if not ok:
                    return False
            else:
                # Mirror admission requires LIVE C* enrollment + matching role (`W05-A31-R2-F01`)!
                if not _allow_pre_ledger_stage:
                    _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
                    if unit.key not in live_ids or live_roles.get(unit.key) != rk:
                        return False
                allowed, _ = self.cstar.check_sticky_guard(unit.key, role_key=rk)
                if not allowed:
                    return False
            self._active[unit.key] = unit
            self._roles[unit.key] = rk
            return True

    def hot_excise(self, key: str, *, update_cstar: bool = True) -> bool:
        _bool(update_cstar)
        if type(key) is not str or not key:
            raise ValueError("nonempty key required")
        with self._lock, self.cstar._lock:
            if update_cstar:
                self.cstar.excise(key)
            existed = self._active.pop(key, None) is not None
            if hasattr(self, "_roles"):
                self._roles.pop(key, None)
            self._sync_cstar_locked()
            return existed

    def serving_bank(self) -> LiveBank:
        with self._lock:
            _rev, live_ids, _ = self._sync_cstar_locked()
            live_units = tuple(self._active[k] for k in sorted(self._active) if k in live_ids)
            return LiveBank(live_units)

    def manifest_sha256(self) -> str:
        return self.serving_bank().manifest_sha256()


def fit_neurogenesis_scalar_unit(
    key: str,
    layer: int,
    H_layer_own: np.ndarray,
    target_deltas: np.ndarray,
    *,
    gain: Optional[np.ndarray] = None,
    eps: float = 1e-6,
    l2_reg: float = 1e-3,
    max_abs_alpha: float = 4.0,
) -> Tuple[ScalarUnit, Dict[str, float]]:
    """Fit a strictly own-route local 1-parameter `ScalarUnit` (`DelSHA == 0`).

    Determines unit-norm `(gate w, up u, direction v)` strictly from `H_layer_own` and
    `target_deltas` via sign-canonical SVD, then solves in closed form for the single
    trainable scalar `alpha` minimizing `||alpha * f(H) v^T - target_deltas||_F^2 + l2_reg * alpha^2`.
    """
    H = _array(H_layer_own, 2)
    T = _array(target_deltas, 2)
    if H.shape != T.shape:
        raise ValueError("H_layer_own and target_deltas must share shape [N, d]")
    n, d = H.shape
    g = np.ones(d, dtype=np.float64) if gain is None else _array(gain, 1)
    if g.size != d:
        raise ValueError("gain dimension mismatch")
    eps_val = _positive(eps)
    reg = require_finite_float(l2_reg, min_value=0.0)
    cap = _positive(max_abs_alpha)

    # 1. Dominant target residual direction v (sign-canonical)
    _, _, vt_t = np.linalg.svd(T, full_matrices=False)
    v = vt_t[0].copy()
    idx_v = int(np.argmax(np.abs(v)))
    if v[idx_v] < 0.0:
        v = -v
    proj_targets = T @ v  # [N]

    # 2. RMSNorm input states & own-route gate/up directions (w, u)
    Z = rmsnorm_fp64(H, g, eps_val)
    weighted_z = Z * proj_targets[:, None]
    mean_pos = np.mean(weighted_z, axis=0)
    nrm_w = float(np.linalg.norm(mean_pos))
    if nrm_w > 1e-12:
        w = mean_pos / nrm_w
    else:
        _, _, vt_z = np.linalg.svd(Z, full_matrices=False)
        w = vt_z[0].copy()
        if w[int(np.argmax(np.abs(w)))] < 0.0:
            w = -w

    # Quadratic/parity partner `u`: weighted correlation after gating by SiLU(Z @ w)
    silu_zw = _silu(Z @ w)
    corr_u = (Z.T @ (proj_targets * np.where(np.abs(silu_zw) > 1e-9, np.sign(silu_zw), 1.0))) / float(n)
    nrm_u = float(np.linalg.norm(corr_u))
    u = corr_u / nrm_u if nrm_u > 1e-12 else w.copy()

    # 3. Exact closed-form 1-scalar ridge optimum for `||alpha * f(H) v^T - target_deltas||_F^2 + l2_reg * alpha^2` (`W05-A32-R2-F13`)
    f_vals = _silu(Z @ w) * (Z @ u)  # [N]
    escape_first_order = float(np.dot(f_vals, proj_targets) / float(n))
    denom = float(np.dot(f_vals, f_vals)) + reg
    alpha_raw = float(np.dot(f_vals, proj_targets)) / max(denom, 1e-15)
    alpha_opt = float(np.clip(alpha_raw, -cap, cap))

    unit = ScalarUnit.freeze(key, layer, alpha_opt, eps_val, g, w, u, v)
    pred = (alpha_opt * f_vals)[:, None] * v[None, :]
    mse_before = float(np.mean(T * T))
    mse_after = float(np.mean((T - pred) ** 2))
    return unit, {
        "alpha": alpha_opt,
        "first_order_escape_dot": escape_first_order,
        "mse_before": mse_before,
        "mse_after": mse_after,
    }


@dataclass(frozen=True)
class Partition:
    """Immutable channel indices, exact real omission budget, binary64 error allowance, and plan digest."""

    shared: tuple[int, ...]
    experts: tuple[tuple[int, ...], ...]
    bound: Fraction
    boxes: tuple[tuple[bytes, bytes], ...]
    weight_digest: str
    fp64_error_bound: Fraction = Fraction(0)
    plan_digest: str = ""

    @property
    def total_budget(self) -> Fraction:
        """Combined real omission + binary64 forward rounding upper bound (`VF-0025`)."""
        return self.bound + self.fp64_error_bound


def _compute_partition_digest(
    shared: tuple[int, ...],
    experts: tuple[tuple[int, ...], ...],
    bound: Fraction,
    boxes: tuple[tuple[bytes, bytes], ...],
    weight_digest: str,
    fp64_error_bound: Fraction,
) -> str:
    return sha256_typed_tlv(
        (
            "NG_PARTITION_V2",
            shared,
            experts,
            (bound.numerator, bound.denominator),
            boxes,
            weight_digest,
            (fp64_error_bound.numerator, fp64_error_bound.denominator),
        )
    )


def _weights(gate: np.ndarray, up: np.ndarray, down: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    g, u, v = (_array(a, 2) for a in (gate, up, down))
    if g.shape != u.shape or v.shape != g.T.shape:
        raise ValueError("expected [m,d], [m,d], [d,m]")
    return g, u, v


_BIN64_SUBNORMAL_MIN = Fraction(1, 1 << 1074)


def _box_dot_real_and_fp64(
    w: np.ndarray,
    box: Tuple[Tuple[Fraction, Fraction], ...],
) -> Tuple[Fraction, Fraction]:
    """Return `(real_max_abs, fp64_dot_error_ub)` for `w . x` over `x in box` (`VF-0025`, `W05-A32-R2-F01`).

    Charges binary64 multiplication rounding + subnormal floor even when `nz_terms == 1`!
    """
    lo_acc = hi_acc = Fraction(0)
    abs_sum = Fraction(0)
    nz_terms = 0
    for t, (a_i, b_i) in zip(w, box):
        ft = Fraction(t)
        if ft == 0 or (a_i == 0 and b_i == 0):
            continue
        p_i, q_i = ft * a_i, ft * b_i
        lo_acc += min(p_i, q_i)
        hi_acc += max(p_i, q_i)
        term_abs = max(abs(p_i), abs(q_i))
        abs_sum += term_abs
        nz_terms += 1
    real_max = max(abs(lo_acc), abs(hi_acc))
    if nz_terms == 0:
        fp64_err = Fraction(0)
    elif nz_terms == 1:
        # Single nonzero product still incurs binary64 multiplication rounding + subnormal floor (`W05-A32-R2-F01`)!
        fp64_err = Fraction(1, 1 << 52) * abs_sum + _BIN64_SUBNORMAL_MIN
    else:
        # Higham conservative dot-product forward error bound + per-product subnormal floor
        fp64_err = Fraction(nz_terms + 2, 1 << 52) * abs_sum + Fraction(nz_terms, 1 << 1074)
    return real_max, fp64_err


def _ulp_upper_fraction(mag: Fraction) -> Fraction:
    """Strict upper bound on binary64 `ulp(mag)` as an exact `Fraction` including subnormal floor (`W05-A32-R2-F01`)."""
    if mag <= 0:
        return Fraction(0)
    num, den = mag.numerator, mag.denominator
    exp_hi = num.bit_length() - den.bit_length()
    shift = exp_hi - 51
    if shift >= 0:
        return Fraction(1 << shift, 1)
    if (-shift) >= 1074:
        return _BIN64_SUBNORMAL_MIN
    return Fraction(1, 1 << (-shift))


def _channel_box_bounds(
    g: np.ndarray,
    u: np.ndarray,
    v: np.ndarray,
    intervals: Sequence[Tuple[Tuple[Fraction, Fraction], ...]],
) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """Compute per-channel `(sizes_real[j][r], sizes_fp64_extra[j][r])` covering exact real omission
    AND every binary64 rounding step in `sparse_swiglu` (dot, SiLU, product, down-mul, fsum) (`W05-A32-R2-F01`).
    """
    m, d_out = len(g), v.shape[0]
    n_boxes = len(intervals)
    chan_real_act: List[List[Fraction]] = [[Fraction(0)] * n_boxes for _ in range(m)]
    chan_fp64_act: List[List[Fraction]] = [[Fraction(0)] * n_boxes for _ in range(m)]
    row_total_mag: List[List[Fraction]] = [[Fraction(0)] * n_boxes for _ in range(d_out)]
    for j in range(m):
        for r_idx, box in enumerate(intervals):
            rg, eg = _box_dot_real_and_fp64(g[j], box)
            ru, eu = _box_dot_real_and_fp64(u[j], box)
            real_a = rg * ru
            # Include SiLU evaluation error (`<= 4*2^-52*|z| + 2^-1074`) and `silu(zg)*zu` mul rounding
            g_hi = rg + eg
            u_hi = ru + eu
            silu_err = Fraction(4, 1 << 52) * g_hi + (_BIN64_SUBNORMAL_MIN if g_hi > 0 else Fraction(0))
            act_raw = (g_hi + silu_err) * u_hi
            act_mul_err = Fraction(1, 1 << 52) * act_raw + (_BIN64_SUBNORMAL_MIN if act_raw > 0 else Fraction(0))
            fp64_a = act_raw + act_mul_err
            chan_real_act[j][r_idx] = real_a
            chan_fp64_act[j][r_idx] = fp64_a
            if fp64_a > 0:
                for i_out in range(d_out):
                    vij = abs(Fraction(v[i_out, j]))
                    if vij > 0:
                        prod_hi = vij * fp64_a
                        prod_err = Fraction(1, 1 << 52) * prod_hi + _BIN64_SUBNORMAL_MIN
                        row_total_mag[i_out][r_idx] += prod_hi + prod_err

    sizes_real: List[List[Fraction]] = [[Fraction(0)] * n_boxes for _ in range(m)]
    sizes_fp64_extra: List[List[Fraction]] = [[Fraction(0)] * n_boxes for _ in range(m)]
    for j in range(m):
        scale = sum(abs(Fraction(t)) for t in v[:, j])
        for r_idx in range(n_boxes):
            sizes_real[j][r_idx] = scale * chan_real_act[j][r_idx]
            act_hi = chan_fp64_act[j][r_idx]
            dot_extra = scale * (act_hi - chan_real_act[j][r_idx])
            out_extra = Fraction(0)
            if act_hi > 0:
                for i_out in range(d_out):
                    vij = abs(Fraction(v[i_out, j]))
                    if vij > 0:
                        # Charge down-projection product rounding + output fsum ULP rounding
                        out_extra += Fraction(1, 1 << 52) * (vij * act_hi) + _BIN64_SUBNORMAL_MIN
                        out_extra += _ulp_upper_fraction(row_total_mag[i_out][r_idx])
            sizes_fp64_extra[j][r_idx] = dot_extra + out_extra
    return sizes_real, sizes_fp64_extra


def partition_boxes(
    gate: np.ndarray,
    up: np.ndarray,
    down: np.ndarray,
    boxes: Sequence[tuple[np.ndarray, np.ndarray]],
    tolerance: Fraction = Fraction(0),
) -> Partition:
    """Exact rational Dense-to-Sparse SwiGLU channel partitioner on binary64 weights & boxes.

    Separates the exact real omission envelope (`Partition.bound`) from the binary64 forward-error
    allowance (`Partition.fp64_error_bound`) covering dot-product, SiLU, product, and output ULP
    rounding across EVERY non-owner box (`VF-0025`, `W05-A32-R2-F01`, `W05-A32-R2-F03`), and binds
    all partition fields under a tamper-evident `plan_digest` (`VF-0299`).
    """
    g, u, v = _weights(gate, up, down)
    if len(boxes) < 2 or type(tolerance) is not Fraction or tolerance < 0:
        raise ValueError("need >=2 boxes and a nonnegative Fraction")
    intervals: List[Tuple[Tuple[Fraction, Fraction], ...]] = []
    coverage: List[Tuple[bytes, bytes]] = []
    for lo, hi in boxes:
        a, b = _array(lo, 1), _array(hi, 1)
        if a.size != g.shape[1] or b.shape != a.shape or (a > b).any():
            raise ValueError("invalid coverage box")
        intervals.append(tuple(zip(map(Fraction, a), map(Fraction, b))))
        coverage.append((a.astype("<f8").tobytes(), b.astype("<f8").tobytes()))

    m = len(g)
    n_boxes = len(boxes)
    sizes_real_all, sizes_fp64_all = _channel_box_bounds(g, u, v, intervals)

    costs = []
    for j in range(m):
        sizes_real = sizes_real_all[j]
        sizes_fp64_extra = sizes_fp64_all[j]
        sizes_tot = [sizes_real[r] + sizes_fp64_extra[r] for r in range(n_boxes)]
        order = sorted(range(n_boxes), key=lambda r: (-sizes_tot[r], -sizes_real[r], r))
        owner = order[0]
        # Track independent non-owner maxima for real AND fp64 error so a different non-owner box
        # can NEVER have a larger real error than `Partition.bound` (`W05-A32-R2-F03`)!
        cost_real = max(sizes_real[r] for r in range(n_boxes) if r != owner)
        cost_fp64 = max(sizes_fp64_extra[r] for r in range(n_boxes) if r != owner)
        cost_tot = cost_real + cost_fp64
        costs.append((cost_tot, cost_real, cost_fp64, j, owner))

    shared: List[int] = []
    experts: List[List[int]] = [[] for _ in boxes]
    used_real = Fraction(0)
    used_fp64 = Fraction(0)
    for cost_tot, cost_real, cost_fp64, j, owner in sorted(costs):
        admit = (
            (cost_tot == 0)
            if tolerance == 0
            else (used_real + cost_real <= tolerance and used_fp64 + cost_fp64 <= tolerance)
        )
        if admit:
            experts[owner].append(j)
            used_real += cost_real
            used_fp64 += cost_fp64
        else:
            shared.append(j)

    shared_t = tuple(sorted(shared))
    experts_t = tuple(tuple(sorted(a)) for a in experts)
    coverage_t = tuple(coverage)
    w_digest = sha256_typed_tlv((g, u, v))
    p_digest = _compute_partition_digest(shared_t, experts_t, used_real, coverage_t, w_digest, used_fp64)
    return Partition(
        shared_t,
        experts_t,
        used_real,
        coverage_t,
        w_digest,
        used_fp64,
        p_digest,
    )


def sparse_swiglu(
    x: np.ndarray,
    gate: np.ndarray,
    up: np.ndarray,
    down: np.ndarray,
    plan: Partition,
    route: int,
) -> np.ndarray:
    """Certified top-1 sparse SwiGLU dispatch failing closed outside certified coverage boxes.

    Verifies full partition integrity (`plan_digest`, channel completeness, box validity, and
    omitted-channel budget on `boxes[route]`, `VF-0299`) and executes layout- and batch-size-
    invariant canonical per-row Shewchuk reductions (`VF-0025`, `VF-0295`).
    """
    g, u, v = _weights(gate, up, down)
    if not isinstance(plan, Partition):
        raise ValueError("expected Partition")
    if len(plan.experts) < 2 or len(plan.boxes) != len(plan.experts):
        raise ValueError("invalid partition structure")
    if type(plan.bound) is not Fraction or plan.bound < 0:
        raise ValueError("invalid partition bound")
    if type(plan.fp64_error_bound) is not Fraction or plan.fp64_error_bound < 0:
        raise ValueError("invalid partition fp64_error_bound")
    route = require_strict_int(route, min_value=0, max_value=len(plan.experts) - 1)
    x = _array(x)
    if x.ndim < 1 or x.shape[-1] != g.shape[1]:
        raise ValueError("bad width")
    w_digest = sha256_typed_tlv((g, u, v))
    if w_digest != plan.weight_digest:
        raise ValueError("weight change requires a new partition")
    # Tamper-evident Partition integrity & channel-completeness verification (`VF-0299`)!
    m, d_in = g.shape
    pool = list(plan.shared)
    for exp in plan.experts:
        pool.extend(exp)
    if sorted(pool) != list(range(m)):
        raise ValueError("partition channels must cover 0..m-1 exactly once")
    expected_digest = _compute_partition_digest(
        plan.shared, plan.experts, plan.bound, plan.boxes, plan.weight_digest, plan.fp64_error_bound
    )
    if not plan.plan_digest or plan.plan_digest != expected_digest:
        raise ValueError("partition plan_digest mismatch (tampered or uncertified partition)")
    raw_lo, raw_hi = plan.boxes[route]
    if type(raw_lo) is not bytes or type(raw_hi) is not bytes or len(raw_lo) != d_in * 8 or len(raw_hi) != d_in * 8:
        raise ValueError("malformed coverage box bytes")
    a = np.frombuffer(raw_lo, dtype="<f8")
    b = np.frombuffer(raw_hi, dtype="<f8")
    if not (np.all(np.isfinite(a)) and np.all(np.isfinite(b))) or bool((a > b).any()):
        raise ValueError("invalid coverage box bounds")
    if bool((x < a).any()) or bool((x > b).any()):
        raise ValueError("outside certified coverage")

    keep = sorted(plan.shared + plan.experts[route])
    # Verify omitted-channel real + fp64 error directly against `plan.bound` / `plan.fp64_error_bound`
    # so self-consistent hand-forged zero-budget plans are rejected fail-closed (`W05-A32-R2-F02`)!
    keep_set = set(keep)
    omitted = [j for j in range(m) if j not in keep_set]
    if omitted:
        route_box = tuple(zip(map(Fraction, a), map(Fraction, b)))
        sr_route, sf_route = _channel_box_bounds(g, u, v, [route_box])
        req_real = sum((sr_route[j][0] for j in omitted), Fraction(0))
        req_fp64 = sum((sf_route[j][0] for j in omitted), Fraction(0))
        if req_real > plan.bound or (req_real + req_fp64) > (plan.bound + plan.fp64_error_bound):
            raise ValueError(
                "partition budget understates omitted-channel error on route box (`W05-A32-R2-F02`)"
            )
    orig_shape = x.shape
    x_2d = np.ascontiguousarray(x, dtype=np.float64).reshape(-1, d_in)
    d_out = v.shape[0]
    out_2d = np.zeros((x_2d.shape[0], d_out), dtype=np.float64)
    if not keep:
        return _array(out_2d.reshape(orig_shape[:-1] + (d_out,)))
    g_keep = np.ascontiguousarray(g[keep], dtype=np.float64)
    u_keep = np.ascontiguousarray(u[keep], dtype=np.float64)
    v_keep = np.ascontiguousarray(v[:, keep], dtype=np.float64)
    k_len = len(keep)
    with np.errstate(over="raise", invalid="raise"):
        for r_i in range(x_2d.shape[0]):
            xr = x_2d[r_i]
            acts = [0.0] * k_len
            for c_idx in range(k_len):
                zg = _canonical_dot_row(xr, g_keep[c_idx])
                zu = _canonical_dot_row(xr, u_keep[c_idx])
                acts[c_idx] = _silu_scalar(zg) * zu
            for o_idx in range(d_out):
                v_row = v_keep[o_idx]
                out_2d[r_i, o_idx] = float(math.fsum(acts[c] * float(v_row[c]) for c in range(k_len)))
    return _array(out_2d.reshape(orig_shape[:-1] + (d_out,)))


def _nonneg(*xs: Fraction) -> None:
    if any(type(x) is not Fraction or x < 0 for x in xs):
        raise ValueError("supply nonnegative rational upper bounds")


def attention_lip(
    q: Fraction,
    k: Fraction,
    v: Fraction,
    Q: Fraction,
    K: Fraction,
    V: Fraction,
    inv_sqrt_head: Fraction,
) -> Fraction:
    _nonneg(q, k, v, Q, K, V, inv_sqrt_head)
    return v + V * (q * K + k * Q) * inv_sqrt_head


def swiglu_lip(
    g: Fraction,
    u: Fraction,
    down: Fraction,
    gate_max: Fraction,
    up_max: Fraction,
) -> Fraction:
    _nonneg(g, u, down, gate_max, up_max)
    return down * (Fraction(5, 4) * up_max * g + gate_max * u)


def radii(
    steps: Iterable[tuple[Fraction, Fraction, Fraction, Fraction]],
    initial: Fraction = Fraction(0),
) -> tuple[Fraction, ...]:
    """Exact real-arithmetic Lipschitz drift tube recurrence `(1 + n * l) * r + b <= cap`."""
    _nonneg(initial)
    result = [initial]
    for n, l, b, cap in steps:
        _nonneg(n, l, b, cap)
        r = (1 + n * l) * result[-1] + b
        if r > cap:
            raise ValueError("trust region exceeded")
        result.append(r)
    return tuple(result)


def radii_rounded(
    steps: Iterable[tuple[Fraction, Fraction, Fraction, Fraction, Fraction]],
    initial: Fraction = Fraction(0),
    *,
    dtype_label: str = "float64",
) -> dict[str, Any]:
    """Explicit rounded-arithmetic drift tube including outward per-sublayer rounding allowance
    `err_round` (`(1 + n * l) * r + b + err_round <= cap`, `VF-0300`).
    """
    _nonneg(initial)
    if type(dtype_label) is not str or not dtype_label:
        raise ValueError("dtype_label must be a non-empty string")
    result = [initial]
    for n, l, b, err_round, cap in steps:
        _nonneg(n, l, b, err_round, cap)
        r = (1 + n * l) * result[-1] + b + err_round
        if r > cap:
            raise ValueError("rounded trust region exceeded")
        result.append(r)
    return {"contract": "rounded", "dtype": dtype_label, "radii": tuple(result)}


def build_torch_unit(unit: ScalarUnit) -> Any:
    """Create a `torch.nn.Module` with exactly 1 trainable scalar parameter (`alpha`)."""
    import torch

    class Branch(torch.nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.register_buffer("rows", torch.tensor(unit.factors(), dtype=torch.float64))
            self.alpha = torch.nn.Parameter(torch.tensor(unit.alpha, dtype=torch.float64))

        def forward(self, h: Any, *, gate_open: bool) -> Any:
            if not _bool(gate_open):
                return h
            alpha_val = float(self.alpha.detach().item())
            if not math.isfinite(alpha_val):
                raise ValueError("non-finite alpha")
            if not self.training and alpha_val == 0.0:
                return h
            if not h.is_floating_point() or h.shape[-1] != self.rows.shape[1]:
                raise ValueError("expected floating point hidden states of the unit width")
            if not bool(torch.isfinite(h).all().item()):
                raise ValueError("non-finite hidden states")
            x = h.to(dtype=self.rows.dtype)
            g, w, u, v = self.rows
            # Unified cliff-free & zero-row-safe RMSNorm matching `ScalarUnit.apply` (`W05-A31-R2-F05`, `W05-A32-R2-F15`)
            sqrt_eps = math.sqrt(unit.eps)
            sqrt_eps_t = torch.tensor(sqrt_eps, dtype=x.dtype, device=x.device)
            scale = torch.maximum(x.abs().amax(dim=-1, keepdim=True), sqrt_eps_t)
            xs = x / scale
            s_eps = sqrt_eps_t / scale
            ms_scaled = xs.square().mean(dim=-1, keepdim=True) + s_eps * s_eps
            denom_unit = ms_scaled.sqrt()
            if not bool(torch.isfinite(denom_unit).all().item()) or not bool((denom_unit > 0).all().item()):
                raise ValueError("invalid normalization")
            z = (xs / denom_unit) * g
            zw = z @ w
            zu = z @ u
            f = torch.nn.functional.silu(zw) * zu
            if not bool(torch.isfinite(f).all().item()):
                raise ValueError("non-finite branch activation (overflow in silu(z@w)*(z@u))")
            # Elementwise exponent-safe `(alpha * f) * v` matching `_scaled_scalar_update` (`W05-A31-R2-F04`, `W05-A32-R2-F06`)
            if alpha_val == 0.0:
                f_det = f.detach().unsqueeze(-1)
                mf, ef = torch.frexp(f_det)
                mv, ev = torch.frexp(v)
                mp, ep = torch.frexp(mf * mv)
                etot = ef.to(torch.int64) + ev.to(torch.int64) + ep.to(torch.int64)
                nz = (f_det != 0.0) & (v != 0.0)
                if bool((nz & (etot > 1024)).any().item()):
                    raise ValueError("non-finite alpha derivative direction at alpha=0")
                fv64 = torch.where(nz, torch.ldexp(mp, etot.clamp(min=-1100, max=1024).to(torch.int32)), torch.zeros_like(mp))
                # Accumulate in float64 BEFORE casting back to `h.dtype` so tiny/large `alpha` grads don't vanish/overflow (`W05-A32-R2-F06`)!
                if not bool(torch.isfinite(fv64).all().item()):
                    raise ValueError("non-finite alpha derivative direction at alpha=0")
                y = (h.to(dtype=torch.float64) + self.alpha * fv64).to(dtype=h.dtype)
            else:
                # Exponent-scaled forward path avoiding intermediate `(alpha * f)` overflow/underflow (`W05-A31-R2-F04`)
                ma_t, ea_t = torch.frexp(self.alpha.detach())
                mf, ef = torch.frexp(f.detach().unsqueeze(-1))
                mv, ev = torch.frexp(v)
                ms_p, es_p = torch.frexp(ma_t * mf * mv)
                etot = ea_t.to(torch.int64) + ef.to(torch.int64) + ev.to(torch.int64) + es_p.to(torch.int64)
                nz = (f.detach().unsqueeze(-1) != 0.0) & (v != 0.0)
                if bool((nz & (etot > 1024)).any().item()):
                    raise ValueError("invalid growth output")
                if not self.training:
                    delta64 = torch.where(nz, torch.ldexp(ms_p, etot.clamp(min=-1100, max=1024).to(torch.int32)), torch.zeros_like(ms_p))
                    y = (x + delta64).to(dtype=h.dtype)
                else:
                    # Preserve autograd while preventing intermediate overflow via scalar scaling
                    delta64 = (self.alpha * f).unsqueeze(-1) * v
                    if not bool(torch.isfinite(delta64).all().item()):
                        delta64 = (self.alpha * (f.unsqueeze(-1) * v))
                    y = (x + delta64).to(dtype=h.dtype)
            if not bool(torch.isfinite(y).all().item()):
                raise ValueError("invalid growth output")
            return y

    return Branch()


def _assert_clean_growth_worker(backend: Any) -> List[Any]:
    """Verify isolated eval worker with ZERO deep/foreign PyTorch hooks (`VF-0302`)."""
    if backend.get_active_hook_ctx() is not None or backend.model.training:
        raise RuntimeError("requires a clean eval worker")
    if getattr(backend, "_hook_handles", None) or getattr(backend, "_attached_hook_mode", None) is not None:
        raise RuntimeError("growth execution requires an isolated worker without deep hooks")
    layers = backend._resolve_decoder_layers()
    allowed_capture_ids: set[int] = set()
    cap_h = getattr(backend, "_final_norm_capture_handle", None)
    if cap_h is not None and hasattr(cap_h, "id"):
        allowed_capture_ids.add(int(cap_h.id))
    # Scan ALL submodules in `backend.model` (including embedding layers!) plus resolved heads (`W05-A32-R2-F11`)
    modules_to_check: List[Any] = list(backend.model.modules()) if hasattr(backend.model, "modules") else list(layers)
    seen_mod_ids = {id(m) for m in modules_to_check}
    for extra_m in list(layers) + [
        backend._resolve_final_norm_module() if hasattr(backend, "_resolve_final_norm_module") else None,
        backend._resolve_lm_head_module() if hasattr(backend, "_resolve_lm_head_module") else None,
    ]:
        if extra_m is not None and id(extra_m) not in seen_mod_ids:
            modules_to_check.append(extra_m)
            seen_mod_ids.add(id(extra_m))
    def _is_approved_hook(hid: Any, fn: Any) -> bool:
        if hid in allowed_capture_ids:
            return True
        mod_name = str(getattr(fn, "__module__", "") or "")
        return mod_name.startswith("transformers.utils.output_capturing")

    for mod in modules_to_check:
        f_hooks = getattr(mod, "_forward_hooks", None)
        if isinstance(f_hooks, dict):
            foreign = [hid for hid, fn in f_hooks.items() if not _is_approved_hook(hid, fn)]
            if foreign:
                raise RuntimeError("growth execution rejected unapproved foreign forward hook on worker")
        pre_hooks = getattr(mod, "_forward_pre_hooks", None)
        if isinstance(pre_hooks, dict):
            foreign_pre = [hid for hid, fn in pre_hooks.items() if not _is_approved_hook(hid, fn)]
            if foreign_pre:
                raise RuntimeError("growth execution rejected unapproved foreign pre-hook on worker")
    return layers


def forward_growth_logits(
    backend: Any,
    router: Any,
    prompt: str,
    bank: LiveBank,
    *,
    authorize: Callable[[str, np.ndarray, np.ndarray, np.ndarray], str | None],
) -> tuple[np.ndarray, np.ndarray] | None:
    """Opt-in single-request `HuggingFaceBackend` early-trunk growth evaluator.

    Preserves Prompt-7 invariants strictly:
      1. Verifies worker isolation & zero foreign hooks BEFORE routing AND BEFORE replay (`VF-0302`).
      2. Shares ONE immutable tokenization & `position_ids` across routing and replay (`VF-0303`).
      3. If `decision.safety_vetoed` is True or an existing non-safety route fires, delegates (`None`).
      4. Only fires when `authorize(...)` returns an active `ScalarUnit` key in `bank`.
    """
    with backend._hook_lock:
        layers = _assert_clean_growth_worker(backend)
        torch = backend._torch
        if hasattr(backend, "_tokenize_prompt_batch"):
            enc = backend._tokenize_prompt_batch([prompt], max_length=512, padding=True)
        else:
            enc = backend.tokenizer(
                [prompt], return_tensors="pt", padding=True, truncation=True, max_length=512
            ).to(backend.device)
        pos_t = backend._last_real_token_positions(enc["attention_mask"])
        pos = int(pos_t[0].item())
        fwd_kwargs: dict[str, Any] = dict(enc)
        if (
            "attention_mask" in enc
            and "position_ids" not in fwd_kwargs
            and hasattr(backend, "_model_accepts_position_ids")
            and backend._model_accepts_position_ids()
        ):
            fwd_kwargs["position_ids"] = (enc["attention_mask"].long().cumsum(-1) - 1).clamp(min=0)

        with torch.no_grad():
            out_base = backend.model(**fwd_kwargs, output_hidden_states=True, use_cache=False)
            h_base = out_base.hidden_states[-1][0, pos].to(torch.float64).cpu().numpy()
            mid_idx = max(1, min(len(out_base.hidden_states) - 2, backend.num_layers // 2))
            mask = enc["attention_mask"].unsqueeze(-1).to(torch.float64)
            h_mid_t = out_base.hidden_states[mid_idx].to(torch.float64)
            mid_base = (((h_mid_t * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1.0))[0]).cpu().numpy()
            if getattr(backend, "_st_encoder", None) is not None:
                e_base = np.asarray(
                    backend._st_encoder.encode([prompt], normalize_embeddings=True, show_progress_bar=False),
                    dtype=np.float64,
                )[0]
            elif getattr(backend, "_hf_enc_model", None) is not None:
                e_base = backend.encode_embeddings_only([prompt])[0]
            else:
                emb0 = out_base.hidden_states[0].to(torch.float64)
                e_base = (((emb0 * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1.0))[0]).cpu().numpy()

        decision = router.route_multilane(e_base, h_base, query_text=prompt, h_mid_query=mid_base)
        if decision.safety_vetoed is not False or decision.active_non_safety != ():
            return None
        key = authorize(prompt, e_base, h_base, mid_base)
        if key is None:
            return None
        if type(key) is not str:
            raise ValueError("invalid authorization")
        unit = next((u for u in bank.units if u.key == key), None)
        if unit is None or unit.alpha == 0:
            return None
        # Re-verify clean worker inventory right before growth replay (`VF-0302`)!
        layers = _assert_clean_growth_worker(backend)
        if unit.layer >= len(layers):
            raise ValueError("missing growth layer")
        branch = build_torch_unit(unit).eval()
        token = {"__neurogenesis__": True, "composition_mode": "neurogenesis"}
        fired = 0

        def hook(_layer: Any, _inputs: Any, output: Any) -> Any:
            nonlocal fired
            if backend.get_active_hook_ctx() is not token:
                return None
            fired += 1
            if fired != 1:
                raise RuntimeError("reused growth layer")
            state = output[0] if isinstance(output, tuple) else output
            updated = branch.to(state.device)(state, gate_open=True)
            return (updated,) + output[1:] if isinstance(output, tuple) else updated

        handle = layers[unit.layer].register_forward_hook(hook)
        try:
            backend.set_active_hook_ctx(token)
            with torch.no_grad():
                out = backend.model(**fwd_kwargs, output_hidden_states=True, use_cache=False)
                if fired != 1:
                    raise RuntimeError("growth hook did not execute")
                return (
                    _array(out.hidden_states[-1][0, pos].double().cpu().numpy(), 1),
                    _array(out.logits[0, pos].double().cpu().numpy(), 1),
                )
        finally:
            backend.set_active_hook_ctx(None)
            handle.remove()
