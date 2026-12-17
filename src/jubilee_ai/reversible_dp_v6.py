"""Jubilee AI v6.0 — Wall 5: Reversible Differential Privacy ("Two Ledgers, One Veil", `V6-M25`–`V6-M30`).

Pure-NumPy, zero-assert (`python -O -B` safe) runtime corresponding to:
  - `lean/V6M25AnalyticGaussianGDP.lean` (exact Analytic-Gaussian `mu*` bisection + `Phi(mu/sqrt 2)`)
  - `lean/V6M26ClippedJarRidgeSensitivity.lean` (per-tenant integer-clipped exact excision `DelSHA == 0`)
  - `lean/V6M27DiscreteGaussianProjectedSSRS.lean` (discrete-Gaussian zCDP + projected Qwen-width SSRS)
  - `lean/V6M28IndividualRenyiFilter.lean` (per-tenant adaptive Rényi filter + atomic `ABSTAIN` stop)
  - `lean/V6M29HidingExecWitnessCommit.lean` (uniformly salted XOR 37-byte hiding `ExecWitness`)
  - `lean/V6M30JointPrivacyUtilityFrontier.lean` (sharp AUROC vs utility frontier)
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import math
import struct
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

_V6_PI_DEC_STR = "3.14159265358979323846264338327950288419716939937510582097494459"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-float(x) / math.sqrt(2.0))


def _log_norm_cdf(x: float) -> float:
    """Cancellation-free log Phi(x) across the entire real line (C01-11)."""
    xf = float(x)
    if xf >= -25.0:
        return math.log(0.5 * math.erfc(-xf / math.sqrt(2.0)))
    # Deep left tail u = -x > 25: Laplace continued fraction for Mills ratio
    u = -xf
    cf = 0.0
    for m in range(36, 0, -1):
        cf = float(m) / (u + cf)
    mills = 1.0 / (u + cf)
    return -0.5 * u * u - 0.5 * math.log(2.0 * math.pi) + math.log(mills)


_V6_PI_CACHE: Dict[int, Decimal] = {}


def _v6_dec_pi(prec: int) -> Decimal:
    p = max(80, int(prec))
    cached = _V6_PI_CACHE.get(p)
    if cached is not None:
        return cached
    with localcontext() as ctx:
        ctx.prec = p + 12
        a = Decimal(1)
        b = Decimal(1) / Decimal(2).sqrt()
        t = Decimal("0.25")
        k = Decimal(1)
        tol = Decimal(10) ** (-(p + 4))
        for _ in range(16):
            an = (a + b) * Decimal("0.5")
            bn = (a * b).sqrt()
            diff = a - an
            t -= k * diff * diff
            a, b = an, bn
            k *= Decimal(2)
            if abs(a - b) < tol:
                break
        res = ((a + b) * (a + b)) / (Decimal(4) * t)
    with localcontext() as ctx:
        ctx.prec = p
        final = +res
    _V6_PI_CACHE[p] = final
    return final


def _dec_erf_pos_v6(x: Decimal) -> Decimal:
    if x <= 0:
        return Decimal(0)
    with localcontext() as ctx:
        prec = ctx.prec
        ctx.prec = prec + 12
        sqrt_pi = _v6_dec_pi(ctx.prec).sqrt()
        split = Decimal(str(max(3.5, math.sqrt(prec * 0.45))))
        if x <= split:
            x2 = x * x
            two_x2 = Decimal(2) * x2
            term = x
            total = term
            tol = Decimal(10) ** (-(prec + 6))
            for n in range(1, max(160, int(prec * 4))):
                term = term * two_x2 / Decimal(2 * n + 1)
                total += term
                if term < tol * total:
                    break
            res = (Decimal(2) / sqrt_pi) * (-x2).exp() * total
        else:
            sqrt2 = Decimal(2).sqrt()
            u = sqrt2 * x
            cf = Decimal(0)
            for m in range(max(180, int(prec * 4)), 0, -1):
                cf = Decimal(m) / (u + cf)
            res = Decimal(1) - (-(x * x)).exp() * sqrt2 / (sqrt_pi * (u + cf))
        ctx.prec = prec
        return +res


def _dec_log_norm_cdf_v6(x: Decimal) -> Decimal:
    with localcontext() as ctx:
        prec = ctx.prec
        ctx.prec = prec + 12
        sqrt2 = Decimal(2).sqrt()
        tail_cut = Decimal(str(max(5.0, math.sqrt(prec * 0.90))))
        if x >= -tail_cut:
            if x >= 0:
                p = Decimal("0.5") * (Decimal(1) + _dec_erf_pos_v6(x / sqrt2))
            else:
                p = Decimal("0.5") * (Decimal(1) - _dec_erf_pos_v6((-x) / sqrt2))
            res = p.ln()
        else:
            u = -x
            pi = _v6_dec_pi(ctx.prec)
            cf = Decimal(0)
            for m in range(max(180, int(prec * 4)), 0, -1):
                cf = Decimal(m) / (u + cf)
            mills = Decimal(1) / (u + cf)
            res = -Decimal("0.5") * u * u - Decimal("0.5") * (Decimal(2) * pi).ln() + mills.ln()
        ctx.prec = prec
        return +res


def _dec_analytic_gaussian_delta_dec(mu: float, eps: float) -> Tuple[Decimal, int]:
    """Cancellation-free adaptive-precision Decimal Analytic-Gaussian delta(mu, eps) (A10/R3A-04)."""
    if mu <= 0.0:
        return Decimal(0), 80
    m_q = Fraction(mu)
    e_q = Fraction(eps)
    # Adapt precision whenever mu is tiny so x1 = -eps/mu + mu/2 and x2 = -eps/mu - mu/2 retain >= 60 digits
    m_exp = max(0, -int(math.floor(math.log10(min(mu, 1.0))))) if mu > 0.0 else 0
    work_prec = max(84, m_exp * 2 + 52) if eps > 0.0 else 84
    with localcontext() as ctx:
        ctx.prec = work_prec
        m_d = Decimal(m_q.numerator) / Decimal(m_q.denominator)
        e_d = Decimal(e_q.numerator) / Decimal(e_q.denominator)
        if eps == 0.0:
            val = _dec_erf_pos_v6(m_d / (Decimal(2) * Decimal(2).sqrt()))
            return val, work_prec
        x1 = -(e_d / m_d) + Decimal("0.5") * m_d
        x2 = -(e_d / m_d) - Decimal("0.5") * m_d
        log_a = _dec_log_norm_cdf_v6(x1)
        log_b = e_d + _dec_log_norm_cdf_v6(x2)
        if log_b >= log_a:
            return Decimal(0), work_prec
        diff = log_b - log_a  # < 0
        tol = Decimal(10) ** (-(work_prec - 10))
        if diff > Decimal("-1e-3"):
            term = -diff
            s = term
            for k in range(2, work_prec + 40):
                term = term * diff / Decimal(k)
                s += term
                if abs(term) < tol * abs(s):
                    break
            factor = s
        else:
            factor = Decimal(1) - diff.exp()
        val = log_a.exp() * factor
        return val, work_prec


def _dec_analytic_gaussian_delta_upper(mu: float, eps: float) -> Fraction:
    """Exact adaptive-precision Decimal conservative upper bound on Analytic-Gaussian delta(mu, eps) (A10/R3A-05)."""
    if mu <= 0.0:
        return Fraction(0, 1)
    val, work_prec = _dec_analytic_gaussian_delta_dec(mu, eps)
    if val <= 0:
        return Fraction(0, 1)
    with localcontext() as ctx:
        ctx.prec = work_prec
        enc = Decimal(10) ** (-(work_prec - 20))
        return Fraction(val * (Decimal(1) + enc))


def _float_to_pos_bits(x: float) -> int:
    return struct.unpack(">Q", struct.pack(">d", float(x)))[0]


def _pos_bits_to_float(b: int) -> float:
    return struct.unpack(">d", struct.pack(">Q", int(b)))[0]


def analytic_gaussian_delta(mu: float, epsilon: float) -> float:
    """Exact Analytic-Gaussian hockey-stick profile `Phi(-eps/mu + mu/2) - e^eps Phi(-eps/mu - mu/2)` (`V6-M25`).

    Uses exact `erf(mu / (2*sqrt(2)))` at `epsilon == 0` and log-space tail evaluation with
    cancellation-free adaptive-precision Decimal fallback for `epsilon > 0` (C01-11 / A10 / R3A-04).
    """
    if isinstance(mu, bool) or isinstance(epsilon, bool):
        raise ValueError("mu and epsilon must be numeric, not bool.")
    m = float(mu)
    eps = float(epsilon)
    _require(math.isfinite(m), "mu must be finite.")
    _require(math.isfinite(eps) and eps >= 0.0, "epsilon must be >= 0.")
    if m <= 0.0:
        return 0.0
    if eps == 0.0:
        # Use Decimal path whenever m/(2*sqrt(2)) or erf(...) can enter binary64 subnormal range (R4A-06)
        if m >= 1e-290:
            val = float(math.erf(m / (2.0 * math.sqrt(2.0))))
            if val > 0.0:
                return val
        dec_val, _ = _dec_analytic_gaussian_delta_dec(m, 0.0)
        return float(dec_val)
    x1 = -eps / m + 0.5 * m
    x2 = -eps / m - 0.5 * m
    # Detect float64 argument/difference cancellation before trusting fast float64 path (R3A-04)
    if m >= 1e-4 and abs(x1 - x2) >= 1e-4 * max(1.0, abs(x1)):
        log_a = _log_norm_cdf(x1)
        log_b = eps + _log_norm_cdf(x2)
        if log_b < log_a and (log_a - log_b) >= 1e-4:
            fast = float(math.exp(log_a) * (-math.expm1(log_b - log_a)))
            if fast > 0.0 and math.isfinite(fast):
                return fast
    dec_val, _ = _dec_analytic_gaussian_delta_dec(m, eps)
    return float(dec_val)


def calibrate_analytic_gaussian_mu(epsilon: float, delta: float, *, iters: int = 96) -> float:
    """Exact unique bisection root `mu*` with verified conservative `delta(mu*, eps) <= delta` (`V6-M25`, A10, R3A-05, R4A-04..05)."""
    if isinstance(epsilon, bool) or isinstance(delta, bool):
        raise ValueError("epsilon and delta must be numeric, not bool.")
    eps = float(epsilon)
    d = float(delta)
    _require(math.isfinite(eps) and eps >= 0.0, "epsilon must be >= 0.")
    _require(math.isfinite(d) and 0.0 < d < 1.0, "delta must be in (0, 1).")
    d_q = Fraction(d)
    max_f64 = sys.float_info.max

    # Grow a verified strictly infeasible upper bracket hi without an arbitrary 1e4 cap (R4A-04)
    lo = 0.0
    if eps == 0.0:
        hi = max(1e-300, min(1e4, d * math.sqrt(2.0 * math.pi) * 2.0))
    else:
        hi = max(1.0, math.sqrt(2.0 * eps))
    while _dec_analytic_gaussian_delta_upper(hi, eps) <= d_q:
        lo = hi
        if hi >= 0.5 * max_f64:
            if _dec_analytic_gaussian_delta_upper(max_f64, eps) <= d_q:
                return float(max_f64)
            hi = max_f64
            break
        hi *= 2.0

    # Phase 1: fast proposal search strictly inside [lo, hi]; NEVER shrink verified [lo, hi] without verification!
    lo_f, hi_f = lo, hi
    for _ in range(int(iters)):
        mid = 0.5 * (lo_f + hi_f)
        if mid == lo_f or mid == hi_f:
            break
        val = analytic_gaussian_delta(mid, eps)
        if val <= d:
            lo_f = mid
        else:
            hi_f = mid

    # Tighten verified bracket [lo, hi] using fast proposal ONLY where verified by exact Decimal upper bound (R4A-04)
    if lo_f > lo and _dec_analytic_gaussian_delta_upper(lo_f, eps) <= d_q:
        lo = lo_f
    if hi_f < hi and hi_f > lo and _dec_analytic_gaussian_delta_upper(hi_f, eps) > d_q:
        hi = hi_f
    # Also probe a small verified window around hi_f / lo_f so bit-order width is << 2^62 (<= 62 steps, R4A-05)
    cand_lo = 0.5 * lo_f if lo_f > 0.0 else 0.0
    if cand_lo > lo and _dec_analytic_gaussian_delta_upper(cand_lo, eps) <= d_q:
        lo = cand_lo
    cand_hi = min(hi, hi_f * 2.0) if hi_f > 0.0 else hi
    if cand_hi > lo and cand_hi < hi and _dec_analytic_gaussian_delta_upper(cand_hi, eps) > d_q:
        hi = cand_hi

    # Phase 2: exact binary search over IEEE-754 float64 bit-order on verified [lo, hi] (width <= 2^62 after tightening)
    lo_bits = _float_to_pos_bits(lo)
    hi_bits = _float_to_pos_bits(hi)
    while lo_bits + 1 < hi_bits:
        mid_bits = (lo_bits + hi_bits) // 2
        mid_f = _pos_bits_to_float(mid_bits)
        if _dec_analytic_gaussian_delta_upper(mid_f, eps) <= d_q:
            lo_bits = mid_bits
        else:
            hi_bits = mid_bits
    return float(_pos_bits_to_float(lo_bits))


def gdp_auroc_ceiling(mu: float) -> float:
    """Exact sharp `mu`-GDP AUROC ceiling `Phi(mu / sqrt(2))` (`V6-M25`, `V6-M30`)."""
    m = max(0.0, float(mu))
    return float(_norm_cdf(m / math.sqrt(2.0)))


def generic_dp_auroc_ceiling(epsilon: float, delta: float) -> float:
    """Exact tight generic `(eps, delta)`-DP AUROC ceiling `1 - (1 - delta)^2 / (1 + e^eps)` (`V6-M25`)."""
    eps = float(epsilon)
    d = float(delta)
    _require(eps >= 0.0 and 0.0 <= d <= 1.0, "Invalid (eps, delta).")
    return float(1.0 - ((1.0 - d) ** 2) / (1.0 + math.exp(eps)))


def discrete_gaussian_renyi_divergence(alpha: float, l2_sensitivity: float, sigma: float) -> float:
    """Exact discrete-Gaussian zCDP Rényi divergence ceiling `alpha * Delta^2 / (2 sigma^2)` (`V6-M27`, A11).

    Evaluated in exact rational ratio arithmetic to prevent `sigma^2` overflow returning 0.0 and rounded
    conservatively upward to float64.
    """
    if isinstance(alpha, bool) or isinstance(l2_sensitivity, bool) or isinstance(sigma, bool):
        raise ValueError("Invalid Rényi params: booleans not allowed.")
    a = float(alpha)
    sens = float(l2_sensitivity)
    sig = float(sigma)
    _require(
        math.isfinite(a) and a > 1.0 and math.isfinite(sens) and sens >= 0.0 and math.isfinite(sig) and sig > 0.0,
        "Invalid Rényi params.",
    )
    if sens == 0.0:
        return 0.0
    ratio_q = Fraction(sens) / Fraction(sig)
    val_q = (Fraction(a) * ratio_q * ratio_q) / Fraction(2, 1)
    try:
        val_f = float(val_q)
    except OverflowError as exc:
        raise ValueError("Rényi divergence overflows float64.") from exc
    if not math.isfinite(val_f):
        raise ValueError("Rényi divergence overflows float64.")
    if Fraction(val_f) < val_q:
        val_f = math.nextafter(val_f, math.inf)
        if not math.isfinite(val_f):
            raise ValueError("Rényi divergence overflows float64.")
    return val_f


@dataclass(frozen=True)
class ClippedTenantDeposit:
    """Per-tenant integer-clipped sufficient-statistic block (`V6-M26`)."""

    tenant_id: str
    gram_int: np.ndarray     # (p, p) int64
    moment_int: np.ndarray   # (p, C) int64
    count: int


@dataclass(frozen=True)
class PrivateSSRSRelease:
    """Single fresh-noise published private SSRS readout (`V6-M25`, `V6-M28`)."""

    release_counter: int
    weights: np.ndarray
    bias: np.ndarray
    mu_release: float
    sigma_noise: float
    auroc_gdp_ceiling: float
    max_tenant_renyi_spent: float
    renyi_cap: float
    abstained: bool
    reason: str


class ReversibleDPSufficientStatBank:
    """Two Ledgers, One Veil: exact `DelSHA == 0` Glass Jar + fresh Analytic-Gaussian DP (`V6-W5`).

    Guarantees proved in `V6M25..V6M30`:
      1. **Bit-Exact Per-Tenant Excision (`DelSHA == 0`, `Hot == Cold`):** Per-tenant integer
         clipping happens BEFORE ledger deposit (`aggregate_clip_not_excisable` avoided!), so
         excising any tenant subtracts its exact integers identically across all `k!` orders.
      2. **Fresh Per-Release Analytic-Gaussian Veil:** Every published snapshot draws FRESH
         independent noise keyed to `(epoch, release_counter)` — never reusing noise across
         deletions (`reused_noise_breaks_dp` prevented!) — and multi-lambda probes on the
         published noisy statistics are free post-processing.
      3. **Individual Per-Tenant Adaptive Rényi Odometer (`V6-M28`):** Each active tenant tracks
         its own cumulative `mu^2` / Rényi spend; excised tenants incur `0` future spend; any
         release that would breach any live tenant's `renyi_cap` fails closed with `ABSTAIN`.
      4. **Consented Low-Dim Projection (`p << d`, `V6-M27`):** Optional frozen orthogonal
         projection `proj_mat (d, p)` keeps noise low at full `Qwen` hidden width!
    """

    def __init__(
        self,
        *,
        feature_dim: int,
        num_classes: int,
        feature_scale: int = 512,
        tenant_l2_clip: float = 1.0,
        renyi_mu_sq_cap: float = 0.055,
        proj_mat: Optional[np.ndarray] = None,
    ) -> None:
        _require(int(feature_dim) >= 1 and int(num_classes) >= 2, "Invalid dimensions.")
        _require(int(feature_scale) >= 16, "feature_scale must be >= 16.")
        _require(math.isfinite(tenant_l2_clip) and tenant_l2_clip > 0.0, "tenant_l2_clip > 0.")
        _require(math.isfinite(renyi_mu_sq_cap) and renyi_mu_sq_cap > 0.0, "renyi_mu_sq_cap > 0.")

        self.raw_dim = int(feature_dim)
        self.num_classes = int(num_classes)
        self.feature_scale = int(feature_scale)
        self.tenant_l2_clip = float(tenant_l2_clip)
        self.renyi_mu_sq_cap = float(renyi_mu_sq_cap)
        self._renyi_cap_q: Fraction = Fraction(self.renyi_mu_sq_cap)

        if proj_mat is not None:
            pm = np.asarray(proj_mat, dtype=np.float64)
            _require(pm.ndim == 2 and pm.shape[0] == self.raw_dim and pm.shape[1] >= 1, "proj_mat shape mismatch.")
            _require(bool(np.all(np.isfinite(pm))), "proj_mat must be finite.")
            self.proj_mat: Optional[np.ndarray] = pm.copy()
            self.eff_dim = int(pm.shape[1])
        else:
            self.proj_mat = None
            self.eff_dim = self.raw_dim

        # Use exact Python arbitrary-precision ints whenever int64 Gram squaring could wrap (C01-13)
        max_q_bound = int(math.ceil(self.tenant_l2_clip * float(self.feature_scale))) + 2
        self._use_bigint_ledger: bool = (max_q_bound * max_q_bound * max(self.eff_dim, self.num_classes)) >= (1 << 58)
        ledger_dtype = object if self._use_bigint_ledger else np.int64
        self._gram_sum = np.zeros((self.eff_dim, self.eff_dim), dtype=ledger_dtype)
        self._moment_sum = np.zeros((self.eff_dim, self.num_classes), dtype=ledger_dtype)
        self._total_count: int = 0
        self._tenants: Dict[str, ClippedTenantDeposit] = {}
        self._tombstones: Set[str] = set()
        self._tenant_mu_sq_spent: Dict[str, float] = {}
        self._tenant_mu_sq_spent_q: Dict[str, Fraction] = {}
        self.release_counter: int = 0

    @staticmethod
    def _inward_clip_exact_int_matrix(mat_py: List[List[int]], cap_real: float, *, symmetric: bool) -> List[List[int]]:
        """Inward-truncate an integer matrix onto ||M||_F <= cap_real with exact integer verification (C01-12)."""
        rows = len(mat_py)
        cols = len(mat_py[0]) if rows > 0 else 0
        cap_sq_q = Fraction(cap_real) * Fraction(cap_real)
        norm_sq_int = sum(v * v for row in mat_py for v in row)
        if Fraction(norm_sq_int, 1) <= cap_sq_q:
            return mat_py
        norm_f = math.sqrt(float(norm_sq_int))
        scale = cap_real / norm_f
        clipped = [[int(math.trunc(float(v) * scale)) for v in row] for row in mat_py]
        if symmetric:
            for i in range(rows):
                for j in range(i + 1, cols):
                    # Take smaller-magnitude entry to stay strictly inward & symmetric
                    a, b = clipped[i][j], clipped[j][i]
                    chosen = a if abs(a) <= abs(b) else b
                    clipped[i][j] = chosen
                    clipped[j][i] = chosen
        # Final exact integer Frobenius check: step inward by 1 on largest entry until strictly <= cap_real^2
        norm_sq_int = sum(v * v for row in clipped for v in row)
        while Fraction(norm_sq_int, 1) > cap_sq_q:
            best_i, best_j, best_abs = 0, 0, -1
            for i in range(rows):
                for j in range(cols):
                    av = abs(clipped[i][j])
                    if av > best_abs:
                        best_abs = av
                        best_i, best_j = i, j
            if best_abs <= 0:
                break
            old = clipped[best_i][best_j]
            new = old - 1 if old > 0 else old + 1
            clipped[best_i][best_j] = new
            norm_sq_int += (new * new) - (old * old)
            if symmetric and best_i != best_j:
                clipped[best_j][best_i] = new
                norm_sq_int += (new * new) - (old * old)
        return clipped

    def _project_and_clip_tenant(self, X: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        xv = np.asarray(X, dtype=np.float64)
        yv = np.asarray(y, dtype=np.int64)
        _require(xv.ndim == 2 and xv.shape[1] == self.raw_dim and xv.shape[0] == yv.shape[0] and xv.shape[0] > 0, "Bad X/y.")
        _require(bool(np.all(np.isfinite(xv))), "X must be finite.")
        _require(bool(np.all((yv >= 0) & (yv < self.num_classes))), "y out of range.")
        # Exact power-of-two (dyadic) scaling on X rows and P columns introduces ZERO rounding error (R4A-03),
        # with exact Fraction fallback for any row showing cancellation, dynamic-range underflow, or overflow!
        n_rows = xv.shape[0]
        row_max = np.max(np.abs(xv), axis=1)
        row_exps = np.array([math.frexp(float(m))[1] if m > 0.0 else 0 for m in row_max], dtype=np.int64)
        x_dyadic = np.ldexp(xv, -row_exps[:, None])
        x_underflowed = np.any((xv != 0.0) & (x_dyadic == 0.0), axis=1)

        if self.proj_mat is not None:
            p_mat = self.proj_mat
            col_max = np.max(np.abs(p_mat), axis=0)
            col_exps = np.array([math.frexp(float(m))[1] if m > 0.0 else 0 for m in col_max], dtype=np.int64)
            p_dyadic = np.ldexp(p_mat, -col_exps[None, :])
            p_underflowed_any = bool(np.any((p_mat != 0.0) & (p_dyadic == 0.0)))
            z_scaled = x_dyadic @ p_dyadic
            z_abs_sum = np.abs(x_dyadic) @ np.abs(p_dyadic)
        else:
            col_exps = np.zeros(self.eff_dim, dtype=np.int64)
            p_underflowed_any = False
            z_scaled = x_dyadic
            z_abs_sum = np.abs(x_dyadic)

        clip_q = Fraction(self.tenant_l2_clip)
        clip_sq_q = clip_q * clip_q
        scale_f = float(self.feature_scale)
        q_py: List[List[int]] = []

        for r in range(n_rows):
            row_exact = bool(x_underflowed[r]) or p_underflowed_any
            if not row_exact:
                zs_r = z_scaled[r]
                za_r = z_abs_sum[r]
                if (not np.all(np.isfinite(zs_r))) or (not np.all(np.isfinite(za_r))):
                    row_exact = True
                elif np.any((za_r > 0.0) & (np.abs(zs_r) <= 1e-6 * za_r)):
                    row_exact = True
                elif self.proj_mat is not None and int(np.max(np.abs(row_exps[r] + col_exps))) > 900:
                    row_exact = True

            if row_exact:
                # Exact dyadic Fraction projection (immune to cancellation, huge exponents & subnormals, R4A-03!)
                xr_q = [Fraction(float(xv[r, j])) for j in range(self.raw_dim)]
                if self.proj_mat is not None:
                    z_q = [
                        sum(
                            (xr_q[j] * Fraction(float(self.proj_mat[j, c])) for j in range(self.raw_dim) if xr_q[j] != 0),
                            Fraction(0, 1),
                        )
                        for c in range(self.eff_dim)
                    ]
                else:
                    z_q = xr_q
                norm_sq_q = sum((v * v for v in z_q), Fraction(0, 1))
                if norm_sq_q == 0:
                    q_py.append([0] * self.eff_dim)
                elif norm_sq_q <= clip_sq_q:
                    q_py.append([int(v * self.feature_scale) for v in z_q])
                else:
                    # Exact rational inward truncation: floor(sqrt(a / b)) == isqrt(a // b) identically!
                    # Immune to Decimal/FP64 rounding underflow/overflow & guarantees ||q||_2 <= clip * scale (R3A-08, R4A-03).
                    row_ints: List[int] = []
                    for v in z_q:
                        if v == 0:
                            row_ints.append(0)
                        else:
                            ratio_sq = ((v * clip_q * self.feature_scale) ** 2) / norm_sq_q
                            mag = math.isqrt(ratio_sq.numerator // ratio_sq.denominator)
                            row_ints.append(mag if v > 0 else -mag)
                    q_py.append(row_ints)
            else:
                z_r = np.ldexp(z_scaled[r], row_exps[r] + col_exps)
                if not np.all(np.isfinite(z_r)):
                    raise ValueError("Projected tenant row overflowed float64 outside exact path")
                zm = float(np.max(np.abs(z_r)))
                if zm == 0.0:
                    q_py.append([0] * self.eff_dim)
                else:
                    u_r = z_r / zm
                    un = float(np.linalg.norm(u_r))
                    if un == 0.0:
                        q_py.append([0] * self.eff_dim)
                    elif (math.log(zm) + math.log(un)) > math.log(self.tenant_l2_clip):
                        zc = (u_r / un) * self.tenant_l2_clip
                        q_py.append([int(math.trunc(float(zc[c]) * scale_f)) for c in range(self.eff_dim)])
                    else:
                        q_py.append([int(math.trunc(float(z_r[c]) * scale_f)) for c in range(self.eff_dim)])

        # Overflow-free exact Gram & Moment computation (C01-13)
        max_q = max((abs(v) for row in q_py for v in row), default=0)
        if (not self._use_bigint_ledger) and (n_rows * max_q * max_q < (1 << 62)):
            q_arr = np.array(q_py, dtype=np.int64)
            y_oh = np.zeros((n_rows, self.num_classes), dtype=np.int64)
            y_oh[np.arange(n_rows), yv] = 1
            g_py = (q_arr.T @ q_arr).tolist()
            m_py = (q_arr.T @ y_oh).tolist()
        else:
            g_py = [[0] * self.eff_dim for _ in range(self.eff_dim)]
            m_py = [[0] * self.num_classes for _ in range(self.eff_dim)]
            for r in range(n_rows):
                qr = q_py[r]
                cls_r = int(yv[r])
                for i in range(self.eff_dim):
                    qi = qr[i]
                    if qi == 0:
                        continue
                    m_py[i][cls_r] += qi
                    gi = g_py[i]
                    for j in range(self.eff_dim):
                        gi[j] += qi * qr[j]

        # Exact inward Frobenius clip onto integer ball (fixes C01-12!)
        g_cap = float(self.feature_scale * self.feature_scale) * (self.tenant_l2_clip ** 2)
        m_cap = float(self.feature_scale) * self.tenant_l2_clip
        g_clipped = self._inward_clip_exact_int_matrix(g_py, g_cap, symmetric=True)
        m_clipped = self._inward_clip_exact_int_matrix(m_py, m_cap, symmetric=False)

        out_dtype = object if self._use_bigint_ledger else np.int64
        if not self._use_bigint_ledger:
            i64_lo, i64_hi = -(1 << 63), (1 << 63) - 1
            if any(not (i64_lo <= v <= i64_hi) for row in g_clipped for v in row) or any(
                not (i64_lo <= v <= i64_hi) for row in m_clipped for v in row
            ):
                self._use_bigint_ledger = True
                self._gram_sum = self._gram_sum.astype(object)
                self._moment_sum = self._moment_sum.astype(object)
                out_dtype = object
        return np.array(g_clipped, dtype=out_dtype), np.array(m_clipped, dtype=out_dtype)

    def enroll_tenant(self, tenant_id: str, X: np.ndarray, y: np.ndarray) -> bool:
        tid = str(tenant_id)
        if tid in self._tombstones or tid in self._tenants:
            return False
        g_int, m_int = self._project_and_clip_tenant(X, y)
        dep = ClippedTenantDeposit(tenant_id=tid, gram_int=g_int, moment_int=m_int, count=int(X.shape[0]))
        self._tenants[tid] = dep
        self._tenant_mu_sq_spent.setdefault(tid, 0.0)
        self._tenant_mu_sq_spent_q.setdefault(tid, Fraction(0, 1))
        if self._use_bigint_ledger or self._gram_sum.dtype == object or g_int.dtype == object:
            self._gram_sum = self._gram_sum.astype(object) + g_int.astype(object)
            self._moment_sum = self._moment_sum.astype(object) + m_int.astype(object)
        else:
            # Guard against int64 aggregate wraparound by promoting to object if near int64 limit
            g_lim = (1 << 62)
            if int(np.max(np.abs(self._gram_sum))) + int(np.max(np.abs(g_int))) >= g_lim or (
                int(np.max(np.abs(self._moment_sum))) + int(np.max(np.abs(m_int))) >= g_lim
            ):
                self._use_bigint_ledger = True
                self._gram_sum = self._gram_sum.astype(object) + g_int.astype(object)
                self._moment_sum = self._moment_sum.astype(object) + m_int.astype(object)
            else:
                self._gram_sum = self._gram_sum + g_int
                self._moment_sum = self._moment_sum + m_int
        self._total_count += dep.count
        return True

    def excise_tenant(self, tenant_id: str) -> bool:
        """Exact `Hot == Cold` (`DelSHA == 0`) integer subtraction; excised tenant pays 0 future DP spend!"""
        tid = str(tenant_id)
        self._tombstones.add(tid)
        dep = self._tenants.pop(tid, None)
        if dep is None:
            return False
        if self._gram_sum.dtype == object or dep.gram_int.dtype == object:
            self._gram_sum = self._gram_sum.astype(object) - dep.gram_int.astype(object)
            self._moment_sum = self._moment_sum.astype(object) - dep.moment_int.astype(object)
        else:
            self._gram_sum = self._gram_sum - dep.gram_int
            self._moment_sum = self._moment_sum - dep.moment_int
        self._total_count -= dep.count
        return True

    def ledger_sha256(self) -> str:
        """Internal audit-only exact Glass-Jar digest (NEVER publish unsalted externally — see `V6-M29`!)."""
        h = hashlib.sha256()
        h.update(f"rdp_jar_v6|p={self.eff_dim}|c={self.num_classes}|n={self._total_count}|".encode("utf-8"))
        # Canonical decimal ASCII works identically across int64 & arbitrary-precision object ledgers!
        h.update(",".join(str(int(v)) for v in self._gram_sum.ravel()).encode("ascii"))
        h.update(b"|")
        h.update(",".join(str(int(v)) for v in self._moment_sum.ravel()).encode("ascii"))
        return h.hexdigest()

    def release_private_ridge(
        self,
        *,
        ridge_lambda: float = 5.0,
        mu_release: float = 0.11,
        rng_seed: Optional[int] = None,
        retire_exhausted_tenants: bool = False,
    ) -> PrivateSSRSRelease:
        """Publish ONE fresh-noise DP Ridge head, charging every live tenant `mu_release^2`.

        Assumes public participation schedule under the common-schedule odometer theorem
        (`V6M28` / `V9M35`). Budget enforcement uses exact rational (`Fraction`) comparison
        with zero additive tolerance slack (C01-14).
        """
        _require(math.isfinite(ridge_lambda) and ridge_lambda > 0.0, "ridge_lambda must be > 0.")
        _require(math.isfinite(mu_release) and mu_release > 0.0, "mu_release must be > 0.")
        mu_q = Fraction(float(mu_release))
        step_mu_sq_q = mu_q * mu_q
        step_mu_sq = float(step_mu_sq_q)

        # Exact rational per-tenant Rényi filter (`V6-M28`) or auto-retire (`V9-M35`) — zero tolerance slack!
        exhausted = [
            tid
            for tid in sorted(self._tenants.keys())
            if self._tenant_mu_sq_spent_q.get(tid, Fraction(0, 1)) + step_mu_sq_q > self._renyi_cap_q
        ]
        if exhausted:
            if retire_exhausted_tenants:
                for tid in exhausted:
                    self.excise_tenant(tid)
                if not self._tenants:
                    return PrivateSSRSRelease(
                        release_counter=self.release_counter,
                        weights=np.zeros((self.eff_dim, self.num_classes), dtype=np.float64),
                        bias=np.zeros(self.num_classes, dtype=np.float64),
                        mu_release=0.0,
                        sigma_noise=float("inf"),
                        auroc_gdp_ceiling=0.5,
                        max_tenant_renyi_spent=self.renyi_mu_sq_cap,
                        renyi_cap=self.renyi_mu_sq_cap,
                        abstained=True,
                        reason="ABSTAIN_ALL_TENANTS_RETIRED",
                    )
            else:
                max_sp = max((self._tenant_mu_sq_spent.get(k, 0.0) for k in self._tenants), default=0.0)
                return PrivateSSRSRelease(
                    release_counter=self.release_counter,
                    weights=np.zeros((self.eff_dim, self.num_classes), dtype=np.float64),
                    bias=np.zeros(self.num_classes, dtype=np.float64),
                    mu_release=0.0,
                    sigma_noise=float("inf"),
                    auroc_gdp_ceiling=gdp_auroc_ceiling(math.sqrt(max(0.0, max_sp))),
                    max_tenant_renyi_spent=float(max_sp),
                    renyi_cap=self.renyi_mu_sq_cap,
                    abstained=True,
                    reason="ABSTAIN_RENYI_ODOMETER_EXHAUSTED",
                )

        # Charge ONLY currently live tenants (deleted tenants incur 0 future divergence!)
        for tid in sorted(self._tenants.keys()):
            new_q = self._tenant_mu_sq_spent_q.get(tid, Fraction(0, 1)) + step_mu_sq_q
            self._tenant_mu_sq_spent_q[tid] = new_q
            self._tenant_mu_sq_spent[tid] = float(new_q)
        self.release_counter += 1

        # Fresh per-release RNG (NEVER reuses noise across releases!)
        if rng_seed is None:
            rng = np.random.default_rng()
        else:
            # Mix release_counter so even a fixed caller base seed produces strictly fresh draws per release!
            mix = hashlib.sha256(f"{int(rng_seed)}:{self.release_counter}".encode("utf-8")).digest()
            rng = np.random.default_rng(int.from_bytes(mix[:8], "little"))

        # Joint L2 sensitivity of normalized `(G, M)` is sqrt(clip^4 + clip^2)
        g_sens = self.tenant_l2_clip ** 2
        m_sens = self.tenant_l2_clip
        joint_sens = math.sqrt(g_sens * g_sens + m_sens * m_sens)
        sigma = joint_sens / float(mu_release)

        inv_s2 = 1.0 / float(self.feature_scale * self.feature_scale)
        inv_s = 1.0 / float(self.feature_scale)
        g_clean = self._gram_sum.astype(np.float64) * inv_s2
        m_clean = self._moment_sum.astype(np.float64) * inv_s

        # Symmetric Gaussian noise on Gram + independent Gaussian noise on Moments
        g_noise_raw = rng.normal(0.0, sigma, size=g_clean.shape)
        g_noise = 0.5 * (g_noise_raw + g_noise_raw.T) * math.sqrt(2.0)
        m_noise = rng.normal(0.0, sigma, size=m_clean.shape)

        # Post-process noisy sufficient statistics into Ridge head (multi-lambda probes are FREE post-processing!)
        g_pub = g_clean + g_noise
        # Project symmetric noisy Gram to PSD cone before adding ridge_lambda * I
        eigvals, eigvecs = np.linalg.eigh(g_pub)
        g_psd = (eigvecs * np.maximum(eigvals, 0.0)) @ eigvecs.T
        a_mat = g_psd + float(ridge_lambda) * np.eye(self.eff_dim, dtype=np.float64)
        w_pub = np.linalg.solve(a_mat, m_clean + m_noise)
        bias_pub = np.zeros(self.num_classes, dtype=np.float64)

        max_sp = max((self._tenant_mu_sq_spent.get(k, 0.0) for k in self._tenants), default=step_mu_sq)
        return PrivateSSRSRelease(
            release_counter=self.release_counter,
            weights=w_pub,
            bias=bias_pub,
            mu_release=float(mu_release),
            sigma_noise=float(sigma),
            auroc_gdp_ceiling=gdp_auroc_ceiling(math.sqrt(max(0.0, max_sp))),
            max_tenant_renyi_spent=float(max_sp),
            renyi_cap=self.renyi_mu_sq_cap,
            abstained=False,
            reason="RELEASED_FRESH_ANALYTIC_GAUSSIAN",
        )


@dataclass(frozen=True)
class SaltedHidingWitnessFrame:
    """37-byte privacy-preserving `ExecWitness` frame (`V6-M29`).

    Wire layout (exactly 37 bytes, matching `V5-M33`):
      - `1 B` op_code (`uint8`)
      - `4 B` sequence number (`uint32`, big-endian)
      - `32 B` `masked_payload = raw_payload XOR salt_32` where `raw_payload` packs
        `arg0 (8B) || arg1 (8B) || state_digest_16 (16B)`.

    Proved in `V6M29HidingExecWitnessCommit.lean`:
      - With a uniformly random secret 32-byte `salt`, the published 32-byte masked field is
        perfectly uniform and statistically independent of ledger membership (`transcript DP == snapshot DP` iff!),
        closing the unsalted SHA-256 `AUROC = 1.00` membership leak!
    """

    op_code: int
    seq_no: int
    masked_payload_32: bytes
    commitment_sha256: str

    def to_wire_37b(self) -> bytes:
        _require(0 <= self.op_code <= 255 and 0 <= self.seq_no < (1 << 32), "Invalid header fields.")
        _require(len(self.masked_payload_32) == 32, "masked_payload_32 must be exactly 32 bytes.")
        return struct.pack(">BI", int(self.op_code), int(self.seq_no)) + self.masked_payload_32


class SaltedHidingExecWitness:
    """Salted XOR hiding commitment engine for 37-byte `ExecWitness` frames (`V6-M29`)."""

    @staticmethod
    def pack_raw_payload(arg0: int, arg1: int, state_digest_hex: str) -> bytes:
        d_bytes = bytes.fromhex(str(state_digest_hex))
        _require(len(d_bytes) >= 16, "state_digest_hex must be at least 16 bytes (32 hex chars).")
        return struct.pack(">qq", int(arg0), int(arg1)) + d_bytes[:16]

    @classmethod
    def seal_frame(
        cls,
        *,
        op_code: int,
        seq_no: int,
        arg0: int,
        arg1: int,
        state_digest_hex: str,
        salt_32: bytes,
    ) -> SaltedHidingWitnessFrame:
        _require(len(salt_32) == 32, "salt_32 must be exactly 32 uniform random bytes.")
        raw = cls.pack_raw_payload(arg0, arg1, state_digest_hex)
        masked = bytes(a ^ b for a, b in zip(raw, salt_32))
        commit = hashlib.sha256(b"v6_m29_commit|" + salt_32 + raw).hexdigest()
        return SaltedHidingWitnessFrame(
            op_code=int(op_code),
            seq_no=int(seq_no),
            masked_payload_32=masked,
            commitment_sha256=commit,
        )

    @classmethod
    def open_and_verify(
        cls,
        frame: SaltedHidingWitnessFrame,
        salt_32: bytes,
        *,
        expected_arg0: int,
        expected_arg1: int,
        expected_state_digest_hex: str,
    ) -> bool:
        _require(len(salt_32) == 32, "salt_32 must be 32 bytes.")
        recovered = bytes(a ^ b for a, b in zip(frame.masked_payload_32, salt_32))
        expected = cls.pack_raw_payload(expected_arg0, expected_arg1, expected_state_digest_hex)
        commit_ok = hashlib.sha256(b"v6_m29_commit|" + salt_32 + recovered).hexdigest() == frame.commitment_sha256
        return (recovered == expected) and commit_ok


__all__ = [
    "analytic_gaussian_delta",
    "calibrate_analytic_gaussian_mu",
    "gdp_auroc_ceiling",
    "generic_dp_auroc_ceiling",
    "discrete_gaussian_renyi_divergence",
    "ClippedTenantDeposit",
    "PrivateSSRSRelease",
    "ReversibleDPSufficientStatBank",
    "SaltedHidingWitnessFrame",
    "SaltedHidingExecWitness",
]
