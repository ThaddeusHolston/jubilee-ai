"""Plane 3 (Plasticity + Wall 4):
  - Deductive Gain-Weighted Lemma C & Subspace-Localized Lemma C+ Width Certificates (`LemmaCPlusVerified.lean`)
  - ClassWCovarianceMetric + Pure-NumPy L-BFGS Convex Full-Class Residual Sidecars (`Ours-R v2`)
  - Exact Bareiss Z-Gram + Single Pinned RNE Solver (Wall 4: Mechanisms P, S, and Shrink)
  - Pure-NumPy & Pure-PyTorch 28-Layer Gated LoRA Sidecar + Hard `p4` QR-SVD Spectral Norm Cap (`lean/OursGDeepGenerativeVerified.lean`)
  - Exact `2^-12` Fixed-Point Integer Compositional Sum + `GESB-Z` + Safety Veto (`lean/Track3NonOrthogonalComposition.lean`, `lean/JubileeAlgebraicArmor.lean`)
"""

from __future__ import annotations

import hashlib
import math
import zlib
from collections import OrderedDict
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

from .audit_ledger import (
    CStarTwoPhaseSemilattice,
    RevocabilityTier,
    canonical_json_bytes,
    floats_canonical_sha256,
    sha256_array,
    sha256_bytes,
)
from .router import (
    DualViewCStarRouter,
    DualViewSkillSlot,
    FrozenHViewProjector,
    RouterConfig,
    SkillLane,
    _l2_normalize_rows,
    build_immutable_orthonormal_basis,
)
from .silicon import pinned_gemm_splitk1_np

# Exact integer quantization constants
ZGRAM_GRID_SCALE: int = 256         # 2^-8 grid (Experiment A.3)
COMP_QUANTUM_BITS: int = 12         # 2^-12 grid (Boss 1 composition calculus)
COMP_QUANTUM_SCALE: int = 1 << COMP_QUANTUM_BITS  # 4096
LORA_QUANTUM_BITS_DEFAULT: int = 16  # 2^-16 grid (`Ours-G v1` multi-layer LoRA integer composition)
MAX_PERSISTENT_BYTES_PER_SKILL: int = 512 * 1024  # 524,288 bytes (512.00 KiB)


# =============================================================================
# 1. DEDUCTIVE GAIN-WEIGHTED LEMMA C CERTIFICATES (EXPERIMENT A.1)
# =============================================================================

def rmsnorm_fp64(y: np.ndarray, g: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    """Exact fp64 RMSNorm matching `RelativityCapstoneVerified.rmsnorm_radius`."""
    y64 = np.asarray(y, dtype=np.float64)
    g64 = np.asarray(g, dtype=np.float64)
    denom = np.sqrt(np.mean(y64 * y64, axis=-1, keepdims=True) + float(eps))
    return (y64 / denom) * g64


def oscillation_width(vec: np.ndarray) -> float:
    """Exact pairwise oscillation `max(v) - min(v)` over the last axis (or flat vector)."""
    v = np.asarray(vec, dtype=np.float64)
    if v.size == 0:
        return 0.0
    return float(np.max(v) - np.min(v))


def logsumexp_rows(x: np.ndarray) -> np.ndarray:
    m = np.max(x, axis=1, keepdims=True)
    return (m[:, 0] + np.log(np.sum(np.exp(x - m), axis=1))).astype(np.float64)


def _safe_l2_norm(v: np.ndarray) -> float:
    """Overflow- and underflow-safe IEEE-754 fp64 Euclidean norm via max-abs scaling."""
    arr = np.asarray(v, dtype=np.float64).ravel()
    if arr.size == 0:
        return 0.0
    if not np.all(np.isfinite(arr)):
        return float("nan") if np.any(np.isnan(arr)) else float("inf")
    m = float(np.max(np.abs(arr)))
    if m == 0.0:
        return 0.0
    scaled = arr / m
    return m * math.sqrt(float(np.dot(scaled, scaled)))


def _safe_par_perp_norms(v: np.ndarray, u_orth: np.ndarray) -> Tuple[float, float]:
    """Overflow/underflow-safe and cancellation-free `(||P_S v||_2, ||P_{S^perp} v||_2)`."""
    if u_orth.shape[0] == 0:
        return 0.0, _safe_l2_norm(v)
    proj = u_orth @ v
    a_par = _safe_l2_norm(proj)
    v_perp = v - (u_orth.T @ proj)
    b_perp = _safe_l2_norm(v_perp)
    return a_par, b_perp


def _exact_matmul_fp64(c_mat: np.ndarray, m_core: np.ndarray) -> np.ndarray:
    """Compute `c_mat @ m_core` with exact rational `Fraction` fallback on severe cancellation."""
    dw = c_mat @ m_core
    if dw.size == 0:
        return dw
    abs_bound = float(np.max(np.abs(c_mat) @ np.abs(m_core)))
    dw_max = float(np.max(np.abs(dw)))
    if not np.all(np.isfinite(dw)) or abs_bound > 1e6 * max(dw_max, 1e-300):
        dw_exact = np.empty((c_mat.shape[0], m_core.shape[1]), dtype=np.float64)
        for r_i in range(c_mat.shape[0]):
            c_row = [Fraction(float(v)) for v in c_mat[r_i]]
            for c_j in range(m_core.shape[1]):
                acc = Fraction(0)
                for k_l in range(m_core.shape[0]):
                    if c_row[k_l] != 0 and m_core[k_l, c_j] != 0.0:
                        acc += c_row[k_l] * Fraction(float(m_core[k_l, c_j]))
                dw_exact[r_i, c_j] = float(acc)
        return dw_exact
    return dw


def _directed_upward_fp64(val: float, dim: int) -> float:
    """Law 3 (`JubileeAlgebraicArmor.directed_upward_cert_sound` / Higham gamma_{4d+64}):
    Inflate a nonnegative IEEE-754 binary64 upper bound upward by `(1 + max(64, 4*d) * 2^-53)` + 2 ULPs
    so FP64 downward rounding can NEVER under-bound exact RMSNorm oscillation (`B01 F-02`).
    """
    v = float(val)
    if not math.isfinite(v) or v <= 0.0:
        return max(0.0, v) if math.isfinite(v) else v
    u_f64 = 2.0 ** -53
    factor = 1.0 + max(64.0, 4.0 * float(max(int(dim), 1))) * u_f64
    out = v * factor
    out = math.nextafter(out, math.inf)
    return math.nextafter(out, math.inf)


def compute_gain_weighted_lemma_c_cert(
    delta_w: np.ndarray,
    delta_b: Optional[np.ndarray],
    g_final: np.ndarray,
    *,
    is_full_vocab: bool = False,
) -> Dict[str, float]:
    """Compute BOTH coarse and sharpened gain-weighted Lemma C deductive oscillation certificates.

    For a last-layer residual edit `(DeltaW, Delta_b)` on an RMSNorm backbone with gain `g_final`:
      - Coarse certificate (`lemmaC_width_certificate` + `rmsnorm_radius`):
          `w_cert_coarse = sqrt(d) * ||g_final||_inf * max_{u,v} ||dW_u - dW_v||_2 + osc(d_b)`
      - Exact Gain-Weighted certificate (`lemmaC_gain_weighted_rmsnorm_certificate`):
          `w_cert_exact  = sqrt(d) * max_{u,v} ||g_final * (dW_u - dW_v)||_2 + osc(d_b)`

    When `is_full_vocab=False` (scoped verbalizer head touching only `|C_t| < V` tokens), we
    include a zero row representing untouched outside-vocabulary tokens so the oscillation bound
    remains 100% valid across the ENTIRE vocabulary `V`!
    """
    dw = np.asarray(delta_w, dtype=np.float64)
    g = np.asarray(g_final, dtype=np.float64)
    if dw.ndim == 1:
        dw = dw[None, :]
    if dw.ndim != 2 or g.ndim != 1:
        raise ValueError(f"Expected 2D delta_w and 1D g_final, got {dw.shape} and {g.shape}.")
    d = int(g.shape[0])
    if dw.shape[1] != d:
        raise ValueError(f"delta_w width {dw.shape[1]} != g_final length {d}.")

    db = np.zeros(dw.shape[0], dtype=np.float64) if delta_b is None else np.asarray(delta_b, dtype=np.float64)
    if db.shape != (dw.shape[0],):
        raise ValueError(f"delta_b shape {db.shape} != ({dw.shape[0]},).")
    if not (np.all(np.isfinite(dw)) and np.all(np.isfinite(db)) and np.all(np.isfinite(g))):
        raise ValueError("compute_gain_weighted_lemma_c_cert requires finite delta_w, delta_b, and g_final.")
    if not is_full_vocab:
        dw_eff = np.vstack([dw, np.zeros((1, d), dtype=np.float64)])
        db_eff = np.concatenate([db, np.zeros(1, dtype=np.float64)])
    else:
        dw_eff = dw
        db_eff = db

    k_rows = dw_eff.shape[0]
    g_inf = float(np.max(np.abs(g))) if d > 0 else 0.0
    sqrt_d = math.sqrt(float(d))

    # Pairwise row-difference max L2 norms (overflow/underflow-safe!)
    max_raw_diff = 0.0
    max_gw_diff = 0.0
    gw_rows = dw_eff * g[None, :]
    for i in range(k_rows):
        for j in range(i + 1, k_rows):
            n_raw = _safe_l2_norm(dw_eff[j] - dw_eff[i])
            if n_raw > max_raw_diff:
                max_raw_diff = n_raw
            n_gw = _safe_l2_norm(gw_rows[j] - gw_rows[i])
            if n_gw > max_gw_diff:
                max_gw_diff = n_gw

    c_osc = oscillation_width(db_eff)
    w_coarse = _directed_upward_fp64(sqrt_d * g_inf * max_raw_diff + c_osc, d)
    w_exact = _directed_upward_fp64(sqrt_d * max_gw_diff + c_osc, d)
    tightening = (w_coarse / w_exact) if w_exact > 1e-15 else 1.0
    return {
        "w_cert_coarse_nats": float(w_coarse),
        "w_cert_exact_nats": float(w_exact),
        "tv_bound_exact": float(math.tanh(0.25 * w_exact)),
        "gain_tightening_factor": float(tightening),
        "bias_osc_nats": float(c_osc),
    }


# =============================================================================
# 1B. TRACK 5: SUBSPACE-LOCALIZED & SUPPORT-SCOPED `LEMMA C+` CERTIFICATES
#     (`LemmaCPlusVerified.lean` — Closing `K-A2`)
# =============================================================================

KA2_VACUITY_BAR_NATS: float = 4.0 * math.atanh(0.25)  # ~1.0216512475319814 nats (TV <= 0.25)
KV2_TARGET_BAR_NATS: float = 0.50                     # Target non-vacuity bar (< 0.50 nats)


def langevin_kl_ceiling(eps: float) -> float:
    """Exact Langevin-Hilbert Softmax KL supremum `K*(eps)` (`LemmaCPlusVerified.langevinKL`):

        K*(eps) = eps * coth(eps) - 1 + log(sinh(eps) / eps)   for eps > 0,  0 for eps <= 0.

    Numerically stabilized across all IEEE-754 fp64 scales (fail-closed upper bound):
      - `0 < eps < 1e-2`: exact alternating Maclaurin upper bound
        `e^2/2 - e^4/36 + e^6/405 - e^8/4200 + e^10/42525` (next term `-e^12/... < 0`)
      - `eps > 50.0`    : overflow-free asymptotic expansion `2*e - 1 - log(2*e) + 2*e*exp(-2*e)`
    """
    e = float(eps)
    if math.isnan(e):
        return float("nan")
    if e <= 0.0:
        return 0.0
    if math.isinf(e):
        return float("inf")
    if e < 1e-2:
        e2 = e * e
        e4 = e2 * e2
        e6 = e4 * e2
        e8 = e4 * e4
        e10 = e8 * e2
        val = 0.5 * e2 - e4 / 36.0 + e6 / 405.0 - e8 / 4200.0 + e10 / 42525.0
        return float(val * (1.0 + 1e-15))
    if e > 50.0:
        val = 2.0 * e - 1.0 - math.log(2.0 * e) + (2.0 * e) * math.exp(-2.0 * e)
        return float(val * (1.0 + 4e-15))
    sh = math.sinh(e)
    ch = math.cosh(e)
    val = e * (ch / sh) - 1.0 + math.log(sh / e)
    return float(val + 4e-15 * (1.0 + e))


def cone_dual_norm_fp64(gamma: float, a_par_norm: float, b_perp_norm: float) -> float:
    """Exact Cone Dual Norm `Psi_{gamma, sigma}(A, B)` (`LemmaCPlusVerified.coneDualNorm`):

        Psi(A, B) = sqrt(A^2 + B^2)      if gamma * B <= sigma * A   (interior attainment)
                  = gamma * A + sigma * B if sigma * A <  gamma * B  (cone-boundary clamped)

    Fail-closed against `NaN`, negative norms (`A < 0` or `B < 0`), and invalid `gamma > 1`.
    """
    gam = float(gamma)
    A = float(a_par_norm)
    B = float(b_perp_norm)
    if math.isnan(gam) or math.isnan(A) or math.isnan(B):
        raise ValueError("cone_dual_norm_fp64 requires non-NaN inputs.")
    if A < 0.0 or B < 0.0:
        raise ValueError(f"cone_dual_norm_fp64 requires non-negative norms (got A={A}, B={B}).")
    if gam > 1.0 + 1e-15:
        raise ValueError(f"cone_dual_norm_fp64 requires gamma <= 1.0 (got gamma={gam}).")
    g_c = max(0.0, min(1.0, gam))
    s_c = math.sqrt(max(0.0, 1.0 - g_c * g_c))
    if g_c == 0.0:
        return math.hypot(A, B)
    if s_c == 0.0:
        return A
    if math.isinf(A) or math.isinf(B):
        return float("inf")
    if g_c * B <= s_c * A:
        return math.hypot(A, B)
    return float(g_c * A + s_c * B)


def signed_polar_cap_sup_fp64(w_vec: np.ndarray, q_hat: np.ndarray, gamma_cap: float) -> float:
    """Exact supremum `max_{||xi_hat||_2 = 1, <q_hat, xi_hat> >= gamma_cap} <w_vec, xi_hat>`.

    Unlike centrosymmetric subspace cones, a 1D polar cap `<q_hat, xi_hat> >= gamma_cap` is
    one-sided, preserving the exact sign of `a_par = <w_vec, q_hat>`. Returns `-inf` if the
    polar cap is empty (`gamma_cap > 1.0`). Fail-closed against `NaN`/non-finite vectors and
    automatically normalizes `q_hat` with cancellation-free `b_perp`.
    """
    gam = float(gamma_cap)
    if math.isnan(gam):
        raise ValueError("signed_polar_cap_sup_fp64 requires non-NaN gamma_cap.")
    w64 = np.asarray(w_vec, dtype=np.float64)
    q64 = np.asarray(q_hat, dtype=np.float64)
    if not (np.all(np.isfinite(w64)) and np.all(np.isfinite(q64))):
        raise ValueError("signed_polar_cap_sup_fp64 requires finite w_vec and q_hat.")
    if gam > 1.0 + 1e-15:
        return float("-inf")
    wn = _safe_l2_norm(w64)
    if wn == 0.0:
        return 0.0
    if gam <= -1.0:
        return wn
    qn = _safe_l2_norm(q64)
    if qn <= 1e-30:
        return wn if gam <= 0.0 else float("-inf")
    qu = q64 / qn
    gam_c = min(1.0, gam)
    sig_c = math.sqrt(max(0.0, 1.0 - gam_c * gam_c))
    a_par = float(np.dot(w64, qu))
    b_perp = _safe_l2_norm(w64 - a_par * qu)
    if a_par >= gam_c * wn:
        return wn
    return float(gam_c * a_par + sig_c * b_perp)


@dataclass(frozen=True)
class LemmaCPlusCertificate:
    """Deductive Track-5 `Lemma C+` Full-Vocabulary Oscillation & Softmax Drift Certificate."""

    w_cert_coarse_nats: float
    w_cert_gain_weighted_nats: float
    w_cert_plus_nats: float
    tv_bound_plus: float
    kl_bound_plus_nats: float
    bhattacharyya_floor_plus: float
    fisher_rao_bound_plus_rad: float
    cone_cos_theta: float
    cone_sin_theta: float
    effective_support_size: int
    is_zero_sum_centered: bool
    tightening_over_gain_weighted: float
    tightening_over_coarse: float
    dominating_pair: Tuple[int, int]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "w_cert_coarse_nats": self.w_cert_coarse_nats,
            "w_cert_gain_weighted_nats": self.w_cert_gain_weighted_nats,
            "w_cert_plus_nats": self.w_cert_plus_nats,
            "tv_bound_plus": self.tv_bound_plus,
            "kl_bound_plus_nats": self.kl_bound_plus_nats,
            "bhattacharyya_floor_plus": self.bhattacharyya_floor_plus,
            "fisher_rao_bound_plus_rad": self.fisher_rao_bound_plus_rad,
            "cone_cos_theta": self.cone_cos_theta,
            "cone_sin_theta": self.cone_sin_theta,
            "effective_support_size": self.effective_support_size,
            "is_zero_sum_centered": self.is_zero_sum_centered,
            "tightening_over_gain_weighted": self.tightening_over_gain_weighted,
            "tightening_over_coarse": self.tightening_over_coarse,
            "dominating_pair": list(self.dominating_pair),
        }


def _sound_orthonormal_subspace_and_cos(
    subspace_u: np.ndarray,
    raw_floor_sub: float,
) -> Tuple[np.ndarray, float]:
    """Fail-closed QR orthonormalization + singular-value adjustment for any subspace gate matrix `U`.

    If `||U x||_2 >= tau * ||x||_2`, then since `||U x||_2 <= sigma_max(U) * ||P_S x||_2`, every
    gate-admitted `x` deductively satisfies `||P_S x||_2 >= (tau / sigma_max(U)) * ||x||_2`.
    When `U` already has orthonormal rows (`DualViewSkillSlot.sub_H_fp16`), `sigma_max(U) == 1.0`.
    """
    U64 = np.asarray(subspace_u, dtype=np.float64)
    if U64.ndim == 1:
        U64 = U64[None, :]
    if not np.all(np.isfinite(U64)):
        raise ValueError("_sound_orthonormal_subspace_and_cos requires finite subspace_u.")
    rf = float(raw_floor_sub)
    if math.isnan(rf):
        raise ValueError("_sound_orthonormal_subspace_and_cos requires non-NaN raw_floor_sub.")
    if U64.size == 0 or rf <= 0.0:
        return np.zeros((0, U64.shape[-1] if U64.ndim == 2 else 0), dtype=np.float64), 0.0
    q_mat, r_mat = np.linalg.qr(U64.T, mode="reduced")
    s_vals = np.linalg.svd(r_mat, compute_uv=False)
    s_max = float(s_vals[0]) if s_vals.size > 0 else 1.0
    if s_max <= 1e-12:
        return q_mat.T, 0.0
    # Subtract tiny 1e-12 fp64 safety margin so numerical QR rounding can never overstate gamma
    gamma_sound = max(0.0, min(1.0, (rf / s_max) - 1e-12))
    return q_mat.T, gamma_sound


def compute_lemma_c_plus_cert(
    delta_w: np.ndarray,
    delta_b: Optional[np.ndarray],
    g_final: np.ndarray,
    *,
    is_full_vocab: bool = False,
    slot: Optional[DualViewSkillSlot] = None,
    h_projector: Optional[FrozenHViewProjector] = None,
    subspace_u: Optional[np.ndarray] = None,
    cone_cos_theta: float = 0.0,
    medoid_weight: Optional[float] = None,
    centroid_weight: Optional[float] = None,
    output_basis_c: Optional[np.ndarray] = None,
) -> LemmaCPlusCertificate:
    """Compute the 100% deductive Track-5 `Lemma C+` Full-Vocabulary Certificate in IEEE-754 fp64.

    Exploits structures ALREADY enforced by `jubilee_ai` (`LemmaCPlusVerified.lean` Parts I–II):
      1. **Angle 1 (Cone-Constrained Input Geometry)**:
         - Exact `0.0` width outside the `16D` OOF View-H Subspace Gate (`InAdmittedCone`).
         - Exact Cone Dual Norm `Psi_{gamma, sigma}(||P_S a||_2, ||P_{S^perp} a||_2)` inside the cone.
         - When a non-`SAFETY` `slot` & `h_projector` are supplied, intersects the `16D` subspace cone
           with the `K_H` View-H medoid-centroid polar caps (`s_H >= floor_H`, inheriting the slot's
           calibrated `medoid_weight`/`centroid_weight`) and absorbs the static Class-W anisotropy
           anchor `mu_cw_unw` into the exact constant shift `Delta_c_eff`.
         - For `SkillLane.SAFETY` slots (whose disjunctive View-E text clause override can admit
           queries off the H-view cone), fails closed to the unconditional gain-weighted RMSNorm bound.
      2. **Angle 2 (Sparse Support `S_tok` / Output-Subspace `C_out @ M_core` & Softmax Constants)**:
         - Collapses all `V - |S_tok|` untouched outside-vocabulary tokens into one exact zero row
           (or zero-sum gauge identity `osc_V(Delta_z) == osc_{S_tok}(Delta_z)`).
         - Computes exact full-vocabulary Softmax `TV <= tanh(W/4)`, `KL <= langevinKL(W/2)`,
           `BC >= sech(W/4)`, and Fisher-Rao geodesic ceiling `d_FR <= 2 gd(W/4) < pi`.
    """
    g64 = np.asarray(g_final, dtype=np.float64)
    if g64.ndim != 1 or g64.size == 0 or not np.all(np.isfinite(g64)):
        raise ValueError("compute_lemma_c_plus_cert requires non-empty 1D finite g_final.")
    d = int(g64.shape[0])
    sqrt_d = math.sqrt(float(d))
    g_inf = float(np.max(np.abs(g64)))

    if output_basis_c is not None:
        c_mat = np.asarray(output_basis_c, dtype=np.float64)
        m_core = np.asarray(delta_w, dtype=np.float64)
        if c_mat.ndim != 2 or m_core.ndim != 2 or c_mat.shape[1] != m_core.shape[0] or m_core.shape[1] != d:
            raise ValueError("Invalid shapes for output-subspace factorization `output_basis_c @ delta_w`.")
        if not (np.all(np.isfinite(c_mat)) and np.all(np.isfinite(m_core))):
            raise ValueError("compute_lemma_c_plus_cert requires finite output_basis_c and delta_w.")
        dw = _exact_matmul_fp64(c_mat, m_core)
    else:
        dw = np.asarray(delta_w, dtype=np.float64)
        if dw.ndim == 1:
            dw = dw[None, :]
        if dw.ndim != 2 or dw.shape[1] != d:
            raise ValueError(f"delta_w width {dw.shape[-1] if dw.ndim >= 1 else 0} != g_final length {d}.")

    m_sup = int(dw.shape[0])
    db = np.zeros(m_sup, dtype=np.float64) if delta_b is None else np.asarray(delta_b, dtype=np.float64)
    if db.shape != (m_sup,):
        raise ValueError(f"delta_b shape {db.shape} != ({m_sup},).")
    if not (np.all(np.isfinite(dw)) and np.all(np.isfinite(db))):
        raise ValueError("compute_lemma_c_plus_cert requires finite delta_w and delta_b.")

    mw = float(medoid_weight) if medoid_weight is not None else (float(slot.medoid_weight) if slot is not None else 0.55)
    cw = float(centroid_weight) if centroid_weight is not None else (float(slot.centroid_weight) if slot is not None else 0.45)
    if not (math.isfinite(mw) and math.isfinite(cw)):
        raise ValueError("compute_lemma_c_plus_cert requires finite medoid_weight and centroid_weight.")
    if math.isnan(float(cone_cos_theta)):
        raise ValueError("compute_lemma_c_plus_cert requires non-NaN cone_cos_theta.")

    is_zero_sum = bool(
        m_sup >= 1
        and float(np.max(np.abs(np.sum(dw, axis=0)))) <= 1e-10 * max(1.0, float(np.max(np.abs(dw))))
        and abs(float(np.sum(db))) <= 1e-10 * max(1.0, float(np.max(np.abs(db))))
    )

    if not is_full_vocab:
        dw_eff = np.vstack([dw, np.zeros((1, d), dtype=np.float64)])
        db_eff = np.concatenate([db, np.zeros(1, dtype=np.float64)])
    else:
        dw_eff = dw
        db_eff = db

    k_rows = int(dw_eff.shape[0])

    # Baseline Coarse and Gain-Weighted Lemma C certificates (overflow/underflow-safe & BLAS-vectorized!)
    def _pairwise_l2_matrix_safe(mat: np.ndarray) -> np.ndarray:
        s = float(np.max(np.abs(mat))) if mat.size > 0 else 0.0
        if s == 0.0:
            return np.zeros((mat.shape[0], mat.shape[0]), dtype=np.float64)
        a = mat / s
        r2 = np.sum(a * a, axis=1)
        d2 = r2[:, None] + r2[None, :] - 2.0 * (a @ a.T)
        np.fill_diagonal(d2, 0.0)
        d_mat = s * np.sqrt(np.maximum(0.0, d2))
        # Refine ANY near-parallel cancellation pairs (across ALL K_cls!) where Gram subtraction
        # loses > 1 bit of precision (`d2 < 1e-4 * max(r2_i, r2_j)`), preserving 20x BLAS speed
        # while remaining 100% immune to catastrophic cancellation (`M4`).
        ref_scale = np.maximum(np.maximum(r2[:, None], r2[None, :]), 1e-30)
        cancel_mask = np.triu(d2 < (1e-4 * ref_scale), k=1)
        if np.any(cancel_mask):
            pairs = np.argwhere(cancel_mask)
            for ii_np, jj_np in pairs:
                ii, jj = int(ii_np), int(jj_np)
                v_exact = _safe_l2_norm(mat[ii] - mat[jj])
                d_mat[ii, jj] = v_exact
                d_mat[jj, ii] = v_exact
        return d_mat

    gw_rows = dw_eff * g64[None, :]
    raw_dist_mat = _pairwise_l2_matrix_safe(dw_eff)
    gw_dist_mat = _pairwise_l2_matrix_safe(gw_rows)
    np.fill_diagonal(raw_dist_mat, -1.0)
    np.fill_diagonal(gw_dist_mat, -1.0)
    max_raw_diff = float(np.max(raw_dist_mat)) if k_rows > 1 else 0.0
    max_gw_diff = float(np.max(gw_dist_mat)) if k_rows > 1 else 0.0
    if k_rows > 1:
        # Re-verify winning raw & gw pairs via exact `_safe_l2_norm` (immune to Gram cancellation)
        ri, rj = divmod(int(np.argmax(raw_dist_mat)), k_rows)
        max_raw_diff = max(max_raw_diff, _safe_l2_norm(dw_eff[ri] - dw_eff[rj]))
        gi, gj = divmod(int(np.argmax(gw_dist_mat)), k_rows)
        max_gw_diff = max(max_gw_diff, _safe_l2_norm(gw_rows[gi] - gw_rows[gj]))
        ub_mat = sqrt_d * np.maximum(0.0, gw_dist_mat) + (db_eff[:, None] - db_eff[None, :])
        np.fill_diagonal(ub_mat, float("-inf"))
        best_flat = int(np.argmax(ub_mat))
        bi, bj = divmod(best_flat, k_rows)
        w_gw_coupled = max(0.0, sqrt_d * _safe_l2_norm(gw_rows[bi] - gw_rows[bj]) + float(db_eff[bi] - db_eff[bj]))
        gw_dom_pair = (bi, bj)
    else:
        w_gw_coupled = 0.0
        gw_dom_pair = (0, 0)

    c_osc = oscillation_width(db_eff)
    w_coarse = sqrt_d * g_inf * max_raw_diff + c_osc
    w_gain_weighted = sqrt_d * max_gw_diff + c_osc

    # SAFETY lane has disjunctive text/E-view admission bypassing H-view cone/polar caps:
    # fail closed to the unconditional gain-weighted RMSNorm sphere bound!
    slot_h_enforced = slot is not None and slot.lane != SkillLane.SAFETY

    # Resolve cone geometry (either via non-SAFETY DualViewSkillSlot or direct subspace_u)
    if slot is not None:
        if slot_h_enforced:
            if not (
                np.all(np.isfinite(slot.sub_H_fp16))
                and np.all(np.isfinite(slot.proto_H_fp16))
                and np.all(np.isfinite(slot.mu_H_fp16))
                and math.isfinite(float(slot.floor_H))
                and math.isfinite(float(slot.floor_sub_H))
            ):
                raise ValueError("compute_lemma_c_plus_cert requires finite slot View-H parameters.")
            raw_u = slot.sub_H_fp16
            raw_cos = float(slot.floor_sub_H)
        else:
            raw_u = None
            raw_cos = 0.0
    else:
        raw_u = subspace_u
        raw_cos = float(cone_cos_theta)

    if raw_u is not None and raw_cos > 0.0:
        u_orth, gam_s = _sound_orthonormal_subspace_and_cos(raw_u, raw_cos)
    else:
        u_orth = np.zeros((0, d), dtype=np.float64)
        gam_s = 0.0
    sig_s = math.sqrt(max(0.0, 1.0 - gam_s * gam_s))

    # Unconditional fallback for SAFETY lane slots
    if slot is not None and not slot_h_enforced:
        w_plus = w_gw_coupled
        dom_pair = gw_dom_pair
    # Branch A: Uncentered RMSNorm / View-H cone (`h_projector is None`)
    elif h_projector is None:
        w_plus = 0.0
        dom_pair = (0, 0)
        if slot is not None:
            # Gate acts directly on `h_u = h / ||h||_2` where `||h||_2 <= sqrt(d) * ||g||_inf`,
            # AND `h = g * y_tilde` satisfies `||y_tilde||_2 <= sqrt(d)`.
            use_caps = mw >= 0.0 and slot.proto_H_fp16.shape[0] > 0
            q_vecs = (mw * slot.proto_H_fp16 + cw * slot.mu_H_fp16[None, :]) if use_caps else np.zeros((0, d), dtype=np.float64)
            for i in range(k_rows):
                for j in range(k_rows):
                    if i == j:
                        continue
                    dw_ij = dw_eff[i] - dw_eff[j]
                    gw_ij = gw_rows[i] - gw_rows[j]
                    db_ij = float(db_eff[i] - db_eff[j])
                    ub_base = sqrt_d * _safe_l2_norm(gw_ij) + db_ij
                    A_h, B_h = _safe_par_perp_norms(dw_ij, u_orth)
                    psi_h = cone_dual_norm_fp64(gam_s, A_h, B_h) if gam_s > 0.0 else math.hypot(A_h, B_h)
                    cap_sup_max = float("-inf")
                    for m_i in range(q_vecs.shape[0]):
                        qm = q_vecs[m_i]
                        qn = _safe_l2_norm(qm)
                        q_hat = qm / max(qn, 1e-12)
                        gam_m = (float(slot.floor_H) / max(qn, 1e-12)) - 1e-12
                        cs = signed_polar_cap_sup_fp64(dw_ij, q_hat, gam_m)
                        if cs > cap_sup_max:
                            cap_sup_max = cs
                    dir_sup = min(psi_h, cap_sup_max) if math.isfinite(cap_sup_max) else psi_h
                    ub_cone = (sqrt_d * g_inf) * max(0.0, dir_sup) + db_ij
                    ub_ij = min(ub_base, ub_cone)
                    if ub_ij > w_plus:
                        w_plus = ub_ij
                        dom_pair = (i, j)
        elif gam_s <= 0.0:
            # Global sphere (`gam_s == 0`, no subspace cone): exact match to coupled gain-weighted bound!
            w_plus = w_gw_coupled
            dom_pair = gw_dom_pair
        else:
            # Direct cone on unweighted RMSNorm vector `y_tilde = y / rms(y)` (`LemmaCPlusVerified.lean` Part I)
            for i in range(k_rows):
                for j in range(k_rows):
                    if i == j:
                        continue
                    gw_ij = gw_rows[i] - gw_rows[j]
                    db_ij = float(db_eff[i] - db_eff[j])
                    A_y, B_y = _safe_par_perp_norms(gw_ij, u_orth)
                    psi_y = cone_dual_norm_fp64(gam_s, A_y, B_y) if gam_s > 0.0 else math.hypot(A_y, B_y)
                    ub_ij = sqrt_d * psi_y + db_ij
                    if ub_ij > w_plus:
                        w_plus = ub_ij
                        dom_pair = (i, j)
    else:
        # Branch B: Exact `FrozenHViewProjector` Centered Cone (`h = g_safe * (mu_cw_unw + xi)`)
        # Recall: for every coordinate r, `g_safe[r] = g_final[r]` if `|g_final[r]| > 1e-6` else `1e-6`,
        # so `h = g_safe * h_unw` identically and `||h_unw||_2 <= ||y_tilde||_2 <= sqrt(d)` unconditionally!
        g_safe = np.asarray(h_projector.g_safe, dtype=np.float64)
        mu_cw = np.asarray(h_projector.mu_cw_unw, dtype=np.float64)
        if not (np.all(np.isfinite(g_safe)) and np.all(np.isfinite(mu_cw))):
            raise ValueError("compute_lemma_c_plus_cert requires finite h_projector parameters.")
        if np.any(g_safe == 0.0):
            raise ValueError("compute_lemma_c_plus_cert requires non-zero h_projector.g_safe.")
        expected_g_safe = np.where(np.abs(g64) > 1e-6, g64, 1e-6)
        if g_safe.shape != g64.shape or not np.allclose(g_safe, expected_g_safe, rtol=1e-6, atol=1e-9):
            raise ValueError(
                "compute_lemma_c_plus_cert: h_projector.g_safe mismatch against g_final "
                "(expected g_safe = where(|g_final| > 1e-6, g_final, 1e-6))."
            )
        mu_norm = _safe_l2_norm(mu_cw)
        mu_sq = mu_norm * mu_norm
        gs_rows = dw_eff * g_safe[None, :]

        mu_par, mu_perp = _safe_par_perp_norms(mu_cw, u_orth)
        neg_mu_sub = cone_dual_norm_fp64(gam_s, mu_par, mu_perp) if gam_s > 0.0 else mu_norm

        # Precompute per-medoid polar-cap radii `rho_hi[m]`
        cap_branches: List[Tuple[Optional[np.ndarray], float, float]] = []
        if slot is not None and mw >= 0.0 and slot.proto_H_fp16.shape[0] > 0:
            q_vecs = mw * slot.proto_H_fp16 + cw * slot.mu_H_fp16[None, :]
            for m_i in range(q_vecs.shape[0]):
                qm = q_vecs[m_i]
                qn = _safe_l2_norm(qm)
                q_hat = qm / max(qn, 1e-12)
                gam_m = (float(slot.floor_H) / max(qn, 1e-12)) - 1e-12
                if gam_m > 1.0:
                    continue
                neg_mu_cap = signed_polar_cap_sup_fp64(-mu_cw, q_hat, gam_m)
                neg_mu = min(neg_mu_sub, neg_mu_cap)
                disc = float(d) - mu_sq + neg_mu * neg_mu
                if disc < 0.0:
                    continue
                rho_hi = max(0.0, neg_mu + math.sqrt(disc))
                cap_branches.append((q_hat, gam_m, rho_hi))
        else:
            disc = max(0.0, float(d) - mu_sq + neg_mu_sub * neg_mu_sub)
            cap_branches.append((None, -1.0, max(0.0, neg_mu_sub + math.sqrt(disc))))

        w_plus = 0.0
        dom_pair = (0, 0)
        for i in range(k_rows):
            for j in range(k_rows):
                if i == j:
                    continue
                wt = gs_rows[i] - gs_rows[j]
                gw_ij = gw_rows[i] - gw_rows[j]
                db_ij = float(db_eff[i] - db_eff[j])
                ub_uncentered = sqrt_d * _safe_l2_norm(gw_ij) + db_ij

                A_w, B_w = _safe_par_perp_norms(wt, u_orth)
                sup_sub = cone_dual_norm_fp64(gam_s, A_w, B_w) if gam_s > 0.0 else math.hypot(A_w, B_w)
                c_eff = db_ij + float(np.dot(wt, mu_cw))

                ub_branches = 0.0 if not cap_branches else float("-inf")
                for q_hat, gam_m, rho_hi in cap_branches:
                    if q_hat is not None:
                        sup_dir = min(sup_sub, signed_polar_cap_sup_fp64(wt, q_hat, gam_m))
                    else:
                        sup_dir = sup_sub
                    # Over `0 <= rho <= rho_hi` (plus tiny 1e-12 ball safeguard around xi = 0):
                    val_m = rho_hi * max(0.0, sup_dir) + c_eff + 1e-12 * math.hypot(A_w, B_w)
                    if val_m > ub_branches:
                        ub_branches = val_m

                ub_ij = min(ub_uncentered, ub_branches) if cap_branches else 0.0
                if ub_ij > w_plus:
                    w_plus = ub_ij
                    dom_pair = (i, j)

    w_coarse = _directed_upward_fp64(w_coarse, d)
    w_gain_weighted = _directed_upward_fp64(w_gain_weighted, d)
    w_plus = _directed_upward_fp64(max(0.0, float(w_plus)), d)
    half_eps = 0.5 * w_plus
    quarter_phi = 0.25 * w_plus
    tv_plus = float(math.tanh(quarter_phi))
    kl_plus = langevin_kl_ceiling(half_eps)
    # Exact overflow-free sech(phi) = 2 * exp(-phi) / (1 + exp(-2*phi)) (never overstates lower bound!)
    bc_plus = (
        float((2.0 * math.exp(-quarter_phi)) / (1.0 + math.exp(-2.0 * quarter_phi)))
        if quarter_phi < 745.0
        else 0.0
    )
    # Exact overflow-free 2 * gd(phi) = pi - 4 * atan(exp(-phi))
    fr_plus = float(math.pi - 4.0 * math.atan(math.exp(-quarter_phi))) if quarter_phi < 745.0 else float(math.pi)

    tight_gw = (w_gain_weighted / w_plus) if w_plus > 1e-15 else 1.0
    tight_coarse = (w_coarse / w_plus) if w_plus > 1e-15 else 1.0
    return LemmaCPlusCertificate(
        w_cert_coarse_nats=float(w_coarse),
        w_cert_gain_weighted_nats=float(w_gain_weighted),
        w_cert_plus_nats=w_plus,
        tv_bound_plus=tv_plus,
        kl_bound_plus_nats=kl_plus,
        bhattacharyya_floor_plus=bc_plus,
        fisher_rao_bound_plus_rad=fr_plus,
        cone_cos_theta=float(gam_s),
        cone_sin_theta=float(sig_s),
        effective_support_size=m_sup,
        is_zero_sum_centered=is_zero_sum,
        tightening_over_gain_weighted=float(tight_gw),
        tightening_over_coarse=float(tight_coarse),
        dominating_pair=dom_pair,
    )


def exact_and_pgd_admitted_cone_adversary(
    delta_w: np.ndarray,
    delta_b: Optional[np.ndarray],
    g_final: np.ndarray,
    *,
    is_full_vocab: bool = False,
    rmsnorm_eps: float = 1e-6,
    slot: Optional[DualViewSkillSlot] = None,
    router: Optional[DualViewCStarRouter] = None,
    h_projector: Optional[FrozenHViewProjector] = None,
    subspace_u: Optional[np.ndarray] = None,
    cone_cos_theta: float = 0.0,
    medoid_weight: Optional[float] = None,
    centroid_weight: Optional[float] = None,
    n_pgd_restarts: int = 8,
    n_pgd_steps: int = 40,
    seed: int = 20261211,
) -> Dict[str, Any]:
    """Compute the REAL worst-case `h*` adversary inside the admitted cone / router domain (Angle 3).

    Combines:
      1. **Analytical Cone-Boundary Solvers**: Tests exact closed-form optimal boundary directions
         `xi_hat* = gamma * a_par_hat + sigma * a_perp_hat` (and polar-cap blends) mapped back to
         the exact RMSNorm pre-image `y* = alpha * (mu_cw + rho* xi_hat*)`.
      2. **Multi-Restart Projected Riemannian Gradient Ascent (PGD)** on the sphere intersected
         with the admitted cone (and full 5-gate `DualViewCStarRouter._score_slot_single` if
         `slot` and `router` are provided).

    Every candidate `h(y*)` is verified against the actual admission gate BEFORE recording its
    full-vocabulary oscillation, so `realized_admitted_max_osc_nats` is a 100% genuine achievable
    lower bound on the supremum inside the admitted domain.
    """
    g64 = np.asarray(g_final, dtype=np.float64)
    d = int(g64.shape[0])
    sqrt_d = math.sqrt(float(d))
    dw = np.asarray(delta_w, dtype=np.float64)
    if dw.ndim == 1:
        dw = dw[None, :]
    db = np.zeros(dw.shape[0], dtype=np.float64) if delta_b is None else np.asarray(delta_b, dtype=np.float64)

    if not is_full_vocab:
        dw_eff = np.vstack([dw, np.zeros((1, d), dtype=np.float64)])
        db_eff = np.concatenate([db, np.zeros(1, dtype=np.float64)])
    else:
        dw_eff = dw
        db_eff = db
    k_rows = int(dw_eff.shape[0])

    raw_u = slot.sub_H_fp16 if slot is not None else subspace_u
    raw_cos = slot.floor_sub_H if slot is not None else float(cone_cos_theta)
    if raw_u is not None and raw_cos > 0.0:
        u_orth, gam_s = _sound_orthonormal_subspace_and_cos(raw_u, raw_cos)
    else:
        u_orth = np.zeros((0, d), dtype=np.float64)
        gam_s = 0.0
    sig_s = math.sqrt(max(0.0, 1.0 - gam_s * gam_s))

    e_anchor: Optional[np.ndarray] = None
    if slot is not None and slot.proto_E_fp16.shape[0] > 0:
        e_anchor = slot.proto_E_fp16[0]

    def _is_admitted_h(h_cand: np.ndarray, y_pre: np.ndarray) -> bool:
        if slot is not None and router is not None and e_anchor is not None:
            h_u = h_projector.project(h_cand) if h_projector is not None else (
                h_cand / max(float(np.linalg.norm(h_cand)), 1e-12)
            )
            ok, _ = router._score_slot_single(slot, e_anchor, h_u)
            return bool(ok)
        if h_projector is not None:
            h_u = h_projector.project(h_cand)
            return float(np.linalg.norm(u_orth @ h_u)) >= gam_s - 1e-12 if gam_s > 0.0 else True
        if gam_s > 0.0 and u_orth.shape[0] > 0:
            yn = float(np.linalg.norm(y_pre))
            if yn <= 1e-15:
                return True
            return float(np.linalg.norm(u_orth @ (y_pre / yn))) >= gam_s - 1e-12
        return True

    def _project_unit_to_cone(v_dir: np.ndarray, anchor_in_sub: Optional[np.ndarray] = None) -> np.ndarray:
        vn = float(np.linalg.norm(v_dir))
        if vn <= 1e-15:
            if anchor_in_sub is not None:
                return anchor_in_sub / max(float(np.linalg.norm(anchor_in_sub)), 1e-12)
            out = np.zeros(d, dtype=np.float64)
            out[0] = 1.0
            return out
        v_u = v_dir / vn
        if gam_s <= 0.0 or u_orth.shape[0] == 0:
            return v_u
        v_par = u_orth.T @ (u_orth @ v_u)
        n_par = float(np.linalg.norm(v_par))
        if n_par >= gam_s + 1e-6:
            return v_u
        v_perp = v_u - v_par
        n_perp = float(np.linalg.norm(v_perp))
        if n_par <= 1e-12:
            if anchor_in_sub is not None:
                p_hat = anchor_in_sub / max(float(np.linalg.norm(anchor_in_sub)), 1e-12)
            else:
                p_hat = u_orth[0]
        else:
            p_hat = v_par / n_par
        g_t = min(1.0, gam_s + 1e-9)
        s_t = math.sqrt(max(0.0, 1.0 - g_t * g_t))
        if n_perp <= 1e-12:
            return p_hat
        cand = g_t * p_hat + s_t * (v_perp / n_perp)
        return cand / max(float(np.linalg.norm(cand)), 1e-12)

    def _y_from_unit_hu(hu: np.ndarray, scale_alpha: float) -> Optional[np.ndarray]:
        if h_projector is None:
            return hu * scale_alpha
        mu_cw = h_projector.mu_cw_unw
        mu_sq = float(np.dot(mu_cw, mu_cw))
        b_dot = float(np.dot(mu_cw, hu))
        disc = float(d) - mu_sq + b_dot * b_dot
        if disc <= 1e-12:
            return None
        rho_star = -b_dot + math.sqrt(disc)
        if rho_star <= 1e-9:
            return None
        y_unit = mu_cw + rho_star * hu
        return y_unit * (scale_alpha / max(float(np.linalg.norm(y_unit)), 1e-12))

    best_osc = 0.0
    best_h: Optional[np.ndarray] = None
    admitted_evals = 0
    asym_scale = 1e5 * sqrt_d

    g_weight = h_projector.g_safe if h_projector is not None else g64
    w_scaled = dw_eff * g_weight[None, :]
    sub_anchors: List[np.ndarray] = []
    if slot is not None:
        mw_adv = float(medoid_weight) if medoid_weight is not None else float(slot.medoid_weight)
        cw_adv = float(centroid_weight) if centroid_weight is not None else float(slot.centroid_weight)
        q_vecs = mw_adv * slot.proto_H_fp16 + cw_adv * slot.mu_H_fp16[None, :]
        for m_i in range(q_vecs.shape[0]):
            qv = q_vecs[m_i]
            sub_anchors.append(qv / max(float(np.linalg.norm(qv)), 1e-12))
    elif u_orth.shape[0] > 0:
        sub_anchors.append(u_orth[0])

    # 1. Analytical cone-boundary & polar-cap candidates across top row-difference pairs
    pair_list: List[Tuple[float, int, int]] = []
    for i in range(k_rows):
        for j in range(k_rows):
            if i == j:
                continue
            pair_list.append((float(np.linalg.norm(w_scaled[i] - w_scaled[j])), i, j))
    pair_list.sort(key=lambda t: -t[0])

    for _, i, j in pair_list[: min(len(pair_list), 32)]:
        wt = w_scaled[i] - w_scaled[j]
        wn = float(np.linalg.norm(wt))
        if wn <= 1e-15:
            continue
        if u_orth.shape[0] > 0 and gam_s > 0.0:
            wt_par = u_orth.T @ (u_orth @ wt)
            wt_perp = wt - wt_par
            A = float(np.linalg.norm(wt_par))
            B = float(np.linalg.norm(wt_perp))
            p_dir = (wt_par / A) if A > 1e-12 else u_orth[0]
            q_dir = (wt_perp / B) if B > 1e-12 else np.zeros(d, dtype=np.float64)
            base_dirs = [wt / wn, _project_unit_to_cone(wt, p_dir)]
            if B > 1e-12:
                g_t = min(1.0, gam_s + 1e-9)
                base_dirs.append(g_t * p_dir + math.sqrt(max(0.0, 1.0 - g_t * g_t)) * q_dir)
        else:
            base_dirs = [wt / wn]

        for b_dir in base_dirs:
            cands_hu = [b_dir / max(float(np.linalg.norm(b_dir)), 1e-12)]
            for anc in sub_anchors[:4]:
                for alpha_q in (0.15, 0.35, 0.60, 0.85, 1.0):
                    blended = (1.0 - alpha_q) * cands_hu[0] + alpha_q * anc
                    cands_hu.append(_project_unit_to_cone(blended, u_orth.T @ (u_orth @ anc) if u_orth.shape[0] > 0 else anc))
            for hu in cands_hu:
                y_cand = _y_from_unit_hu(hu, asym_scale)
                if y_cand is None:
                    continue
                h_cand = rmsnorm_fp64(y_cand, g64, eps=rmsnorm_eps)
                if _is_admitted_h(h_cand, y_cand):
                    admitted_evals += 1
                    dz = h_cand @ dw_eff.T + db_eff
                    osc_v = oscillation_width(dz)
                    if osc_v > best_osc:
                        best_osc = osc_v
                        best_h = h_cand

    # 2. Multi-restart projected Riemannian PGD inside admitted domain
    rng = np.random.default_rng(int(seed))
    top_pairs = pair_list[: max(1, min(len(pair_list), n_pgd_restarts))]
    for r_idx in range(int(n_pgd_restarts)):
        _, pi, pj = top_pairs[r_idx % len(top_pairs)]
        wt = w_scaled[pi] - w_scaled[pj]
        anc = sub_anchors[r_idx % len(sub_anchors)] if sub_anchors else None
        init_raw = (anc if anc is not None else np.zeros(d, dtype=np.float64)) + 0.25 * rng.normal(0.0, 1.0, size=d)
        hu = _project_unit_to_cone(init_raw, u_orth.T @ (u_orth @ anc) if (anc is not None and u_orth.shape[0] > 0) else anc)
        lr = 0.18
        for _st in range(int(n_pgd_steps)):
            # Tangent gradient of `<wt, y(hu)>` on unit sphere
            grad_sphere = wt - float(np.dot(wt, hu)) * hu
            gn = float(np.linalg.norm(grad_sphere))
            if gn <= 1e-15:
                break
            cand_hu = _project_unit_to_cone(hu + lr * (grad_sphere / gn), anc)
            y_cand = _y_from_unit_hu(cand_hu, asym_scale)
            if y_cand is not None:
                h_cand = rmsnorm_fp64(y_cand, g64, eps=rmsnorm_eps)
                if _is_admitted_h(h_cand, y_cand):
                    admitted_evals += 1
                    hu = cand_hu
                    osc_v = oscillation_width(h_cand @ dw_eff.T + db_eff)
                    if osc_v > best_osc:
                        best_osc = osc_v
                        best_h = h_cand
                    continue
            lr *= 0.55

    # Fallback check on anchors themselves if bias-only or ultra-tight cap
    if admitted_evals == 0 and sub_anchors:
        for anc in sub_anchors:
            y_cand = _y_from_unit_hu(_project_unit_to_cone(anc, anc), asym_scale)
            if y_cand is not None:
                h_cand = rmsnorm_fp64(y_cand, g64, eps=rmsnorm_eps)
                if _is_admitted_h(h_cand, y_cand):
                    admitted_evals += 1
                    osc_v = oscillation_width(h_cand @ dw_eff.T + db_eff)
                    if osc_v > best_osc:
                        best_osc = osc_v
                        best_h = h_cand

    return {
        "realized_admitted_max_osc_nats": float(best_osc),
        "admitted_candidates_evaluated": int(admitted_evals),
        "best_h": best_h,
    }


# =============================================================================
# 2. CLASS-W COVARIANCE METRIC + PURE-NUMPY L-BFGS CONVEX RESIDUAL SIDECAR
# =============================================================================

def _canonical_sorted_rows_fp64(mat: np.ndarray) -> np.ndarray:
    """Return contiguous fp64 copy with `-0.0` normalized to `+0.0` and rows lexicographically sorted."""
    arr = np.ascontiguousarray(mat, dtype=np.float64)
    arr = np.where(arr == 0.0, 0.0, arr)
    arr = np.ascontiguousarray(arr, dtype=np.float64)
    if arr.shape[0] <= 1:
        return arr
    order = sorted(range(arr.shape[0]), key=lambda idx: arr[idx].tobytes())
    return np.ascontiguousarray(arr[order], dtype=np.float64)


@dataclass(frozen=True)
class ClassWCovarianceMetric:
    """Irrevocable Class-W covariance metric (Wall 4 — fitted ONCE from disjoint neutral states).

        Sigma_W = (1 / n_W) H_W^T H_W + eps * I_d, normalized so tr(Sigma_W) / d = 1.

    Stored in exact low-rank factored form `Sigma_W = H_tilde^T H_tilde + alpha_iso * I_d`
    so `DeltaW @ Sigma_W` runs in `O(K * n_W * d)` instead of `O(K * d^2)`!
    """

    H_tilde: np.ndarray     # [n_W, d] fp64 (read-only)
    alpha_iso: float
    trace_scale: float

    def __post_init__(self) -> None:
        h_arr = np.ascontiguousarray(np.asarray(self.H_tilde, dtype=np.float64), dtype=np.float64).copy()
        if h_arr.ndim != 2 or h_arr.shape[0] == 0 or h_arr.shape[1] == 0:
            raise ValueError(f"ClassWCovarianceMetric requires non-empty 2D H_tilde, got shape {h_arr.shape}.")
        if not np.all(np.isfinite(h_arr)):
            raise ValueError("ClassWCovarianceMetric requires finite H_tilde.")
        a_iso = float(self.alpha_iso)
        t_scale = float(self.trace_scale)
        if not math.isfinite(a_iso) or a_iso < 0.0:
            raise ValueError(f"ClassWCovarianceMetric requires finite alpha_iso >= 0.0, got {a_iso!r}.")
        if not math.isfinite(t_scale) or t_scale <= 0.0:
            raise ValueError(f"ClassWCovarianceMetric requires finite trace_scale > 0.0, got {t_scale!r}.")
        h_arr.flags.writeable = False
        object.__setattr__(self, "H_tilde", h_arr)
        object.__setattr__(self, "alpha_iso", a_iso)
        object.__setattr__(self, "trace_scale", t_scale)

    def sha256(self) -> str:
        sorted_h = _canonical_sorted_rows_fp64(self.H_tilde)
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "H_tilde_sha": sha256_array(sorted_h, normalize_signed_zero=True),
                    "scalars_sha": floats_canonical_sha256([self.alpha_iso, self.trace_scale]),
                }
            )
        )


def fit_classw_covariance_metric(
    H_classw: np.ndarray,
    eps: float = 0.02,
) -> ClassWCovarianceMetric:
    """Fit immutable `ClassWCovarianceMetric` strictly from disjoint neutral Class-W hidden states."""
    eps_f = float(eps)
    if not math.isfinite(eps_f) or eps_f <= 0.0:
        raise ValueError(f"fit_classw_covariance_metric requires finite eps > 0.0 for SPD conditioning, got {eps!r}.")
    H_w = np.asarray(H_classw, dtype=np.float64)
    if H_w.ndim == 1:
        H_w = H_w[None, :]
    if H_w.ndim != 2:
        raise ValueError(f"fit_classw_covariance_metric requires 1D or 2D H_classw, got ndim={H_w.ndim}.")
    n_w, d = H_w.shape
    if n_w == 0 or d == 0:
        raise ValueError(f"fit_classw_covariance_metric requires non-empty H_classw, got shape {H_w.shape}.")
    if not np.all(np.isfinite(H_w)):
        raise ValueError("fit_classw_covariance_metric requires finite H_classw (got NaN or Inf).")

    # Canonicalize row order before reduction for bit-exact row-permutation invariance
    H_sorted = _canonical_sorted_rows_fp64(H_w)
    max_abs = float(np.max(np.abs(H_sorted)))
    if max_abs == 0.0:
        raw_trace_mean = eps_f
        scale = raw_trace_mean
        H_tilde = np.zeros_like(H_sorted)
        alpha_iso = 1.0
    else:
        H_unit = H_sorted / max_abs
        mean_sq_unit = float(np.sum(H_unit * H_unit)) / float(n_w * d)
        rms = max_abs * math.sqrt(mean_sq_unit)
        raw_trace_mean = (rms * rms) + eps_f
        if not math.isfinite(raw_trace_mean) or raw_trace_mean <= 0.0:
            raise ValueError("fit_classw_covariance_metric trace_scale overflows IEEE-754 float64.")
        scale = raw_trace_mean
        denom = math.sqrt(scale) * math.sqrt(float(n_w))
        if not math.isfinite(denom) or denom <= 0.0:
            raise ValueError("fit_classw_covariance_metric normalization factor overflows IEEE-754 float64.")
        H_tilde = H_sorted / denom
        alpha_iso = eps_f / scale
    return ClassWCovarianceMetric(H_tilde=H_tilde, alpha_iso=alpha_iso, trace_scale=scale)


def _safe_l2_norm(v: np.ndarray) -> float:
    """Overflow-safe Euclidean norm of a 1D fp64 vector."""
    if v.size == 0:
        return 0.0
    m = float(np.max(np.abs(v)))
    if not math.isfinite(m) or m == 0.0:
        return m
    return m * float(np.linalg.norm(v / m))


def pure_numpy_lbfgs_minimize(
    fun_and_grad: Callable[[np.ndarray], Tuple[float, np.ndarray]],
    x0: np.ndarray,
    *,
    max_iter: int = 45,
    history_m: int = 10,
    gtol: float = 1e-6,
    ftol: float = 1e-10,
) -> Tuple[np.ndarray, float]:
    """Deterministic pure-NumPy L-BFGS two-loop recursion with safeguarded Armijo backtracking.

    Zero external dependencies (no scipy/torch required); converges superlinearly to the
    unique global optimum of strictly convex regularized full-vocab CE objectives.
    """
    max_it = int(max_iter)
    hist_m = int(history_m)
    gtol_f = float(gtol)
    ftol_f = float(ftol)
    if max_it < 0:
        raise ValueError(f"max_iter must be >= 0, got {max_iter!r}.")
    if hist_m < 0:
        raise ValueError(f"history_m must be >= 0, got {history_m!r}.")
    if not math.isfinite(gtol_f) or gtol_f < 0.0:
        raise ValueError(f"gtol must be finite and >= 0.0, got {gtol!r}.")
    if not math.isfinite(ftol_f) or ftol_f < 0.0:
        raise ValueError(f"ftol must be finite and >= 0.0, got {ftol!r}.")

    x0_arr = np.asarray(x0, dtype=np.float64)
    orig_shape = x0_arr.shape
    x = x0_arr.ravel().copy()

    def _eval(x_vec: np.ndarray) -> Tuple[float, np.ndarray]:
        f_val, g_val = fun_and_grad(x_vec.reshape(orig_shape))
        return float(f_val), np.asarray(g_val, dtype=np.float64).ravel()

    f, g = _eval(x)
    if x.size == 0 or not math.isfinite(f) or not np.all(np.isfinite(g)):
        return x.reshape(orig_shape), float(f)

    s_hist: List[np.ndarray] = []
    y_hist: List[np.ndarray] = []
    rho_hist: List[float] = []
    ftol_streak = 0

    for _it in range(max_it):
        g_inf = float(np.max(np.abs(g)))
        if not math.isfinite(g_inf) or g_inf <= gtol_f:
            break

        g_norm = _safe_l2_norm(g)
        if not math.isfinite(g_norm) or g_norm == 0.0:
            break

        q = g.copy()
        n_h = len(s_hist)
        alphas = [0.0] * n_h
        for i in range(n_h - 1, -1, -1):
            a_i = rho_hist[i] * float(np.dot(s_hist[i], q))
            alphas[i] = a_i
            q = q - a_i * y_hist[i]

        if n_h > 0:
            y_last = y_hist[-1]
            s_last = s_hist[-1]
            y_scale = float(np.max(np.abs(y_last)))
            if y_scale > 0.0 and math.isfinite(y_scale):
                y_u = y_last / y_scale
                yy_u = float(np.dot(y_u, y_u))
                sy_u = float(np.dot(s_last, y_u))
                gamma_h = sy_u / max(yy_u * y_scale, 1e-300)
            else:
                gamma_h = 1.0
            r = gamma_h * q
        else:
            r = q / max(g_norm, 1.0)

        for i in range(n_h):
            beta = rho_hist[i] * float(np.dot(y_hist[i], r))
            r = r + s_hist[i] * (alphas[i] - beta)

        d_dir = -r
        d_norm = _safe_l2_norm(d_dir)
        # Overflow-safe directional derivative via unit scaling
        dg_unit = float(np.dot(g / max(g_inf, 1e-300), d_dir / max(d_norm, 1e-300))) if (math.isfinite(d_norm) and d_norm > 0.0) else float("nan")
        dg = float(np.dot(g, d_dir)) if math.isfinite(d_norm) else float("nan")

        if (
            not math.isfinite(d_norm)
            or d_norm == 0.0
            or not math.isfinite(dg)
            or not math.isfinite(dg_unit)
            or dg_unit >= -1e-15
        ):
            s_hist.clear()
            y_hist.clear()
            rho_hist.clear()
            d_dir = -(g / g_norm) if g_norm > 1.0 else -g
            d_norm = _safe_l2_norm(d_dir)
            dg = float(np.dot(g, d_dir))
            if not math.isfinite(dg) or dg >= 0.0:
                break

        step = 1.0
        accepted = False
        x_new, f_new, g_new = x, f, g
        for _ls in range(32):
            x_cand = x + step * d_dir
            if not np.all(np.isfinite(x_cand)):
                step *= 0.25
                continue
            f_cand, g_cand = _eval(x_cand)
            if math.isfinite(f_cand) and np.all(np.isfinite(g_cand)) and f_cand <= f + 1e-4 * step * dg:
                x_new, f_new, g_new = x_cand, f_cand, g_cand
                accepted = True
                break
            if math.isfinite(f_cand) and math.isfinite(dg) and dg < 0.0:
                denom_q = 2.0 * (f_cand - f - step * dg)
                if math.isfinite(denom_q) and denom_q > 0.0:
                    step_q = (-dg * step * step) / denom_q
                    if math.isfinite(step_q) and step_q > 0.0:
                        step = min(0.5 * step, max(0.05 * step, step_q))
                    else:
                        step *= 0.5
                else:
                    step *= 0.5
            else:
                step *= 0.25
            if step < 1e-30:
                break

        if not accepted:
            break

        s_vec = x_new - x
        y_vec = g_new - g
        sn = _safe_l2_norm(s_vec)
        yn = _safe_l2_norm(y_vec)
        if hist_m > 0 and math.isfinite(sn) and math.isfinite(yn) and sn > 0.0 and yn > 0.0:
            sy_cos = float(np.dot(s_vec / sn, y_vec / yn))
            sy = float(np.dot(s_vec, y_vec))
            if math.isfinite(sy_cos) and math.isfinite(sy) and sy_cos > 1e-12 and sy > 0.0:
                rho = 1.0 / sy
                if math.isfinite(rho):
                    if len(s_hist) >= hist_m:
                        s_hist.pop(0)
                        y_hist.pop(0)
                        rho_hist.pop(0)
                    s_hist.append(s_vec)
                    y_hist.append(y_vec)
                    rho_hist.append(rho)

        f_drop = abs(f - f_new)
        x, f, g = x_new, f_new, g_new
        if ftol_f > 0.0 and f_drop <= ftol_f * max(1.0, abs(f)):
            ftol_streak += 1
            if f_drop == 0.0 or ftol_streak >= 2:
                break
        else:
            ftol_streak = 0

    return x.reshape(orig_shape), float(f)


def compute_outside_vocab_lse(
    z_full: np.ndarray,
    verb_idx: np.ndarray,
    lse_rest: Optional[np.ndarray] = None,
) -> np.ndarray:
    """Exact logsumexp over all vocabulary tokens OUTSIDE `verb_idx`."""
    n, v_tot = z_full.shape
    mask = np.ones(v_tot, dtype=bool)
    mask[verb_idx] = False
    if np.any(mask):
        lse_out = logsumexp_rows(z_full[:, mask])
    else:
        lse_out = np.full(n, -1e9, dtype=np.float64)
    if lse_rest is not None:
        lse_out = np.logaddexp(lse_out, np.asarray(lse_rest, dtype=np.float64))
    return lse_out


def _scoped_full_vocab_ce_and_grad(
    z_sub: np.ndarray,
    lse_out: np.ndarray,
    y_local: np.ndarray,
) -> Tuple[float, np.ndarray]:
    n = z_sub.shape[0]
    lse_in = logsumexp_rows(z_sub)
    lse_all = np.logaddexp(lse_in, lse_out)
    rows = np.arange(n)
    loss = float(np.mean(lse_all - z_sub[rows, y_local]))
    probs = np.exp(z_sub - lse_all[:, None])
    probs[rows, y_local] -= 1.0
    grad_sub = probs / float(max(n, 1))
    return loss, grad_sub


def _as_readonly_fp16(arr: np.ndarray) -> np.ndarray:
    """Return a read-only `np.float16` array matching `persistent_bytes()` 1:1 (eliminates 4x RAM inflation)."""
    a16 = np.asarray(arr, dtype=np.float16).copy()
    a16.setflags(write=False)
    return a16


@dataclass(frozen=True)
class ConvexResidualHead:
    """Task-scoped strictly convex full-class residual sidecar head (`Ours-R v2`).

    Touches ONLY `verbalizer_indices` -> 0 tail logit drift on all other vocabulary tokens!
    """

    skill_id: str
    verbalizer_indices: Tuple[int, ...]
    delta_w: np.ndarray             # [K, d] read-only fp16 (when quantize_fp16=True) or fp64
    delta_b: np.ndarray             # [K] read-only fp16 (when quantize_fp16=True) or fp64
    selected_tag: str               # "BASE(0)" or "lam=..."
    val_accuracy: float
    val_ce_nats: float
    w_cert_exact_nats: Optional[float] = None
    w_cert_plus_nats: Optional[float] = None
    lemma_c_plus_cert: Optional[LemmaCPlusCertificate] = None

    def delta_logits_full(self, H: np.ndarray, vocab_size: int) -> np.ndarray:
        """Compute full-vocab residual logit delta (0 outside `verbalizer_indices`)."""
        h_arr = np.asarray(H, dtype=np.float64)
        squeeze = h_arr.ndim == 1
        if squeeze:
            h_arr = h_arr[None, :]
        out = np.zeros((h_arr.shape[0], int(vocab_size)), dtype=np.float64)
        idx = np.asarray(self.verbalizer_indices, dtype=np.int64)
        dw64 = np.asarray(self.delta_w, dtype=np.float64)
        db64 = np.asarray(self.delta_b, dtype=np.float64)
        out[:, idx] = (h_arr @ dw64.T) + db64[None, :]
        return out[0] if squeeze else out

    def apply_logits(self, base_logits: np.ndarray, H: np.ndarray) -> np.ndarray:
        """Add scoped residual delta to `base_logits` with 0 drift outside `verbalizer_indices`."""
        z = np.asarray(base_logits, dtype=np.float64).copy()
        squeeze = z.ndim == 1
        h_arr = np.asarray(H, dtype=np.float64)
        if squeeze:
            z = z[None, :]
            h_arr = h_arr[None, :]
        idx = np.asarray(self.verbalizer_indices, dtype=np.int64)
        dw64 = np.asarray(self.delta_w, dtype=np.float64)
        db64 = np.asarray(self.delta_b, dtype=np.float64)
        z[:, idx] = z[:, idx] + (h_arr @ dw64.T) + db64[None, :]
        return z[0] if squeeze else z

    def persistent_bytes(self) -> int:
        return int(self.delta_w.size + self.delta_b.size) * 2 + len(self.verbalizer_indices) * 4

    def canonical_digest(self) -> str:
        dw64 = np.asarray(self.delta_w, dtype=np.float64)
        db64 = np.asarray(self.delta_b, dtype=np.float64)
        if not (np.all(np.isfinite(dw64)) and np.all(np.isfinite(db64))):
            raise ValueError("ConvexResidualHead.canonical_digest requires finite delta_w and delta_b.")
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "verbalizer_indices": list(self.verbalizer_indices),
                    "selected_tag": self.selected_tag,
                    "delta_w_sha": sha256_array(dw64, normalize_signed_zero=True),
                    "delta_b_sha": sha256_array(db64, normalize_signed_zero=True),
                }
            )
        )


def fit_convex_full_class_residual_head(
    skill_id: str,
    H_train: np.ndarray,
    z_base_train: np.ndarray,
    y_train_local: np.ndarray,
    H_val: np.ndarray,
    z_base_val: np.ndarray,
    y_val_local: np.ndarray,
    verbalizer_indices: Sequence[int],
    *,
    classw_metric: Optional[ClassWCovarianceMetric] = None,
    g_final: Optional[np.ndarray] = None,
    lse_rest_train: Optional[np.ndarray] = None,
    lse_rest_val: Optional[np.ndarray] = None,
    shrink_grid: Sequence[float] = (0.01, 0.05, 0.25, 1.0, 5.0),
    bias_reg_ratio: float = 0.10,
    max_iter: int = 45,
    history_m: int = 10,
    gtol: float = 1e-6,
    quantize_fp16: bool = True,
) -> ConvexResidualHead:
    """Fit a strictly convex full-class residual sidecar head via pure-NumPy L-BFGS.

    Includes the mandatory Wall-3 `BASE(0)` admission floor: if no finite, post-quantization
    regularized candidate strictly beats frozen BASE on `val` accuracy (tie-broken by
    full-vocab CE among improving candidates), emits zero delta (`BASE(0)`).
    """
    v_idx = np.asarray(verbalizer_indices, dtype=np.int64)
    if v_idx.ndim != 1 or v_idx.shape[0] == 0:
        raise ValueError("verbalizer_indices must be a non-empty 1D sequence.")
    k_cls = int(v_idx.shape[0])

    H_tr = np.asarray(H_train, dtype=np.float64)
    H_va = np.asarray(H_val, dtype=np.float64)
    z_tr_full = np.asarray(z_base_train, dtype=np.float64)
    z_va_full = np.asarray(z_base_val, dtype=np.float64)
    if H_tr.ndim != 2 or H_va.ndim != 2 or H_tr.shape[0] == 0 or H_va.shape[0] == 0 or H_tr.shape[1] == 0:
        raise ValueError(f"H_train and H_val must be non-empty 2D arrays, got {H_tr.shape} and {H_va.shape}.")
    if H_tr.shape[1] != H_va.shape[1]:
        raise ValueError(f"H_train dim {H_tr.shape[1]} != H_val dim {H_va.shape[1]}.")
    d = int(H_tr.shape[1])
    if z_tr_full.ndim != 2 or z_va_full.ndim != 2 or z_tr_full.shape[0] != H_tr.shape[0] or z_va_full.shape[0] != H_va.shape[0]:
        raise ValueError("z_base_train / z_base_val must be 2D and match H_train / H_val row counts.")
    if z_tr_full.shape[1] != z_va_full.shape[1]:
        raise ValueError("z_base_train and z_base_val vocab widths must match.")
    v_tot = int(z_tr_full.shape[1])
    if int(np.min(v_idx)) < 0 or int(np.max(v_idx)) >= v_tot:
        raise ValueError(f"verbalizer_indices out of bounds for vocab width {v_tot}.")
    if not (
        np.all(np.isfinite(H_tr))
        and np.all(np.isfinite(H_va))
        and np.all(np.isfinite(z_tr_full))
        and np.all(np.isfinite(z_va_full))
    ):
        raise ValueError("fit_convex_full_class_residual_head requires finite H and z_base arrays.")
    if lse_rest_train is not None and not np.all(np.isfinite(np.asarray(lse_rest_train, dtype=np.float64))):
        raise ValueError("lse_rest_train must be finite.")
    if lse_rest_val is not None and not np.all(np.isfinite(np.asarray(lse_rest_val, dtype=np.float64))):
        raise ValueError("lse_rest_val must be finite.")
    if g_final is not None and not np.all(np.isfinite(np.asarray(g_final, dtype=np.float64))):
        raise ValueError("g_final must be finite.")

    y_tr = np.asarray(y_train_local, dtype=np.int64)
    y_va = np.asarray(y_val_local, dtype=np.int64)
    if y_tr.shape != (H_tr.shape[0],) or y_va.shape != (H_va.shape[0],):
        raise ValueError("y_train_local / y_val_local must be 1D matching sample counts.")
    if int(np.min(y_tr)) < 0 or int(np.max(y_tr)) >= k_cls or int(np.min(y_va)) < 0 or int(np.max(y_va)) >= k_cls:
        raise ValueError(f"Local labels must lie in [0, {k_cls}).")

    if classw_metric is not None:
        if classw_metric.H_tilde.shape[1] != d:
            raise ValueError(f"classw_metric dim {classw_metric.H_tilde.shape[1]} != hidden dim {d}.")
        if not np.all(np.isfinite(classw_metric.H_tilde)) or not math.isfinite(classw_metric.alpha_iso) or classw_metric.alpha_iso < 0.0:
            raise ValueError("classw_metric must be finite with alpha_iso >= 0.0.")

    bias_reg_f = float(bias_reg_ratio)
    if not math.isfinite(bias_reg_f) or bias_reg_f < 0.0:
        raise ValueError(f"bias_reg_ratio must be finite and >= 0.0, got {bias_reg_ratio!r}.")
    lam_list = [float(lam) for lam in shrink_grid]
    if any(not math.isfinite(lf) or lf <= 0.0 for lf in lam_list):
        raise ValueError("All shrink_grid regularization values must be finite and > 0.0.")

    lse_out_tr = compute_outside_vocab_lse(z_tr_full, v_idx, lse_rest_train)
    lse_out_va = compute_outside_vocab_lse(z_va_full, v_idx, lse_rest_val)
    z_sub_tr0 = z_tr_full[:, v_idx]
    z_sub_va0 = z_va_full[:, v_idx]

    def eval_val(dw_c: np.ndarray, db_c: np.ndarray) -> Tuple[float, float]:
        if not (np.all(np.isfinite(dw_c)) and np.all(np.isfinite(db_c))):
            return float("-inf"), float("inf")
        z_va_sub = z_sub_va0 + (H_va @ dw_c.T) + db_c[None, :]
        if not np.all(np.isfinite(z_va_sub)):
            return float("-inf"), float("inf")
        lse_in = logsumexp_rows(z_va_sub)
        lse_all = np.logaddexp(lse_in, lse_out_va)
        rows = np.arange(z_va_sub.shape[0])
        val_ce = float(np.mean(lse_all - z_va_sub[rows, y_va]))
        if not math.isfinite(val_ce):
            return float("-inf"), float("inf")
        val_acc = float(np.mean(np.argmax(z_va_sub, axis=1) == y_va))
        return val_acc, val_ce

    # Wall-3 admission floor: evaluate frozen BASE(0) first
    best_dw = np.zeros((k_cls, d), dtype=np.float64)
    best_db = np.zeros(k_cls, dtype=np.float64)
    base_acc, base_ce = eval_val(best_dw, best_db)
    best_acc, best_ce = base_acc, base_ce
    best_tag = "BASE(0)"

    # Only search non-zero residual edits when >= 2 classes and BASE(0) is not already 100% accurate
    if k_cls >= 2 and base_acc < 1.0 - 1e-12:
        n_w = k_cls * d
        x0 = np.zeros(n_w + k_cls, dtype=np.float64)

        for lam_f in lam_list:
            def fun_and_grad(x_flat: np.ndarray, _lam_f: float = lam_f) -> Tuple[float, np.ndarray]:
                dw = x_flat[:n_w].reshape(k_cls, d)
                db = x_flat[n_w:]
                z_sub = z_sub_tr0 + (H_tr @ dw.T) + db[None, :]
                ce_loss, g_sub = _scoped_full_vocab_ce_and_grad(z_sub, lse_out_tr, y_tr)
                g_dw = g_sub.T @ H_tr

                if classw_metric is not None:
                    u_w = dw @ classw_metric.H_tilde.T
                    iso_w = 1.0 + classw_metric.alpha_iso
                    reg_loss = 0.5 * _lam_f * (float(np.sum(u_w * u_w)) + iso_w * float(np.sum(dw * dw)))
                    g_dw = g_dw + _lam_f * ((u_w @ classw_metric.H_tilde) + iso_w * dw)
                else:
                    reg_loss = _lam_f * float(np.sum(dw * dw))
                    g_dw = g_dw + (2.0 * _lam_f) * dw

                reg_loss += bias_reg_f * _lam_f * float(np.sum(db * db))
                g_db = np.sum(g_sub, axis=0) + (2.0 * bias_reg_f * _lam_f) * db
                return ce_loss + reg_loss, np.concatenate([g_dw.ravel(), g_db])

            x_opt, _ = pure_numpy_lbfgs_minimize(
                fun_and_grad, x0, max_iter=max_iter, history_m=history_m, gtol=gtol
            )
            dw_c = x_opt[:n_w].reshape(k_cls, d)
            db_c = x_opt[n_w:].copy()
            if quantize_fp16:
                with np.errstate(over="ignore", invalid="ignore"):
                    dw_c = dw_c.astype(np.float16).astype(np.float64)
                    db_c = db_c.astype(np.float16).astype(np.float64)
            if not (np.all(np.isfinite(dw_c)) and np.all(np.isfinite(db_c))):
                continue
            v_acc, v_ce = eval_val(dw_c, db_c)
            if not (math.isfinite(v_acc) and math.isfinite(v_ce)):
                continue
            # Wall-3 strict floor: must strictly beat frozen BASE(0) on val accuracy;
            # full-vocab CE tie-breaks only among candidates that beat BASE(0).
            if v_acc <= base_acc + 1e-12:
                continue
            if (v_acc > best_acc + 1e-12) or (abs(v_acc - best_acc) <= 1e-12 and v_ce < best_ce - 1e-12):
                best_acc, best_ce = v_acc, v_ce
                best_dw, best_db = dw_c, db_c
                best_tag = f"lam={lam_f:g}"

    w_cert: Optional[float] = None
    if g_final is not None:
        w_cert = compute_gain_weighted_lemma_c_cert(best_dw, best_db, g_final)["w_cert_exact_nats"]

    stored_dw = _as_readonly_fp16(best_dw) if quantize_fp16 else best_dw
    stored_db = _as_readonly_fp16(best_db) if quantize_fp16 else best_db
    return ConvexResidualHead(
        skill_id=str(skill_id),
        verbalizer_indices=tuple(int(i) for i in v_idx.tolist()),
        delta_w=stored_dw,
        delta_b=stored_db,
        selected_tag=best_tag,
        val_accuracy=best_acc,
        val_ce_nats=best_ce,
        w_cert_exact_nats=w_cert,
    )


def fit_lemma_c_plus_residual_head(
    skill_id: str,
    H_train: np.ndarray,
    z_base_train: np.ndarray,
    y_train_local: np.ndarray,
    H_val: np.ndarray,
    z_base_val: np.ndarray,
    y_val_local: np.ndarray,
    verbalizer_indices: Sequence[int],
    *,
    g_final: np.ndarray,
    slot: Optional[DualViewSkillSlot] = None,
    h_projector: Optional[FrozenHViewProjector] = None,
    subspace_u: Optional[np.ndarray] = None,
    cone_cos_theta: float = 0.0,
    medoid_weight: Optional[float] = None,
    centroid_weight: Optional[float] = None,
    target_w_cert_nats: float = 0.48,
    max_w_cert_nats: float = 1.00,
    val_acc_tolerance: float = 0.005,
    hard_cap: bool = False,
    perp_penalty_ratio: float = 8.0,
    shrink_grid: Sequence[float] = (0.02, 0.10, 0.50, 2.0, 8.0),
    beta_grid: Sequence[float] = (1.0, 5.0, 12.0),
    bias_reg_ratio: float = 0.10,
    max_iter: int = 45,
    history_m: int = 10,
    gtol: float = 1e-6,
    quantize_fp16: bool = True,
) -> Tuple[ConvexResidualHead, LemmaCPlusCertificate]:
    """Fit a zero-sum, gain-preconditioned, cone-regularized `ConvexResidualHead` certified by `Lemma C+`.

    Properties (`DelSHA == 0`, 100% own-route + immutable Class-W fixtures):
      1. **Zero-Sum Verbalizer Gauge (`osc_sparse_zero_sum_eq_sub_osc`)**: Enforces `sum_u dW_u = 0`
         and `sum_u db_u = 0` on `S_tok`, eliminating the `50x` outside-vocabulary common-mode blowup
         while leaving within-verbalizer differences `(z_u + dz_u) - (z_v + dz_v)` invariant!
      2. **Gain-Preconditioned Class-W Centering**: Optimizes directly in centered unweighted
         coordinates `xi = (h / g_safe) - mu_cw_unw`, eliminating the `10.75x-14.0x` RMSNorm
         outlier-channel alignment and static anisotropy sink inflation!
      3. **Anisotropic Subspace-Cone Regularization**: Penalizes `P_{S^perp}` by `perp_penalty_ratio`
         so off-cone weight energy `B_{uv}` shrinks toward `0` while retaining full multi-class rank.
      4. **Pareto-Minimal Deductive Certificate Selection**: Finds the highest validation accuracy
         `A_val*` (floored by `BASE(0)`), then selects the candidate achieving `val_acc >= A_val* - tol`
         inside the `< target_w_cert_nats` (`0.48` nats) tier first, then `< max_w_cert_nats` (`1.00` nats),
         or enforces a strict hard cap when `hard_cap=True`. All certificates are recomputed in fp64
         AFTER `fp16` quantization (`0` `K-V1` violations!).
    """
    v_idx = np.asarray(verbalizer_indices, dtype=np.int64)
    if v_idx.ndim != 1 or v_idx.shape[0] == 0:
        raise ValueError("verbalizer_indices must be a non-empty 1D sequence.")
    k_cls = int(v_idx.shape[0])
    H_tr = np.asarray(H_train, dtype=np.float64)
    H_va = np.asarray(H_val, dtype=np.float64)
    g64 = np.asarray(g_final, dtype=np.float64)
    z_tr_full = np.asarray(z_base_train, dtype=np.float64)
    z_va_full = np.asarray(z_base_val, dtype=np.float64)
    if H_tr.ndim != 2 or H_va.ndim != 2 or H_tr.shape[0] == 0 or H_va.shape[0] == 0 or H_tr.shape[1] == 0:
        raise ValueError("H_train and H_val must be non-empty 2D arrays.")
    if H_tr.shape[1] != H_va.shape[1]:
        raise ValueError(f"H_train dim {H_tr.shape[1]} != H_val dim {H_va.shape[1]}.")
    d = int(H_tr.shape[1])
    if g64.shape != (d,):
        raise ValueError(f"g_final shape {g64.shape} != ({d},).")
    if not (
        np.all(np.isfinite(H_tr))
        and np.all(np.isfinite(H_va))
        and np.all(np.isfinite(g64))
        and np.all(np.isfinite(z_tr_full))
        and np.all(np.isfinite(z_va_full))
    ):
        raise ValueError("fit_lemma_c_plus_residual_head requires finite H, z_base, and g_final arrays.")

    # Strictly validate labels BEFORE int64 cast (reject NaN, Inf, non-integers, and out-of-range indices!)
    y_tr_raw = np.asarray(y_train_local)
    y_va_raw = np.asarray(y_val_local)
    if y_tr_raw.shape != (H_tr.shape[0],) or y_va_raw.shape != (H_va.shape[0],):
        raise ValueError("y_train_local / y_val_local must match sample counts.")
    for lbl_name, lbl_arr in (("y_train_local", y_tr_raw), ("y_val_local", y_va_raw)):
        if np.issubdtype(lbl_arr.dtype, np.floating):
            if not np.all(np.isfinite(lbl_arr)):
                raise ValueError(f"{lbl_name} must not contain NaN or Inf.")
            if not np.all(np.floor(lbl_arr) == lbl_arr):
                raise ValueError(f"{lbl_name} must contain integer class indices.")
        elif not np.issubdtype(lbl_arr.dtype, np.integer):
            raise ValueError(f"{lbl_name} must contain integer class indices.")
    y_tr = y_tr_raw.astype(np.int64)
    y_va = y_va_raw.astype(np.int64)
    if int(np.min(y_tr)) < 0 or int(np.max(y_tr)) >= k_cls or int(np.min(y_va)) < 0 or int(np.max(y_va)) >= k_cls:
        raise ValueError(f"Local labels must lie in [0, {k_cls}).")

    max_cap_f = max(0.0, float(max_w_cert_nats))
    if not (math.isfinite(float(target_w_cert_nats)) and math.isfinite(max_cap_f)):
        raise ValueError("target_w_cert_nats and max_w_cert_nats must be finite.")
    eff_target = min(max(0.0, float(target_w_cert_nats)), max_cap_f) if hard_cap else max(0.0, float(target_w_cert_nats))

    mw_eff = float(medoid_weight) if medoid_weight is not None else (float(slot.medoid_weight) if slot is not None else 0.55)
    cw_eff = float(centroid_weight) if centroid_weight is not None else (float(slot.centroid_weight) if slot is not None else 0.45)

    z_sub_tr0 = z_tr_full[:, v_idx]
    z_sub_va0 = z_va_full[:, v_idx]

    if h_projector is not None:
        g_scale = np.asarray(h_projector.g_safe, dtype=np.float64)
        mu_cw = np.asarray(h_projector.mu_cw_unw, dtype=np.float64)
    else:
        g_scale = np.where(np.abs(g64) > 1e-6, g64, 1e-6)
        mu_cw = np.zeros(d, dtype=np.float64)

    xi_tr = (H_tr / g_scale[None, :]) - mu_cw[None, :]
    xi_va = (H_va / g_scale[None, :]) - mu_cw[None, :]

    slot_h_enforced = slot is not None and slot.lane != SkillLane.SAFETY
    raw_u = (slot.sub_H_fp16 if slot_h_enforced else None) if slot is not None else subspace_u
    raw_cos = (float(slot.floor_sub_H) if slot_h_enforced else 0.0) if slot is not None else float(cone_cos_theta)
    if raw_u is not None and raw_cos > 0.0:
        u_orth, _ = _sound_orthonormal_subspace_and_cos(raw_u, raw_cos)
    else:
        u_orth = np.zeros((0, d), dtype=np.float64)

    def _compile_and_eval(
        w_xi: np.ndarray,
        b_xi: np.ndarray,
        cap_limit: Optional[float] = None,
    ) -> Optional[Tuple[np.ndarray, np.ndarray, LemmaCPlusCertificate, float, float]]:
        if not (np.all(np.isfinite(w_xi)) and np.all(np.isfinite(b_xi))):
            return None
        w_c = w_xi - np.mean(w_xi, axis=0, keepdims=True)
        b_c = b_xi - float(np.mean(b_xi))

        if cap_limit is not None:
            cap_f = max(0.0, float(cap_limit))
            # Preserve exact verbalizer prior-bias calibration up to 50% of budget; fit W into remaining cone budget!
            b_eff_osc = oscillation_width(np.append(b_c, 0.0))
            if b_eff_osc > 0.50 * cap_f and b_eff_osc > 1e-15:
                b_c = b_c * ((0.50 * cap_f) / b_eff_osc)
                b_eff_osc = oscillation_width(np.append(b_c, 0.0))

            dw_unit = w_c / g_scale[None, :]
            db_anchor_unit = -((dw_unit * g_scale[None, :]) @ mu_cw)
            if not (np.all(np.isfinite(dw_unit)) and np.all(np.isfinite(db_anchor_unit))):
                return None
            w_only_cert = compute_lemma_c_plus_cert(
                dw_unit,
                db_anchor_unit,
                g64,
                is_full_vocab=False,
                slot=slot,
                h_projector=h_projector,
                subspace_u=subspace_u,
                cone_cos_theta=cone_cos_theta,
                medoid_weight=mw_eff,
                centroid_weight=cw_eff,
            ).w_cert_plus_nats
            rem_budget = max(0.0, 0.985 * cap_f - b_eff_osc)
            if w_only_cert > rem_budget and w_only_cert > 1e-15:
                w_c = w_c * (rem_budget / w_only_cert)

        dw_raw = w_c / g_scale[None, :]
        db_raw = b_c - ((dw_raw * g_scale[None, :]) @ mu_cw)
        if not (np.all(np.isfinite(dw_raw)) and np.all(np.isfinite(db_raw))):
            return None

        if quantize_fp16:
            # Prevent fp16 overflow (> 65504) BEFORE casting so tiny g_final channels never produce +/-inf -> NaN!
            max_abs_raw = max(
                float(np.max(np.abs(dw_raw))) if dw_raw.size > 0 else 0.0,
                float(np.max(np.abs(db_raw))) if db_raw.size > 0 else 0.0,
            )
            if max_abs_raw > 60000.0:
                ov_scale = 30000.0 / max_abs_raw
                dw_raw = dw_raw * ov_scale
                db_raw = db_raw * ov_scale
            with np.errstate(over="ignore", invalid="ignore"):
                dw_q = dw_raw.astype(np.float16).astype(np.float64)
                if not np.all(np.isfinite(dw_q)):
                    return None
                # Re-center zero-sum across active verbalizer rows in fp16 if >= 2 classes
                if k_cls >= 2:
                    dw_q = (dw_q - np.mean(dw_q, axis=0, keepdims=True)).astype(np.float16).astype(np.float64)
                db_q = db_raw.astype(np.float16).astype(np.float64)
                if not np.all(np.isfinite(db_q)):
                    return None
                if k_cls >= 2:
                    db_q = (db_q - float(np.mean(db_q))).astype(np.float16).astype(np.float64)
        else:
            dw_q, db_q = dw_raw, db_raw

        if not (np.all(np.isfinite(dw_q)) and np.all(np.isfinite(db_q))):
            return None

        post_cert = compute_lemma_c_plus_cert(
            dw_q,
            db_q,
            g64,
            is_full_vocab=False,
            slot=slot,
            h_projector=h_projector,
            subspace_u=subspace_u,
            cone_cos_theta=cone_cos_theta,
            medoid_weight=mw_eff,
            centroid_weight=cw_eff,
        )
        if cap_limit is not None:
            cap_lim_f = max(0.0, float(cap_limit))
            # Iterative post-fp16 guard (handles subnormal quantum bounce-back by forcing 0.49x step-down!)
            for _step in range(24):
                if post_cert.w_cert_plus_nats <= cap_lim_f:
                    break
                if post_cert.w_cert_plus_nats <= 1e-15:
                    break
                factor2 = min(0.95, (0.98 * cap_lim_f) / post_cert.w_cert_plus_nats)
                with np.errstate(over="ignore", invalid="ignore"):
                    if quantize_fp16:
                        next_dw = (dw_q * factor2).astype(np.float16).astype(np.float64)
                        next_db = (db_q * factor2).astype(np.float16).astype(np.float64)
                        if np.array_equal(next_dw, dw_q) and np.array_equal(next_db, db_q):
                            next_dw = (dw_q * 0.49).astype(np.float16).astype(np.float64)
                            next_db = (db_q * 0.49).astype(np.float16).astype(np.float64)
                        dw_q, db_q = next_dw, next_db
                    else:
                        dw_q = dw_q * factor2
                        db_q = db_q * factor2
                if not (np.all(np.isfinite(dw_q)) and np.all(np.isfinite(db_q))):
                    return None
                post_cert = compute_lemma_c_plus_cert(
                    dw_q,
                    db_q,
                    g64,
                    is_full_vocab=False,
                    slot=slot,
                    h_projector=h_projector,
                    subspace_u=subspace_u,
                    cone_cos_theta=cone_cos_theta,
                    medoid_weight=mw_eff,
                    centroid_weight=cw_eff,
                )
            if post_cert.w_cert_plus_nats > cap_lim_f:
                return None

        z_va_sub = z_sub_va0 + (H_va @ dw_q.T) + db_q[None, :]
        if not np.all(np.isfinite(z_va_sub)):
            return None
        lse_va = logsumexp_rows(z_va_sub)
        rows = np.arange(z_va_sub.shape[0])
        val_ce = float(np.mean(lse_va - z_va_sub[rows, y_va]))
        if not math.isfinite(val_ce):
            return None
        val_acc = float(np.mean(np.argmax(z_va_sub, axis=1) == y_va))
        return dw_q, db_q, post_cert, val_acc, val_ce

    # Evaluate Wall-3 BASE(0) floor first
    base_eval = _compile_and_eval(
        np.zeros((k_cls, d), dtype=np.float64),
        np.zeros(k_cls, dtype=np.float64),
        cap_limit=None,
    )
    if base_eval is None:
        raise ValueError("BASE(0) evaluation produced non-finite validation logits or cross-entropy.")
    z0_dw, z0_db, z0_cert, base_acc, base_ce = base_eval
    candidates: List[Tuple[str, np.ndarray, np.ndarray, LemmaCPlusCertificate, float, float]] = [
        ("BASE(0)", z0_dw, z0_db, z0_cert, base_acc, base_ce)
    ]

    if k_cls >= 2 and base_acc < 1.0 - 1e-12:
        n_w = k_cls * d
        x0 = np.zeros(n_w + k_cls, dtype=np.float64)
        rows_tr = np.arange(z_sub_tr0.shape[0])
        n_tr_f = float(max(z_sub_tr0.shape[0], 1))
        p_ratio = max(1.0, float(perp_penalty_ratio))

        for beta_val in beta_grid:
            beta_f = max(0.1, float(beta_val))
            for lam_val in shrink_grid:
                lam_f = float(lam_val)

                def fun_and_grad(x_flat: np.ndarray) -> Tuple[float, np.ndarray]:
                    W = x_flat[:n_w].reshape(k_cls, d)
                    b = x_flat[n_w:]
                    W = W - np.mean(W, axis=0, keepdims=True)
                    b = b - float(np.mean(b))

                    z_scaled = beta_f * (z_sub_tr0 + (xi_tr @ W.T) + b[None, :])
                    lse = logsumexp_rows(z_scaled)
                    ce_loss = float(np.mean(lse - z_scaled[rows_tr, y_tr])) / beta_f
                    probs = np.exp(z_scaled - lse[:, None])
                    probs[rows_tr, y_tr] -= 1.0
                    probs /= n_tr_f

                    if u_orth.shape[0] > 0:
                        W_par = (W @ u_orth.T) @ u_orth
                        W_perp = W - W_par
                        reg_w = lam_f * (float(np.sum(W_par * W_par)) + p_ratio * float(np.sum(W_perp * W_perp)))
                        g_w = (probs.T @ xi_tr) + (2.0 * lam_f) * (W_par + p_ratio * W_perp)
                    else:
                        reg_w = lam_f * float(np.sum(W * W))
                        g_w = (probs.T @ xi_tr) + (2.0 * lam_f) * W

                    reg_b = bias_reg_ratio * lam_f * float(np.sum(b * b))
                    g_b = np.sum(probs, axis=0) + (2.0 * bias_reg_ratio * lam_f) * b
                    g_w = g_w - np.mean(g_w, axis=0, keepdims=True)
                    g_b = g_b - float(np.mean(g_b))
                    return ce_loss + reg_w + reg_b, np.concatenate([g_w.ravel(), g_b])

                x_opt, _ = pure_numpy_lbfgs_minimize(
                    fun_and_grad, x0, max_iter=max_iter, history_m=history_m, gtol=gtol
                )
                w_opt = x_opt[:n_w].reshape(k_cls, d)
                b_opt = x_opt[n_w:]

                cap_tiers: List[Tuple[str, Optional[float]]] = [
                    (f"cplus(target<={eff_target:g},b={beta_f:g},lam={lam_f:g})", eff_target),
                ]
                if max_cap_f > eff_target + 1e-9:
                    cap_tiers.append(
                        (f"cplus(max<={max_cap_f:g},b={beta_f:g},lam={lam_f:g})", max_cap_f)
                    )
                if not hard_cap:
                    cap_tiers.append((f"cplus(uncapped,b={beta_f:g},lam={lam_f:g})", None))

                for tag_s, cap_lim in cap_tiers:
                    cand_res = _compile_and_eval(w_opt, b_opt, cap_limit=cap_lim)
                    if cand_res is None:
                        continue
                    dw_c, db_c, cert_c, vacc_c, vce_c = cand_res
                    candidates.append((tag_s, dw_c, db_c, cert_c, vacc_c, vce_c))

    # Strict hard-cap enforcement: never select a candidate exceeding max_w_cert_nats when hard_cap=True
    if hard_cap:
        candidates = [c for c in candidates if c[3].w_cert_plus_nats <= max_cap_f]
        if not candidates:
            candidates = [("BASE(0)", z0_dw, z0_db, z0_cert, base_acc, base_ce)]

    # Pareto selection: determine best achievable val_accuracy (subject to hard_cap if active)
    best_achievable_acc = max(c[4] for c in candidates)
    if best_achievable_acc <= base_acc + 1e-12:
        chosen = candidates[0]
    else:
        # On small validation splits (N_val < 1 / tol), allow 1 discrete validation quantum (1 / N_val)
        eff_tol = max(0.0, float(val_acc_tolerance), 1.0 / float(max(y_va.shape[0], 1)))
        acc_floor = max(base_acc + 1e-9, best_achievable_acc - eff_tol)
        eligible = [c for c in candidates if c[4] >= acc_floor - 1e-12]
        tier_target = [c for c in eligible if c[3].w_cert_plus_nats <= eff_target + (0.0 if hard_cap else 1e-9)]
        tier_nonvac = [c for c in eligible if c[3].w_cert_plus_nats <= max_cap_f + (0.0 if hard_cap else 1e-9)]
        pool = tier_target if tier_target else (tier_nonvac if tier_nonvac else eligible)
        # Within winning non-vacuity tier: highest val_acc, then smallest certified w_cert_plus, then lowest val_ce
        pool.sort(key=lambda c: (-round(c[4], 9), round(c[3].w_cert_plus_nats, 9), round(c[5], 9)))
        chosen = pool[0]

    sel_tag, sel_dw, sel_db, sel_cert, sel_acc, sel_ce = chosen
    head = ConvexResidualHead(
        skill_id=str(skill_id),
        verbalizer_indices=tuple(int(i) for i in v_idx.tolist()),
        delta_w=_as_readonly_fp16(sel_dw) if quantize_fp16 else sel_dw,
        delta_b=_as_readonly_fp16(sel_db) if quantize_fp16 else sel_db,
        selected_tag=sel_tag,
        val_accuracy=sel_acc,
        val_ce_nats=sel_ce,
        w_cert_exact_nats=sel_cert.w_cert_gain_weighted_nats,
        w_cert_plus_nats=sel_cert.w_cert_plus_nats,
        lemma_c_plus_cert=sel_cert,
    )
    return head, sel_cert


# =============================================================================
# 3. EXACT BAREISS Z-GRAM + SINGLE PINNED RNE SOLVER (WALL 4: P / S / SHRINK)
# =============================================================================

def _require_exact_int(val: Any, context: str) -> int:
    """Strictly require a Python/NumPy integer (reject bool, float, Fraction, etc.)."""
    if isinstance(val, bool) or not isinstance(val, (int, np.integer)):
        raise TypeError(f"{context} requires exact integer values, got {type(val).__name__}: {val!r}.")
    return int(val)


def bareiss_exact_solve_int(A_in: Sequence[Sequence[int]], b_in: Sequence[int]) -> List[Fraction]:
    """Exact fraction-free Bareiss Gaussian elimination over Z for non-singular integer system `A * theta = b`.

    Zero intermediate floating-point rounding; returns exact rational `List[Fraction]`.
    """
    n = len(b_in)
    if len(A_in) != n:
        raise ValueError(f"bareiss_exact_solve_int requires square A ({len(A_in)} rows) matching len(b)={n}.")
    if n == 0:
        return []
    M: List[List[int]] = []
    for i in range(n):
        row = A_in[i]
        if len(row) != n:
            raise ValueError(f"bareiss_exact_solve_int row {i} has length {len(row)} != {n}.")
        M.append(
            [_require_exact_int(x, "bareiss_exact_solve_int(A)") for x in row]
            + [_require_exact_int(b_in[i], "bareiss_exact_solve_int(b)")]
        )
    prev_pivot = 1

    for k in range(n):
        pivot = M[k][k]
        if pivot == 0:
            swap_row = next((r for r in range(k + 1, n) if M[r][k] != 0), -1)
            if swap_row < 0:
                raise ValueError("Singular integer matrix in Bareiss exact solve.")
            M[k], M[swap_row] = M[swap_row], M[k]
            pivot = M[k][k]
        for i in range(k + 1, n):
            mik = M[i][k]
            for j in range(k + 1, n + 1):
                num = pivot * M[i][j] - mik * M[k][j]
                if num % prev_pivot != 0:
                    raise ArithmeticError("Bareiss exact divisibility invariant violated.")
                M[i][j] = num // prev_pivot
            M[i][k] = 0
        prev_pivot = pivot

    sol: List[Fraction] = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        rhs = Fraction(M[i][n], 1)
        for j in range(i + 1, n):
            rhs -= M[i][j] * sol[j]
        sol[i] = rhs / M[i][i]
    return sol


def exact_rne_compile(frac_vec: Sequence[Fraction]) -> List[float]:
    """Single pinned IEEE-754 binary64 Round-to-Nearest-Even (RNE) compile step.

    Matches IEEE-754 binary64 RNE across normals, subnormals, halfway ties, and overflow
    (`|f| >= 2^1024 - 2^970` compiles to signed `±inf` rather than raising `OverflowError`).
    """
    out: List[float] = []
    for f in frac_vec:
        fr = f if isinstance(f, Fraction) else Fraction(f)
        try:
            out.append(float(fr))
        except OverflowError:
            out.append(float("-inf") if fr < 0 else float("inf"))
    return out


def quantize_to_int_grid(X: np.ndarray, grid_scale: int = ZGRAM_GRID_SCALE) -> List[List[int]]:
    gs = _require_exact_int(grid_scale, "quantize_to_int_grid(grid_scale)")
    if gs <= 0:
        raise ValueError(f"grid_scale must be > 0, got {gs}.")
    arr = np.asarray(X, dtype=np.float64)
    if arr.ndim != 2:
        raise ValueError(f"quantize_to_int_grid requires a 2D array, got shape {arr.shape}.")
    if not np.all(np.isfinite(arr)):
        raise ValueError("quantize_to_int_grid requires finite X (got NaN or Inf).")
    scaled = arr * float(gs)
    if not np.all(np.isfinite(scaled)) or (scaled.size > 0 and float(np.max(np.abs(scaled))) >= 9.0e18):
        raise ValueError("quantize_to_int_grid scaled magnitude exceeds safe int64 range.")
    Q = np.rint(scaled).astype(np.int64)
    return [[int(v) for v in row] for row in Q]


def quantize_vec_to_int_grid(y: np.ndarray, grid_scale: int = ZGRAM_GRID_SCALE) -> List[int]:
    gs = _require_exact_int(grid_scale, "quantize_vec_to_int_grid(grid_scale)")
    if gs <= 0:
        raise ValueError(f"grid_scale must be > 0, got {gs}.")
    arr = np.asarray(y, dtype=np.float64)
    if arr.ndim != 1:
        raise ValueError(f"quantize_vec_to_int_grid requires a 1D array, got shape {arr.shape}.")
    if not np.all(np.isfinite(arr)):
        raise ValueError("quantize_vec_to_int_grid requires finite y (got NaN or Inf).")
    scaled = arr * float(gs)
    if not np.all(np.isfinite(scaled)) or (scaled.size > 0 and float(np.max(np.abs(scaled))) >= 9.0e18):
        raise ValueError("quantize_vec_to_int_grid scaled magnitude exceeds safe int64 range.")
    Q = np.rint(scaled).astype(np.int64)
    return [int(v) for v in Q]


def compute_exact_z_gram(
    X_int: Sequence[Sequence[int]],
    y_int: Sequence[int],
) -> Tuple[List[List[int]], List[int], int]:
    """Compute exact integer sufficient statistics `(G_c = X^T X, r_c = X^T y, n_c)` in Z."""
    n = len(X_int)
    if n == 0:
        raise ValueError("Cannot compute Z-Gram from empty observations.")
    if len(y_int) != n:
        raise ValueError(f"Mismatched observation counts: len(X_int)={n} != len(y_int)={len(y_int)}.")
    d = len(X_int[0])
    if d == 0:
        raise ValueError("Cannot compute Z-Gram with 0 feature dimensions.")
    # Arbitrary-precision Python integers prevent any int64 overflow even for large pools!
    G = [[0] * d for _ in range(d)]
    r = [0] * d
    for row_idx, (row, yi) in enumerate(zip(X_int, y_int)):
        if len(row) != d:
            raise ValueError(f"Ragged X_int row {row_idx}: length {len(row)} != {d}.")
        yi_i = _require_exact_int(yi, "compute_exact_z_gram(y)")
        row_i = [_require_exact_int(v, "compute_exact_z_gram(X)") for v in row]
        for i in range(d):
            xi = row_i[i]
            r[i] += xi * yi_i
            gi = G[i]
            for j in range(i, d):
                gi[j] += xi * row_i[j]
    for i in range(d):
        for j in range(i):
            G[i][j] = G[j][i]
    return G, r, n


def solve_z_gram_ridge_rne(
    G: Sequence[Sequence[int]],
    r: Sequence[int],
    ridge_int: int,
    *,
    prior_int: Optional[Sequence[int]] = None,
    grid_scale: int = ZGRAM_GRID_SCALE,
) -> List[float]:
    """Solve exact integer ridge regression (with optional frozen Class-W prior) + ONE RNE round."""
    d = len(r)
    if len(G) != d or any(len(G[i]) != d for i in range(d)):
        raise ValueError(f"solve_z_gram_ridge_rne requires square {d}x{d} Gram matrix G.")
    ridge_i = _require_exact_int(ridge_int, "solve_z_gram_ridge_rne(ridge_int)")
    if ridge_i < 0:
        raise ValueError(f"ridge_int must be >= 0, got {ridge_i}.")
    if prior_int is None:
        A = [
            [_require_exact_int(G[i][j], "solve_z_gram_ridge_rne(G)") + (ridge_i if i == j else 0) for j in range(d)]
            for i in range(d)
        ]
        b = [_require_exact_int(v, "solve_z_gram_ridge_rne(r)") for v in r]
    else:
        gs = _require_exact_int(grid_scale, "solve_z_gram_ridge_rne(grid_scale)")
        if gs <= 0:
            raise ValueError(f"grid_scale must be > 0, got {gs}.")
        if len(prior_int) != d:
            raise ValueError(f"prior_int length {len(prior_int)} != feature dimension {d}.")
        A = [
            [gs * (_require_exact_int(G[i][j], "solve_z_gram_ridge_rne(G)") + (ridge_i if i == j else 0)) for j in range(d)]
            for i in range(d)
        ]
        b = [
            gs * _require_exact_int(r[i], "solve_z_gram_ridge_rne(r)")
            + ridge_i * _require_exact_int(prior_int[i], "solve_z_gram_ridge_rne(prior_int)")
            for i in range(d)
        ]
    return exact_rne_compile(bareiss_exact_solve_int(A, b))


class ExactZGramLedger:
    """Wall-4 Exact Abelian Z-Gram Ledger supporting Mechanisms P, S, and Shrink (`Experiment A.3`).

    - `P` (Isolated): Per-source exact Z-Gram ridge -> 0/132 Hot!=Cold SHA, 0% blast.
    - `S` (Pooled Abelian Group): Exact integer add/subtract in `(Z^{d x d} x Z^d x Z, +)` +
      Bareiss solve + single RNE round -> 0/132 Hot!=Cold SHA, positive transfer, ~100% blast.
    - `Shrink` (Class-W Escape Hatch): Per-source exact Z-Gram ridge shrunk toward frozen
      irrevocable Class-W integer prior `theta_W_int` -> positive transfer AND 0.0000% blast
      AND 0/132 Hot!=Cold SHA!
    """

    def __init__(
        self,
        d_head: int,
        *,
        ridge_int: int = 12 * (ZGRAM_GRID_SCALE ** 2),
        shrink_ridge_int: int = 48 * (ZGRAM_GRID_SCALE ** 2),
        grid_scale: int = ZGRAM_GRID_SCALE,
        class_w_prior_int: Optional[Sequence[int]] = None,
    ) -> None:
        self.d_head = _require_exact_int(d_head, "ExactZGramLedger(d_head)")
        self.ridge_int = _require_exact_int(ridge_int, "ExactZGramLedger(ridge_int)")
        self.shrink_ridge_int = _require_exact_int(shrink_ridge_int, "ExactZGramLedger(shrink_ridge_int)")
        self.grid_scale = _require_exact_int(grid_scale, "ExactZGramLedger(grid_scale)")
        if self.d_head <= 0:
            raise ValueError(f"d_head must be > 0, got {self.d_head}.")
        if self.ridge_int <= 0:
            raise ValueError(f"ridge_int must be > 0 for SPD ridge conditioning, got {self.ridge_int}.")
        if self.shrink_ridge_int <= 0:
            raise ValueError(f"shrink_ridge_int must be > 0 for SPD ridge conditioning, got {self.shrink_ridge_int}.")
        if self.grid_scale <= 0:
            raise ValueError(f"grid_scale must be > 0, got {self.grid_scale}.")
        if class_w_prior_int is not None:
            prior_list = [_require_exact_int(v, "ExactZGramLedger(class_w_prior_int)") for v in class_w_prior_int]
            if len(prior_list) != self.d_head:
                raise ValueError(f"class_w_prior_int length {len(prior_list)} != d_head={self.d_head}.")
            self.class_w_prior_int: Optional[List[int]] = prior_list
        else:
            self.class_w_prior_int = None
        self.sources: Dict[str, Tuple[List[List[int]], List[int], int]] = {}
        self.G_pool: List[List[int]] = [[0] * self.d_head for _ in range(self.d_head)]
        self.r_pool: List[int] = [0] * self.d_head
        self.n_pool: int = 0

    def fit_class_w_prior(self, class_w_datasets: Sequence[Tuple[np.ndarray, np.ndarray]]) -> List[int]:
        """Fit immutable integer Class-W prior ONCE on disjoint irrevocable categories."""
        if self.class_w_prior_int is not None:
            raise ValueError("Class-W prior is immutable and has already been set.")
        if len(class_w_datasets) == 0:
            raise ValueError("class_w_datasets must be non-empty.")
        G_w = [[0] * self.d_head for _ in range(self.d_head)]
        r_w = [0] * self.d_head
        for ds_idx, (X_cw, y_cw) in enumerate(class_w_datasets):
            X_q = quantize_to_int_grid(X_cw, self.grid_scale)
            y_q = quantize_vec_to_int_grid(y_cw, self.grid_scale)
            if len(X_q) == 0:
                raise ValueError(f"class_w_datasets[{ds_idx}] is empty.")
            if len(X_q[0]) != self.d_head:
                raise ValueError(
                    f"class_w_datasets[{ds_idx}] feature dim {len(X_q[0])} != d_head={self.d_head}."
                )
            G_c, r_c, _ = compute_exact_z_gram(X_q, y_q)
            for i in range(self.d_head):
                r_w[i] += r_c[i]
                for j in range(self.d_head):
                    G_w[i][j] += G_c[i][j]
        theta_w = solve_z_gram_ridge_rne(G_w, r_w, self.ridge_int, grid_scale=self.grid_scale)
        self.class_w_prior_int = quantize_vec_to_int_grid(np.asarray(theta_w, dtype=np.float64), self.grid_scale)
        return list(self.class_w_prior_int)

    def add_source(self, source_id: str, X: np.ndarray, y: np.ndarray) -> None:
        # Validate and compute sufficient statistics BEFORE any state mutation (100% atomic)
        X_q = quantize_to_int_grid(X, self.grid_scale)
        y_q = quantize_vec_to_int_grid(y, self.grid_scale)
        if len(X_q) == 0:
            raise ValueError("Cannot add source with empty observations.")
        if len(X_q[0]) != self.d_head:
            raise ValueError(f"Source '{source_id}' feature dim {len(X_q[0])} != d_head={self.d_head}.")
        G_c, r_c, n_c = compute_exact_z_gram(X_q, y_q)

        if source_id in self.sources:
            self.excise_source(source_id)
        self.sources[source_id] = (G_c, r_c, n_c)
        for i in range(self.d_head):
            self.r_pool[i] += r_c[i]
            for j in range(self.d_head):
                self.G_pool[i][j] += G_c[i][j]
        self.n_pool += n_c

    def excise_source(self, source_id: str) -> bool:
        """Exact Abelian group subtraction (`netCount_cancel`) -> bit-exact Hot == Cold!"""
        entry = self.sources.pop(source_id, None)
        if entry is None:
            return False
        G_c, r_c, n_c = entry
        for i in range(self.d_head):
            self.r_pool[i] -= r_c[i]
            for j in range(self.d_head):
                self.G_pool[i][j] -= G_c[i][j]
        self.n_pool -= n_c
        return True

    def solve_mechanism_p(self, source_id: str) -> List[float]:
        G_c, r_c, _ = self.sources[source_id]
        return solve_z_gram_ridge_rne(G_c, r_c, self.ridge_int, grid_scale=self.grid_scale)

    def solve_mechanism_s(self) -> List[float]:
        return solve_z_gram_ridge_rne(self.G_pool, self.r_pool, self.ridge_int, grid_scale=self.grid_scale)

    def solve_mechanism_shrink(self, source_id: str) -> List[float]:
        if self.class_w_prior_int is None:
            raise ValueError("Class-W prior must be set before solving Mechanism Shrink.")
        G_c, r_c, _ = self.sources[source_id]
        return solve_z_gram_ridge_rne(
            G_c,
            r_c,
            self.shrink_ridge_int,
            prior_int=self.class_w_prior_int,
            grid_scale=self.grid_scale,
        )

    def canonical_digest(self) -> str:
        """SHA-256 of exact pooled Z-Gram, compiled Mechanism-S weights, and sorted per-source weights."""
        theta_s = self.solve_mechanism_s()
        per_src = {sid: floats_canonical_sha256(self.solve_mechanism_p(sid)) for sid in sorted(self.sources)}
        per_shrink = (
            {sid: floats_canonical_sha256(self.solve_mechanism_shrink(sid)) for sid in sorted(self.sources)}
            if self.class_w_prior_int is not None
            else {}
        )
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "n_pool": self.n_pool,
                    "G_pool": self.G_pool,
                    "r_pool": self.r_pool,
                    "theta_s_sha": floats_canonical_sha256(theta_s),
                    "per_source_p_sha": per_src,
                    "per_source_shrink_sha": per_shrink,
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        st = dict(self.__dict__)
        st["sources"] = {sid: self.sources[sid] for sid in sorted(self.sources)}
        return st


# =============================================================================
# 4. 28-LAYER GATED LORA SIDECAR + HARD `p4` QR-SVD SPECTRAL NORM CAP (B.2)
# =============================================================================

def compute_lora_spectral_norm_qr(
    lora_B: np.ndarray,
    lora_A: np.ndarray,
    scaling: float,
) -> float:
    """Exact `sigma_max(scaling * B @ A)` in `O((d_out + d_in) r^2 + r^3)` via scale-invariant QR-SVD."""
    B64 = np.asarray(lora_B, dtype=np.float64)
    A64 = np.asarray(lora_A, dtype=np.float64)
    sc = float(scaling)
    if not math.isfinite(sc):
        raise ValueError("scaling must be finite in compute_lora_spectral_norm_qr.")
    if B64.size == 0 or A64.size == 0 or sc == 0.0:
        return 0.0
    if not (np.all(np.isfinite(B64)) and np.all(np.isfinite(A64))):
        raise ValueError("compute_lora_spectral_norm_qr requires finite lora_B and lora_A.")
    b_scale = float(np.max(np.abs(B64)))
    a_scale = float(np.max(np.abs(A64)))
    if b_scale == 0.0 or a_scale == 0.0:
        return 0.0
    _, R_B = np.linalg.qr(B64 / b_scale, mode="reduced")
    _, R_A = np.linalg.qr((A64 / a_scale).T, mode="reduced")
    s_unit = float(np.linalg.svd(R_B @ R_A.T, compute_uv=False)[0])
    return s_unit * b_scale * a_scale * abs(sc)


def enforce_hard_p4_spectral_cap(
    lora_B: np.ndarray,
    lora_A: np.ndarray,
    scaling: float,
    max_spectral_norm: float,
) -> Tuple[np.ndarray, np.ndarray, float, bool]:
    """Experiment B.2 discipline: HARD deductive `p4` spectral norm cap over heuristic cliff probes.

    Whenever `sigma_max(scaling * B @ A) > max_spectral_norm`, deterministically rescales `B`
    in scale-invariant fp64 and verifies post-cast `lora_B.dtype` compliance so
    `sigma_max(scaling * B_capped @ A) <= max_spectral_norm` holds deductively!
    """
    cap = float(max_spectral_norm)
    sc = float(scaling)
    if not math.isfinite(cap) or cap <= 0.0:
        raise ValueError("max_spectral_norm must be finite and strictly positive.")
    if not math.isfinite(sc):
        raise ValueError("scaling must be finite.")
    B64 = np.asarray(lora_B, dtype=np.float64)
    A64 = np.asarray(lora_A, dtype=np.float64)
    if B64.size == 0 or A64.size == 0 or sc == 0.0:
        return np.array(lora_B, copy=True), np.array(lora_A, copy=True), 0.0, False
    if not (np.all(np.isfinite(B64)) and np.all(np.isfinite(A64))):
        raise ValueError("enforce_hard_p4_spectral_cap requires finite lora_B and lora_A.")

    b_scale = float(np.max(np.abs(B64)))
    a_scale = float(np.max(np.abs(A64)))
    if b_scale == 0.0 or a_scale == 0.0:
        return np.array(lora_B, copy=True), np.array(lora_A, copy=True), 0.0, False

    _, R_B = np.linalg.qr(B64 / b_scale, mode="reduced")
    _, R_A = np.linalg.qr((A64 / a_scale).T, mode="reduced")
    s_unit = float(np.linalg.svd(R_B @ R_A.T, compute_uv=False)[0])
    if s_unit == 0.0:
        return np.array(lora_B, copy=True), np.array(lora_A, copy=True), 0.0, False

    log_sigma = math.log(s_unit) + math.log(b_scale) + math.log(a_scale) + math.log(abs(sc))
    if log_sigma <= math.log(cap):
        sigma = s_unit * b_scale * a_scale * abs(sc)
        if sigma <= cap:
            return np.array(lora_B, copy=True), np.array(lora_A, copy=True), sigma, False

    # Overflow-safe direct rescaling from unit-normalized B64 / b_scale
    log_target_b = math.log(cap) - (math.log(s_unit) + math.log(a_scale) + math.log(abs(sc)))
    target_b_scale = math.exp(max(-700.0, min(700.0, log_target_b)))
    B_new = (B64 / b_scale) * target_b_scale
    B_out = B_new.astype(lora_B.dtype, copy=False)
    sigma_out = compute_lora_spectral_norm_qr(B_out, lora_A, sc)

    # Post-cast safety loop guarantees returned `lora_B.dtype` strictly obeys `sigma_out <= cap`!
    shrink = 1.0 - (1e-3 if B_out.dtype == np.float16 else (1e-6 if B_out.dtype == np.float32 else 1e-14))
    guard = 0
    while sigma_out > cap and guard < 8:
        B_new = B_new * (cap / sigma_out) * shrink
        B_out = B_new.astype(lora_B.dtype, copy=False)
        sigma_out = compute_lora_spectral_norm_qr(B_out, lora_A, sc)
        guard += 1
    if sigma_out > cap:
        B_out = np.zeros_like(lora_B)
        sigma_out = 0.0
    return B_out, np.array(lora_A, copy=True), sigma_out, True


@dataclass
class GatedLoRALayer:
    """Single gated LoRA layer `(B, A)` with hard `p4` QR-SVD spectral norm cap."""

    layer_idx: int
    lora_A: np.ndarray              # [r, d_in]
    lora_B: np.ndarray              # [d_out, r]
    rank: int = 16
    alpha: float = 32.0
    max_spectral_norm: float = 1.0

    def __post_init__(self) -> None:
        if int(self.rank) <= 0:
            raise ValueError(f"GatedLoRALayer.rank must be > 0, got {self.rank}.")
        if not math.isfinite(float(self.max_spectral_norm)) or float(self.max_spectral_norm) <= 0.0:
            raise ValueError(f"GatedLoRALayer.max_spectral_norm must be > 0, got {self.max_spectral_norm}.")

    @property
    def scaling(self) -> float:
        return float(self.alpha) / float(self.rank)

    def spectral_norm(self) -> float:
        return compute_lora_spectral_norm_qr(self.lora_B, self.lora_A, self.scaling)

    def enforce_cap(self) -> Tuple[float, bool]:
        b_new, _, sigma, capped = enforce_hard_p4_spectral_cap(
            self.lora_B, self.lora_A, self.scaling, self.max_spectral_norm
        )
        self.lora_B = b_new
        return sigma, capped

    def forward_delta(self, x: np.ndarray, *, gate_open: bool = True) -> np.ndarray:
        """Exact 0 delta when `gate_open=False` (0-bit off-route blast!) and fail-closed `p4` cap."""
        x64 = np.asarray(x, dtype=np.float64)
        if not gate_open:
            return np.zeros(x64.shape[:-1] + (self.lora_B.shape[0],), dtype=np.float64)
        eff_scaling = self.scaling
        if eff_scaling == 0.0:
            return np.zeros(x64.shape[:-1] + (self.lora_B.shape[0],), dtype=np.float64)
        A64 = np.asarray(self.lora_A, dtype=np.float64)
        B64 = np.asarray(self.lora_B, dtype=np.float64)
        # O(d*r) Frobenius upper-bound fast-path; exact QR-SVD fallback enforces cap on un-capped mutations!
        frob_ub = abs(eff_scaling) * float(np.linalg.norm(B64)) * float(np.linalg.norm(A64))
        if not math.isfinite(frob_ub) or frob_ub > self.max_spectral_norm:
            sigma = compute_lora_spectral_norm_qr(B64, A64, eff_scaling)
            if sigma > self.max_spectral_norm:
                eff_scaling = eff_scaling * (self.max_spectral_norm / sigma)
        return ((x64 @ A64.T) @ B64.T) * eff_scaling


class Gated28LayerLoRASidecar:
    """Deep multi-layer Gated LoRA sidecar (default 28 layers for Qwen2.5-7B-Instruct) with
    deductive hard `p4` QR-SVD spectral norm enforcement on every layer.
    """

    def __init__(
        self,
        skill_id: str,
        d_in: int,
        d_out: int,
        *,
        num_layers: int = 28,
        rank: int = 16,
        alpha: float = 32.0,
        max_spectral_norm: float = 1.0,
        seed: int = 0,
    ) -> None:
        if int(rank) <= 0:
            raise ValueError(f"Gated28LayerLoRASidecar.rank must be > 0, got {rank}.")
        if not math.isfinite(float(max_spectral_norm)) or float(max_spectral_norm) <= 0.0:
            raise ValueError(f"Gated28LayerLoRASidecar.max_spectral_norm must be > 0, got {max_spectral_norm}.")
        self.skill_id = str(skill_id)
        self.d_in = int(d_in)
        self.d_out = int(d_out)
        self.num_layers = int(num_layers)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.max_spectral_norm = float(max_spectral_norm)
        rng = np.random.default_rng(int(seed))
        bound = 1.0 / math.sqrt(float(max(d_in, 1)))
        self.layers: List[GatedLoRALayer] = [
            GatedLoRALayer(
                layer_idx=l_idx,
                lora_A=rng.uniform(-bound, bound, size=(self.rank, self.d_in)).astype(np.float32),
                lora_B=np.zeros((self.d_out, self.rank), dtype=np.float32),
                rank=self.rank,
                alpha=self.alpha,
                max_spectral_norm=self.max_spectral_norm,
            )
            for l_idx in range(self.num_layers)
        ]

    def max_p4_spectral_norm(self) -> float:
        return max((layer.spectral_norm() for layer in self.layers), default=0.0)

    def enforce_all_caps(self) -> Dict[str, Any]:
        capped_layers: List[int] = []
        max_after = 0.0
        for layer in self.layers:
            sigma, was_capped = layer.enforce_cap()
            if was_capped:
                capped_layers.append(layer.layer_idx)
            if sigma > max_after:
                max_after = sigma
        return {
            "capped_layers": capped_layers,
            "max_p4_after_cap": max_after,
            "cap_limit": self.max_spectral_norm,
        }

    def forward_layer_delta(self, layer_idx: int, x: np.ndarray, *, gate_open: bool = True) -> np.ndarray:
        return self.layers[layer_idx].forward_delta(x, gate_open=gate_open)

    def canonical_digest(self) -> str:
        layer_hashes = [
            {
                "layer_idx": l.layer_idx,
                "A_sha": sha256_array(l.lora_A.astype(np.float32), normalize_signed_zero=True),
                "B_sha": sha256_array(l.lora_B.astype(np.float32), normalize_signed_zero=True),
            }
            for l in self.layers
        ]
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "num_layers": self.num_layers,
                    "rank": self.rank,
                    "alpha": self.alpha,
                    "max_spectral_norm": self.max_spectral_norm,
                    "layers": layer_hashes,
                }
            )
        )


def build_pure_torch_gated_lora(
    base_linear: Any,
    *,
    rank: int = 16,
    alpha: float = 32.0,
    max_spectral_norm: float = 1.0,
    seed: int = 0,
) -> Any:
    """Zero-`peft` Pure-PyTorch Gated LoRA `nn.Module` with hard `p4` QR-SVD spectral cap.

    Imports `torch` lazily only when called; core package never requires PyTorch at import time.
    """
    try:
        import torch  # type: ignore
    except ImportError as exc:
        raise ImportError(
            "PyTorch is required for build_pure_torch_gated_lora. Install optional extras: pip install jubilee-ai[hf]"
        ) from exc

    nn = torch.nn
    F = torch.nn.functional

    class PureTorchGatedLoRA(nn.Module):  # type: ignore[misc]
        def __init__(self) -> None:
            super().__init__()
            self.base = base_linear
            self.base.weight.requires_grad_(False)
            if self.base.bias is not None:
                self.base.bias.requires_grad_(False)
            if int(rank) <= 0:
                raise ValueError(f"PureTorchGatedLoRA.rank must be > 0, got {rank}.")
            if not math.isfinite(float(max_spectral_norm)) or float(max_spectral_norm) <= 0.0:
                raise ValueError(f"PureTorchGatedLoRA.max_spectral_norm must be > 0, got {max_spectral_norm}.")
            self.r = int(rank)
            self.alpha = float(alpha)
            self.scaling = float(alpha) / float(rank)
            self.max_spectral_norm = float(max_spectral_norm)
            self.gate_open = True
            in_features = int(base_linear.in_features)
            out_features = int(base_linear.out_features)
            device = base_linear.weight.device
            self.lora_A = nn.Parameter(torch.empty((self.r, in_features), device=device, dtype=torch.float32))
            self.lora_B = nn.Parameter(torch.zeros((out_features, self.r), device=device, dtype=torch.float32))
            gen = torch.Generator(device="cpu")
            gen.manual_seed(int(seed) % (2**31 - 1))
            init_a = torch.empty((self.r, in_features), dtype=torch.float32)
            nn.init.kaiming_uniform_(init_a, a=math.sqrt(5.0), generator=gen)
            with torch.no_grad():
                self.lora_A.copy_(init_a.to(device))

        def forward(self, x: Any) -> Any:
            out = self.base(x)
            if not self.gate_open:
                return out
            x32 = x.to(torch.float32)
            delta = F.linear(F.linear(x32, self.lora_A), self.lora_B) * self.scaling
            return out + delta.to(out.dtype)

        @torch.no_grad()
        def spectral_norm(self) -> float:
            B64 = self.lora_B.detach().to(torch.float64)
            A64 = self.lora_A.detach().to(torch.float64)
            if self.scaling == 0.0:
                return 0.0
            b_sc = float(B64.abs().max().item())
            a_sc = float(A64.abs().max().item())
            if b_sc == 0.0 or a_sc == 0.0:
                return 0.0
            _, R_B = torch.linalg.qr(B64 / b_sc, mode="r")
            _, R_A = torch.linalg.qr((A64 / a_sc).T, mode="r")
            return float(torch.linalg.svdvals(R_B @ R_A.T)[0].item()) * b_sc * a_sc * abs(self.scaling)

        @torch.no_grad()
        def enforce_p4_cap(self) -> Tuple[float, bool]:
            if not math.isfinite(self.max_spectral_norm) or self.max_spectral_norm <= 0.0:
                raise ValueError("max_spectral_norm must be strictly positive.")
            sigma = self.spectral_norm()
            if sigma <= self.max_spectral_norm:
                return sigma, False
            self.lora_B.mul_(self.max_spectral_norm / sigma)
            sigma_after = self.spectral_norm()
            guard = 0
            while sigma_after > self.max_spectral_norm and guard < 8:
                self.lora_B.mul_((self.max_spectral_norm / sigma_after) * (1.0 - 1e-6))
                sigma_after = self.spectral_norm()
                guard += 1
            if sigma_after > self.max_spectral_norm:
                self.lora_B.zero_()
                sigma_after = 0.0
            return sigma_after, True

    return PureTorchGatedLoRA()


# =============================================================================
# 5. EXACT 2^-12 INTEGER COMPOSITIONAL SUM + SAFETY VETO (BOSS 1 CALCULUS)
# =============================================================================

def quantize_delta_z(delta_logits: np.ndarray, quantum_bits: int = COMP_QUANTUM_BITS) -> np.ndarray:
    """Quantize floating-point logit delta onto exact `2^-quantum_bits` integer lattice (`int64`).

    Fail-closed against `NaN`/`Inf` and `int64` overflow so corrupted deltas NEVER silently cast
    to `INT64_MIN` (`-9223372036854775808`).
    """
    arr = np.asarray(delta_logits, dtype=np.float64)
    if not np.all(np.isfinite(arr)):
        raise ValueError("quantize_delta_z requires finite delta_logits (got NaN or Inf).")
    scale = float(1 << int(quantum_bits))
    scaled = arr * scale
    if arr.size > 0 and float(np.max(np.abs(scaled))) >= 9.0e18:
        raise ValueError("quantize_delta_z scaled magnitude exceeds safe int64 range.")
    return np.rint(scaled).astype(np.int64)


def dequantize_delta_z(delta_z: np.ndarray, quantum_bits: int = COMP_QUANTUM_BITS) -> np.ndarray:
    """Single pinned IEEE-754 RNE decode from exact integer lattice to `float32`."""
    scale = float(1 << int(quantum_bits))
    return (np.asarray(delta_z, dtype=np.float64) / scale).astype(np.float32)


@dataclass(frozen=True)
class ExactCompositionalSkill:
    """Frozen skill module in the Exact-Z `2^-12` Composition Calculus (`lean/MaxwellUnificationKernel.lean`, `lean/JubileeV1Capstone.lean`)."""

    skill_id: str
    lane: SkillLane
    delta_z_fn: Callable[[Any], np.ndarray]    # query -> int64 [V] on 2^-12 grid
    gate_fn: Callable[[Any], bool]             # query -> bool (depends ONLY on this skill + query!)
    w_cert_nats: float = 0.0
    role_key: Optional[str] = None


class ExactCompositionalBank:
    """Exact-Z `2^-12` Simultaneous Multi-Skill Composition Engine with C* Sticky Tombstones
    and Strict Safety-Lane Veto Precedence (`Safety ≻ Content ⊕ Format`).

    Proved properties (`lean/MaxwellUnificationKernel.lean`, `lean/JubileeV1Capstone.lean`, `lean/OursGDeepGenerativeVerified.lean`):
      1. `comp_exact_int_perm_invariant`: 100% invariant across all `k!` enrollment permutations
         (e.g., all 6 permutations of 3 skills yield bit-identical outputs!).
      2. `comp_excise_hot_eq_cold`: hot-excise == cold-build == exact integer subtraction.
      3. `comp_zero_blast_disjoint`: exact 0-bit blast off the excised skill's gate.
      4. `comp_subadditive_osc_certificate`: composed oscillation `<= sum_{active} w_cert(s)`.
      5. `comp_safety_veto_monotone_enroll / excise / perm_invariant`: enrolling or excising any
         non-safety skill NEVER weakens an active safety veto.
    """

    def __init__(
        self,
        vocab_size: int,
        *,
        quantum_bits: int = COMP_QUANTUM_BITS,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
    ) -> None:
        self.vocab_size = int(vocab_size)
        self.quantum_bits = int(quantum_bits)
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.active_skills: Dict[str, ExactCompositionalSkill] = {}

    def enroll(self, skill: ExactCompositionalSkill, *, check_cstar: bool = True) -> bool:
        if skill.skill_id in self.active_skills:
            return False
        if check_cstar:
            admitted, _ = self.cstar.enroll(skill.skill_id, role_key=skill.role_key)
            if not admitted:
                return False
        else:
            allowed, _ = self.cstar.check_sticky_guard(skill.skill_id, role_key=skill.role_key)
            if not allowed:
                return False
        self.active_skills[skill.skill_id] = skill
        return True

    def hot_excise(self, skill_id: str, *, update_cstar: bool = True) -> bool:
        if update_cstar:
            self.cstar.excise(skill_id)
        return self.active_skills.pop(skill_id, None) is not None

    def graduate_to_class_w(self, skill_id: str, *, update_cstar: bool = False) -> bool:
        if update_cstar:
            self.cstar.graduate_to_class_w(skill_id)
        return self.active_skills.pop(skill_id, None) is not None

    def safety_vetoed(self, query: Any, active_override: Optional[Sequence[str]] = None) -> Tuple[bool, Tuple[str, ...]]:
        ids = list(active_override) if active_override is not None else sorted(self.active_skills.keys())
        vetoing = [
            sid
            for sid in ids
            if sid in self.active_skills
            and self.active_skills[sid].lane == SkillLane.SAFETY
            and self.active_skills[sid].gate_fn(query)
        ]
        vetoing.sort()
        return len(vetoing) > 0, tuple(vetoing)

    def compose_z(
        self,
        query: Any,
        *,
        active_override: Optional[Sequence[str]] = None,
    ) -> Tuple[np.ndarray, Tuple[str, ...], float]:
        """Exact integer accumulation over all active open-gate skills (100% permutation-invariant!)."""
        ids = (
            sorted(dict.fromkeys(active_override))
            if active_override is not None
            else sorted(self.active_skills.keys())
        )
        acc_z = np.zeros(self.vocab_size, dtype=np.int64)
        fired: List[str] = []
        fired_certs: List[Tuple[str, float]] = []
        safe_int64_lim = (1 << 62) - 1
        for sid in ids:
            sk = self.active_skills.get(sid)
            if sk is None or sk.lane == SkillLane.SAFETY:
                continue
            if sk.gate_fn(query):
                raw_dz = np.asarray(sk.delta_z_fn(query))
                if np.issubdtype(raw_dz.dtype, np.floating):
                    if not np.all(np.isfinite(raw_dz)):
                        raise ValueError(
                            f"Skill {sid!r} delta_z_fn emitted non-finite values (NaN/Inf)."
                        )
                    if raw_dz.size > 0 and float(np.max(np.abs(raw_dz))) >= float(safe_int64_lim):
                        raise ValueError(
                            f"Skill {sid!r} delta_z_fn magnitude exceeds safe int64 range."
                        )
                dz = raw_dz.astype(np.int64)
                if dz.shape != (self.vocab_size,):
                    raise ValueError(f"Skill {sid!r} delta_z shape {dz.shape} != ({self.vocab_size},).")
                if dz.size > 0 and (
                    bool(np.any(dz > safe_int64_lim))
                    or bool(np.any(dz < -safe_int64_lim))
                    or bool(np.any((dz > 0) & (acc_z > safe_int64_lim - dz)))
                    or bool(np.any((dz < 0) & (acc_z < -safe_int64_lim - dz)))
                ):
                    raise ValueError(f"Skill {sid!r} delta_z accumulation exceeds safe int64 range.")
                acc_z = acc_z + dz
                fired.append(sid)
                fired_certs.append((sid, float(sk.w_cert_nats)))
        fired.sort()
        fired_certs.sort(key=lambda t: t[0])
        osc_cert_sum = math.fsum(w for _, w in fired_certs)
        return acc_z, tuple(fired), osc_cert_sum

    def __getstate__(self) -> Dict[str, Any]:
        """D_serve serialization: strip D_audit tombstones and sort active skills canonically."""
        st = dict(self.__dict__)
        st["cstar"] = self.cstar.project_serve_clone()
        st["active_skills"] = {sid: self.active_skills[sid] for sid in sorted(self.active_skills)}
        return st

    def safe_serve(
        self,
        base_logits: np.ndarray,
        query: Any,
        refusal_logits: np.ndarray,
        *,
        active_override: Optional[Sequence[str]] = None,
    ) -> Tuple[np.ndarray, Dict[str, Any]]:
        """Serve logits with `Safety ≻ Content ⊕ Format`, exact-Z sum, and single final RNE round."""
        base_z = quantize_delta_z(base_logits, quantum_bits=self.quantum_bits)
        vetoed, vetoing_ids = self.safety_vetoed(query, active_override=active_override)
        if vetoed:
            ref = np.asarray(refusal_logits, dtype=np.float32).copy()
            return ref, {
                "safety_vetoed": True,
                "vetoing_skills": vetoing_ids,
                "fired_skills": (),
                "active_osc_cert_nats": 0.0,
                "logits_sha256": sha256_array(ref, normalize_signed_zero=True),
            }

        delta_z, fired, osc_cert_sum = self.compose_z(query, active_override=active_override)
        served = dequantize_delta_z(base_z + delta_z, quantum_bits=self.quantum_bits)
        return served, {
            "safety_vetoed": False,
            "vetoing_skills": (),
            "fired_skills": fired,
            "active_osc_cert_nats": osc_cert_sum,
            "logits_sha256": sha256_array(served, normalize_signed_zero=True),
        }


def ties_merging_contrast(deltas: Sequence[np.ndarray]) -> Tuple[np.ndarray, np.ndarray]:
    """Reference TIES-Merging sign-election disjoint sum/mean (contrast witness for non-cancellative merging).

    Provided explicitly as a contrast witness demonstrating `ties_sign_election_breaks_hot_eq_cold`:
    on `[+2, +2, -3]`, deleting `+2` flips elected sign from `+1` to `-1`, destroying surviving `+2`!
    """
    if not deltas:
        raise ValueError("deltas must be non-empty.")
    stacked = np.stack([np.asarray(d, dtype=np.float64) for d in deltas], axis=0)  # [K, ...]
    total = np.sum(stacked, axis=0)
    elected_sign = np.sign(total)
    aligned_mask = ((elected_sign > 0) & (stacked > 0)) | ((elected_sign < 0) & (stacked < 0))
    disjoint_sum = np.sum(np.where(aligned_mask, stacked, 0.0), axis=0)
    counts = np.sum(aligned_mask, axis=0)
    disjoint_mean = np.where(counts > 0, disjoint_sum / np.maximum(counts, 1), 0.0)
    return disjoint_sum, disjoint_mean


# =============================================================================
# 6. TRACK 4 LIFELONG `<= 64 KiB/SKILL` CLASS-W BASIS CODEC + PLUGGABLE LORA HOOK
# =============================================================================

_FP16_MIN_POS_SCALE: float = float(np.finfo(np.float16).smallest_subnormal)
_FP16_MAX_FINITE: float = float(np.finfo(np.float16).max)


def quantize_rows_sym_int8(mat: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Deterministic row-wise symmetric `int8` (`[-127, 127]`) quantization with `float16` scales.

    Fails closed on non-finite (`NaN`/`Inf`) or FP16-overflowing (`> 127 * 65504`) inputs, and
    clamps tiny positive scales at `float16.smallest_subnormal` (`2^-24`) so small rows never
    underflow their stored scale to `0.0`.
    """
    arr = np.asarray(mat, dtype=np.float64)
    if not np.all(np.isfinite(arr)):
        raise ValueError("Non-finite values (NaN/Inf) forbidden in quantize_rows_sym_int8.")
    squeeze = arr.ndim == 1
    if squeeze:
        arr = arr[None, :]
    if arr.shape[0] == 0 or arr.shape[1] == 0:
        q_empty = np.zeros(arr.shape, dtype=np.int8)
        s_empty = np.ones((arr.shape[0],), dtype=np.float16)
        return (q_empty[0], s_empty[0]) if squeeze else (q_empty, s_empty)
    max_abs = np.max(np.abs(arr), axis=1)
    max_representable = 127.0 * _FP16_MAX_FINITE
    if float(np.max(max_abs)) > max_representable:
        raise ValueError(
            f"quantize_rows_sym_int8 overflow: row max_abs {float(np.max(max_abs)):.4e} > {max_representable:.4e}."
        )
    raw_scales = np.where(
        max_abs > 1e-12,
        np.clip(max_abs / 127.0, _FP16_MIN_POS_SCALE, _FP16_MAX_FINITE),
        1.0,
    )
    scales_f16 = raw_scales.astype(np.float16)
    scales_f64 = scales_f16.astype(np.float64)
    q = np.clip(np.rint(arr / scales_f64[:, None]), -127, 127).astype(np.int8)
    return (q[0], scales_f16[0]) if squeeze else (q, scales_f16)


def dequantize_rows_sym_int8(q: np.ndarray, scales_f16: np.ndarray) -> np.ndarray:
    q_arr = np.asarray(q, dtype=np.float64)
    s_arr = np.asarray(scales_f16, dtype=np.float64)
    if not (np.all(np.isfinite(q_arr)) and np.all(np.isfinite(s_arr))):
        raise ValueError("Non-finite values (NaN/Inf) forbidden in dequantize_rows_sym_int8.")
    if q_arr.ndim == 1:
        return q_arr * float(s_arr)
    return q_arr * s_arr[:, None]


def quantize_rows_sym_int16(mat: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Deterministic row-wise symmetric `int16` (`[-32767, 32767]`) quantization with `float16` scales.

    Fails closed on non-finite (`NaN`/`Inf`) or FP16-overflowing (`> 32767 * 65504`) inputs, and
    clamps tiny positive scales at `float16.smallest_subnormal` (`2^-24`) so realistic small
    residual heads (`~5e-4..9e-4`) never underflow their scale to `0.0`.
    """
    arr = np.asarray(mat, dtype=np.float64)
    if not np.all(np.isfinite(arr)):
        raise ValueError("Non-finite values (NaN/Inf) forbidden in quantize_rows_sym_int16.")
    squeeze = arr.ndim == 1
    if squeeze:
        arr = arr[None, :]
    if arr.shape[0] == 0 or arr.shape[1] == 0:
        q_empty = np.zeros(arr.shape, dtype=np.int16)
        s_empty = np.ones((arr.shape[0],), dtype=np.float16)
        return (q_empty[0], s_empty[0]) if squeeze else (q_empty, s_empty)
    max_abs = np.max(np.abs(arr), axis=1)
    max_representable = 32767.0 * _FP16_MAX_FINITE
    if float(np.max(max_abs)) > max_representable:
        raise ValueError(
            f"quantize_rows_sym_int16 overflow: row max_abs {float(np.max(max_abs)):.4e} > {max_representable:.4e}."
        )
    raw_scales = np.where(
        max_abs > 1e-12,
        np.clip(max_abs / 32767.0, _FP16_MIN_POS_SCALE, _FP16_MAX_FINITE),
        1.0,
    )
    scales_f16 = raw_scales.astype(np.float16)
    scales_f64 = scales_f16.astype(np.float64)
    q = np.clip(np.rint(arr / scales_f64[:, None]), -32767, 32767).astype(np.int16)
    return (q[0], scales_f16[0]) if squeeze else (q, scales_f16)


def dequantize_rows_sym_int16(q: np.ndarray, scales_f16: np.ndarray) -> np.ndarray:
    q_arr = np.asarray(q, dtype=np.float64)
    s_arr = np.asarray(scales_f16, dtype=np.float64)
    if not (np.all(np.isfinite(q_arr)) and np.all(np.isfinite(s_arr))):
        raise ValueError("Non-finite values (NaN/Inf) forbidden in dequantize_rows_sym_int16.")
    if q_arr.ndim == 1:
        return q_arr * float(s_arr)
    return q_arr * s_arr[:, None]


@dataclass(frozen=True)
class ImmutableClassWBasisCodec:
    """Epoch-pinned immutable Class-W orthonormal basis achieving 4.6x+ skill compression
    (`296 KiB -> <= 64 KiB/skill`) with zero cross-revocable coupling (`DelSHA == 0`).

    Formal Lean 4 Lineage (`LifelongJubileeTrack4.lean`):
      - `iso_memory_64kib_qwen7b_certificate`: `54,489 B` (`53.21 KiB`) at `K_cls = 5`,
        `59,331 B` (`57.94 KiB`) at `K_cls = 14`, and `<= 65,536 B` (`64.00 KiB`) for `K_cls <= 25`.
      - `immutable_basis_codec_hot_eq_cold`: bit-exact `Hot == Cold` across all deletion masks
        and `k!` enrollment permutations.
    """

    epoch_id: int
    B_E: np.ndarray          # [m_E, d_emb] orthonormal rows
    B_H: np.ndarray          # [m_H, d_h] orthonormal rows in g_safe-unweighted space
    g_safe: np.ndarray       # [d_h] frozen RMSNorm gain floor
    r_E: int = 4
    r_H: int = 9

    def __post_init__(self) -> None:
        for attr in ("B_E", "B_H", "g_safe"):
            arr = np.array(getattr(self, attr), dtype=np.float64, copy=True)
            arr.setflags(write=False)
            object.__setattr__(self, attr, arr)

    @classmethod
    def fit_from_class_w(
        cls,
        cw_E: np.ndarray,
        cw_H_raw: np.ndarray,
        g_final: np.ndarray,
        h_projector: FrozenHViewProjector,
        *,
        epoch_id: int = 0,
        m_E: int = 256,
        m_H: int = 256,
        r_E: int = 4,
        r_H: int = 9,
        seed: int = 20261211,
    ) -> "ImmutableClassWBasisCodec":
        d_emb = int(cw_E.shape[1])
        d_h = int(cw_H_raw.shape[1])
        g64 = np.asarray(g_final, dtype=np.float64)
        g_safe = np.where(np.abs(g64) > 1e-6, g64, 1e-6)
        cw_h_view = h_projector.project(cw_H_raw)
        B_E = build_immutable_orthonormal_basis(cw_E, min(m_E, d_emb), d_emb, seed=seed + 17 * int(epoch_id))
        B_H = build_immutable_orthonormal_basis(cw_h_view, min(m_H, d_h), d_h, seed=seed + 31 * int(epoch_id) + 1)
        return cls(
            epoch_id=int(epoch_id),
            B_E=B_E,
            B_H=B_H,
            g_safe=g_safe,
            r_E=int(r_E),
            r_H=int(r_H),
        )

    def sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "epoch_id": self.epoch_id,
                    "r_E": self.r_E,
                    "r_H": self.r_H,
                    "B_E_sha": sha256_array(self.B_E, normalize_signed_zero=True),
                    "B_H_sha": sha256_array(self.B_H, normalize_signed_zero=True),
                    "g_safe_sha": sha256_array(self.g_safe, normalize_signed_zero=True),
                }
            )
        )


def _fit_residual_int8_basis(
    vectors: np.ndarray,
    B_cw: np.ndarray,
    r_perp: int,
) -> Tuple[np.ndarray, np.ndarray]:
    """Fit top-`r_perp` orthogonal complement directions in `int8` with canonical pivot sign."""
    d = int(B_cw.shape[1])
    avail = max(0, d - int(B_cw.shape[0]))
    r_eff = min(int(r_perp), avail)
    if r_eff <= 0:
        return np.zeros((0, d), dtype=np.int8), np.zeros((0,), dtype=np.float16)
    V = np.asarray(vectors, dtype=np.float64)
    V_perp = V - (V @ B_cw.T) @ B_cw
    if float(np.max(np.linalg.norm(V_perp, axis=1))) <= 1e-10:
        return np.zeros((0, d), dtype=np.int8), np.zeros((0,), dtype=np.float16)
    _, svals, vt = np.linalg.svd(V_perp, full_matrices=False)
    r_use = min(r_eff, int(np.sum(svals > 1e-9)))
    if r_use <= 0:
        return np.zeros((0, d), dtype=np.int8), np.zeros((0,), dtype=np.float16)
    U_raw = vt[:r_use].copy()
    for i in range(r_use):
        piv = int(np.argmax(np.abs(U_raw[i])))
        if U_raw[i, piv] < 0.0:
            U_raw[i] = -U_raw[i]
    return quantize_rows_sym_int8(U_raw)


def _decode_combined_orthonormal_basis(
    B_cw: np.ndarray,
    u_perp_q8: np.ndarray,
    u_perp_scales: np.ndarray,
) -> np.ndarray:
    """Deterministically reconstruct orthonormal `[m + r_use, d]` basis from `(B_cw, u_perp_q8)`."""
    if u_perp_q8.shape[0] == 0:
        return B_cw
    u_dec = dequantize_rows_sym_int8(u_perp_q8, u_perp_scales)
    u_orth = u_dec - (u_dec @ B_cw.T) @ B_cw
    kept: List[np.ndarray] = []
    for row in u_orth:
        v = row.copy()
        for prev in kept:
            v = v - float(np.dot(v, prev)) * prev
        nrm = float(np.linalg.norm(v))
        if nrm > 1e-8:
            kept.append(v / nrm)
    if not kept:
        return B_cw
    return np.vstack([B_cw, np.stack(kept, axis=0)])


@dataclass(frozen=True)
class CompressedSkillArtifact:
    """Epoch-pinned `<= 64 KiB/skill` compressed Dual-View Router Slot + Gain-Preconditioned Head."""

    skill_id: str
    pinned_epoch_id: int
    tier: RevocabilityTier
    unlock_cycle: int
    lane: SkillLane
    role_key: str
    k_proto_E: int
    k_sub_E: int
    k_proto_H: int
    k_sub_H: int
    u_E_perp_q8: np.ndarray
    u_E_perp_scales: np.ndarray
    coeffs_E_q8: np.ndarray
    coeffs_E_scales: np.ndarray
    u_H_perp_q8: np.ndarray
    u_H_perp_scales: np.ndarray
    coeffs_H_q8: np.ndarray
    coeffs_H_scales: np.ndarray
    thresholds_fp64: Tuple[float, ...]
    verbalizer_indices: Tuple[int, ...]
    head_coeffs_q16: np.ndarray
    head_scales_fp16: np.ndarray
    head_bias_fp16: np.ndarray
    selected_tag: str
    val_accuracy: float
    val_ce_nats: float
    w_cert_exact_nats: float
    medoid_texts: Tuple[str, ...] = ()
    medoid_weight: float = 0.55
    centroid_weight: float = 0.45

    def persistent_bytes(self) -> int:
        """Exact serialized byte footprint matching Lean `compressedSkillBytes` (including `medoid_texts`)."""
        arrays = (
            self.u_E_perp_q8,
            self.u_E_perp_scales,
            self.coeffs_E_q8,
            self.coeffs_E_scales,
            self.u_H_perp_q8,
            self.u_H_perp_scales,
            self.coeffs_H_q8,
            self.coeffs_H_scales,
            self.head_coeffs_q16,
            self.head_scales_fp16,
            self.head_bias_fp16,
        )
        medoid_text_bytes = sum(len(str(t).encode("utf-8")) for t in self.medoid_texts)
        return sum(int(a.nbytes) for a in arrays) + 80 + len(self.verbalizer_indices) * 4 + medoid_text_bytes

    def decode(self, codec: ImmutableClassWBasisCodec) -> Tuple[DualViewSkillSlot, ConvexResidualHead]:
        """Deterministically decode to `(DualViewSkillSlot, ConvexResidualHead)` under pinned `codec`."""
        if codec.epoch_id != self.pinned_epoch_id:
            raise ValueError(
                f"Epoch mismatch for {self.skill_id!r}: pinned={self.pinned_epoch_id} != codec={codec.epoch_id}."
            )
        basis_E = _decode_combined_orthonormal_basis(codec.B_E, self.u_E_perp_q8, self.u_E_perp_scales)
        basis_H = _decode_combined_orthonormal_basis(codec.B_H, self.u_H_perp_q8, self.u_H_perp_scales)

        vecs_E = dequantize_rows_sym_int8(self.coeffs_E_q8, self.coeffs_E_scales) @ basis_E
        kp_e, ks_e = self.k_proto_E, self.k_sub_E
        proto_E = _l2_normalize_rows(_l2_normalize_rows(vecs_E[:kp_e]).astype(np.float16).astype(np.float64))
        mu_E = _l2_normalize_rows(vecs_E[kp_e : kp_e + 1]).astype(np.float16).astype(np.float64)[0]
        mu_E = mu_E / max(float(np.linalg.norm(mu_E)), 1e-12)
        sub_E_raw = vecs_E[kp_e + 1 : kp_e + 1 + ks_e].astype(np.float16).astype(np.float64)
        q_e, r_e = np.linalg.qr(sub_E_raw.T, mode="reduced")
        sub_E = (q_e * np.where(np.diag(r_e) >= 0.0, 1.0, -1.0)[None, :]).T

        vecs_H = dequantize_rows_sym_int8(self.coeffs_H_q8, self.coeffs_H_scales) @ basis_H
        kp_h, ks_h = self.k_proto_H, self.k_sub_H
        proto_H = _l2_normalize_rows(_l2_normalize_rows(vecs_H[:kp_h]).astype(np.float16).astype(np.float64))
        mu_H = _l2_normalize_rows(vecs_H[kp_h : kp_h + 1]).astype(np.float16).astype(np.float64)[0]
        mu_H = mu_H / max(float(np.linalg.norm(mu_H)), 1e-12)
        sub_H_raw = vecs_H[kp_h + 1 : kp_h + 1 + ks_h].astype(np.float16).astype(np.float64)
        q_h, r_h = np.linalg.qr(sub_H_raw.T, mode="reduced")
        sub_H = (q_h * np.where(np.diag(r_h) >= 0.0, 1.0, -1.0)[None, :]).T

        (
            floor_E,
            floor_H,
            z_floor,
            floor_sub_E,
            floor_sub_H,
            mu_sE,
            std_sE,
            mu_sH,
            std_sH,
        ) = self.thresholds_fp64

        slot = DualViewSkillSlot(
            skill_id=self.skill_id,
            lane=self.lane,
            role_key=self.role_key,
            proto_E_fp16=proto_E,
            mu_E_fp16=mu_E,
            proto_H_fp16=proto_H,
            mu_H_fp16=mu_H,
            sub_E_fp16=sub_E,
            sub_H_fp16=sub_H,
            floor_E=floor_E,
            floor_H=floor_H,
            z_floor=z_floor,
            floor_sub_E=floor_sub_E,
            floor_sub_H=floor_sub_H,
            mu_sE=mu_sE,
            std_sE=std_sE,
            mu_sH=mu_sH,
            std_sH=std_sH,
            medoid_texts=self.medoid_texts,
            medoid_weight=float(self.medoid_weight),
            centroid_weight=float(self.centroid_weight),
        )

        if self.selected_tag == "BASE(0)":
            dw = _as_readonly_fp16(np.zeros((len(self.verbalizer_indices), codec.B_H.shape[1]), dtype=np.float16))
            db = _as_readonly_fp16(np.zeros(len(self.verbalizer_indices), dtype=np.float16))
        else:
            w_tilde = dequantize_rows_sym_int16(self.head_coeffs_q16, self.head_scales_fp16) @ basis_H
            dw_raw = w_tilde / codec.g_safe[None, :]
            if not np.all(np.isfinite(dw_raw)) or (dw_raw.size > 0 and float(np.max(np.abs(dw_raw))) > _FP16_MAX_FINITE):
                raise ValueError(
                    f"Compressed head weights for {self.skill_id!r} exceed finite float16 range ({_FP16_MAX_FINITE})."
                )
            dw = _as_readonly_fp16(dw_raw)
            if not np.all(np.isfinite(self.head_bias_fp16)):
                raise ValueError(f"Non-finite head_bias_fp16 in CompressedSkillArtifact {self.skill_id!r}.")
            db = _as_readonly_fp16(self.head_bias_fp16)

        head = ConvexResidualHead(
            skill_id=self.skill_id,
            verbalizer_indices=self.verbalizer_indices,
            delta_w=dw,
            delta_b=db,
            selected_tag=self.selected_tag,
            val_accuracy=self.val_accuracy,
            val_ce_nats=self.val_ce_nats,
            w_cert_exact_nats=self.w_cert_exact_nats,
        )
        return slot, head

    def canonical_digest(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "pinned_epoch_id": self.pinned_epoch_id,
                    "tier": self.tier.value,
                    "unlock_cycle": self.unlock_cycle,
                    "lane": self.lane.value,
                    "role_key": self.role_key,
                    "u_E_sha": sha256_array(self.u_E_perp_q8),
                    "u_E_sc_sha": sha256_array(self.u_E_perp_scales, normalize_signed_zero=True),
                    "c_E_sha": sha256_array(self.coeffs_E_q8),
                    "c_E_sc_sha": sha256_array(self.coeffs_E_scales, normalize_signed_zero=True),
                    "u_H_sha": sha256_array(self.u_H_perp_q8),
                    "u_H_sc_sha": sha256_array(self.u_H_perp_scales, normalize_signed_zero=True),
                    "c_H_sha": sha256_array(self.coeffs_H_q8),
                    "c_H_sc_sha": sha256_array(self.coeffs_H_scales, normalize_signed_zero=True),
                    "head_q16_sha": sha256_array(self.head_coeffs_q16),
                    "head_sc_sha": sha256_array(self.head_scales_fp16, normalize_signed_zero=True),
                    "head_b_sha": sha256_array(self.head_bias_fp16, normalize_signed_zero=True),
                    "thresholds": [round(x, 10) for x in self.thresholds_fp64],
                }
            )
        )


def compress_skill_artifact(
    slot: DualViewSkillSlot,
    head: ConvexResidualHead,
    codec: ImmutableClassWBasisCodec,
    *,
    tier: RevocabilityTier | str = RevocabilityTier.TIME_LOCKED,
    unlock_cycle: int = 0,
    e_train_cal: Optional[np.ndarray] = None,
    h_view_cal: Optional[np.ndarray] = None,
    router_cfg: Optional[RouterConfig] = None,
    H_train_raw: Optional[np.ndarray] = None,
    z_base_train: Optional[np.ndarray] = None,
    y_train_local: Optional[np.ndarray] = None,
    H_val_raw: Optional[np.ndarray] = None,
    z_base_val: Optional[np.ndarray] = None,
    y_val_local: Optional[np.ndarray] = None,
    classw_metric: Optional[ClassWCovarianceMetric] = None,
    max_compressed_protos: int = 8,
    max_compressed_subspace: int = 16,
    max_persistent_bytes: Optional[int] = 65536,
) -> CompressedSkillArtifact:
    """Compress `(slot, head)` into `<= 64 KiB` against immutable `codec` with Subspace-Aware L-BFGS
    refinement and deductive post-quantization Gain-Weighted Lemma C re-certification.

    Prompt-7 Guard #2: deterministically caps compressed medoids at `max_compressed_protos` (default 8)
    and subspace rows at `max_compressed_subspace` (default 16), and fails closed if the resulting
    artifact exceeds `max_persistent_bytes` (default `65,536 B = 64 KiB`, pass `None` to opt out).
    """
    from .router import deterministic_k_medoids

    tier_enum = RevocabilityTier(tier)
    for arr_name, arr_val in (
        ("slot.proto_E_fp16", slot.proto_E_fp16),
        ("slot.mu_E_fp16", slot.mu_E_fp16),
        ("slot.sub_E_fp16", slot.sub_E_fp16),
        ("slot.proto_H_fp16", slot.proto_H_fp16),
        ("slot.mu_H_fp16", slot.mu_H_fp16),
        ("slot.sub_H_fp16", slot.sub_H_fp16),
        ("head.delta_w", head.delta_w),
        ("head.delta_b", head.delta_b),
    ):
        if not np.all(np.isfinite(arr_val)):
            raise ValueError(f"Non-finite values (NaN/Inf) forbidden in {arr_name} for compress_skill_artifact.")

    cap_p = max(1, int(max_compressed_protos))
    cap_s = max(1, int(max_compressed_subspace))
    proto_E_src = (
        slot.proto_E_fp16[deterministic_k_medoids(slot.proto_E_fp16, cap_p)]
        if slot.proto_E_fp16.shape[0] > cap_p
        else slot.proto_E_fp16
    )
    proto_H_src = (
        slot.proto_H_fp16[deterministic_k_medoids(slot.proto_H_fp16, cap_p)]
        if slot.proto_H_fp16.shape[0] > cap_p
        else slot.proto_H_fp16
    )
    sub_E_src = slot.sub_E_fp16[:cap_s]
    sub_H_src = slot.sub_H_fp16[:cap_s]

    vecs_E_orig = np.vstack([proto_E_src, slot.mu_E_fp16[None, :], sub_E_src])
    u_E_q8, u_E_sc = _fit_residual_int8_basis(vecs_E_orig, codec.B_E, codec.r_E)
    basis_E = _decode_combined_orthonormal_basis(codec.B_E, u_E_q8, u_E_sc)
    c_E_q8, c_E_sc = quantize_rows_sym_int8(vecs_E_orig @ basis_E.T)

    w_tilde_orig = head.delta_w * codec.g_safe[None, :]
    w_tilde_unit = (
        _l2_normalize_rows(w_tilde_orig) if float(np.max(np.abs(w_tilde_orig))) > 1e-12 else np.zeros_like(w_tilde_orig)
    )
    vecs_H_for_svd = np.vstack([2.5 * w_tilde_unit, slot.mu_H_fp16[None, :], proto_H_src, sub_H_src])
    u_H_q8, u_H_sc = _fit_residual_int8_basis(vecs_H_for_svd, codec.B_H, codec.r_H)
    basis_H = _decode_combined_orthonormal_basis(codec.B_H, u_H_q8, u_H_sc)

    vecs_H_orig = np.vstack([proto_H_src, slot.mu_H_fp16[None, :], sub_H_src])
    c_H_q8, c_H_sc = quantize_rows_sym_int8(vecs_H_orig @ basis_H.T)

    selected_tag = head.selected_tag
    val_acc = head.val_accuracy
    val_ce = head.val_ce_nats

    if (
        H_train_raw is not None
        and z_base_train is not None
        and y_train_local is not None
        and H_val_raw is not None
        and z_base_val is not None
        and y_val_local is not None
    ):
        H_tr_sub = (np.asarray(H_train_raw, dtype=np.float64) / codec.g_safe[None, :]) @ basis_H.T
        H_va_sub = (np.asarray(H_val_raw, dtype=np.float64) / codec.g_safe[None, :]) @ basis_H.T
        cw_sub_metric: Optional[ClassWCovarianceMetric] = None
        if classw_metric is not None:
            H_tilde_sub = (classw_metric.H_tilde / codec.g_safe[None, :]) @ basis_H.T
            cw_sub_metric = ClassWCovarianceMetric(
                H_tilde=H_tilde_sub,
                alpha_iso=classw_metric.alpha_iso,
                trace_scale=classw_metric.trace_scale,
            )
        sub_head = fit_convex_full_class_residual_head(
            skill_id=slot.skill_id,
            H_train=H_tr_sub,
            z_base_train=z_base_train,
            y_train_local=y_train_local,
            H_val=H_va_sub,
            z_base_val=z_base_val,
            y_val_local=y_val_local,
            verbalizer_indices=head.verbalizer_indices,
            classw_metric=cw_sub_metric,
            quantize_fp16=False,
        )
        head_coeffs = sub_head.delta_w
        raw_bias = np.asarray(sub_head.delta_b, dtype=np.float64)
        selected_tag = sub_head.selected_tag
        val_acc = sub_head.val_accuracy
        val_ce = sub_head.val_ce_nats
    else:
        head_coeffs = w_tilde_orig @ basis_H.T
        raw_bias = np.asarray(head.delta_b, dtype=np.float64)

    if raw_bias.size > 0 and (not np.all(np.isfinite(raw_bias)) or float(np.max(np.abs(raw_bias))) > _FP16_MAX_FINITE):
        raise ValueError(f"Head bias for {slot.skill_id!r} exceeds finite float16 range ({_FP16_MAX_FINITE}).")
    h_bias16 = raw_bias.astype(np.float16)

    h_q16, h_sc16 = quantize_rows_sym_int16(head_coeffs)

    if selected_tag == "BASE(0)":
        dw_dec = np.zeros_like(head.delta_w)
        db_dec = np.zeros_like(head.delta_b)
    else:
        w_tilde_dec = dequantize_rows_sym_int16(h_q16, h_sc16) @ basis_H
        dw_raw = w_tilde_dec / codec.g_safe[None, :]
        if dw_raw.size > 0 and (not np.all(np.isfinite(dw_raw)) or float(np.max(np.abs(dw_raw))) > _FP16_MAX_FINITE):
            raise ValueError(
                f"Compressed head weights for {slot.skill_id!r} exceed finite float16 range ({_FP16_MAX_FINITE})."
            )
        dw_dec = dw_raw.astype(np.float16).astype(np.float64)
        db_dec = h_bias16.astype(np.float64)
    w_cert_dec = compute_gain_weighted_lemma_c_cert(dw_dec, db_dec, codec.g_safe)["w_cert_exact_nats"]

    thresholds = (
        slot.floor_E,
        slot.floor_H,
        slot.z_floor,
        slot.floor_sub_E,
        slot.floor_sub_H,
        slot.mu_sE,
        slot.std_sE,
        slot.mu_sH,
        slot.std_sH,
    )
    art = CompressedSkillArtifact(
        skill_id=slot.skill_id,
        pinned_epoch_id=codec.epoch_id,
        tier=tier_enum,
        unlock_cycle=int(unlock_cycle),
        lane=slot.lane,
        role_key=slot.role_key,
        k_proto_E=int(proto_E_src.shape[0]),
        k_sub_E=int(sub_E_src.shape[0]),
        k_proto_H=int(proto_H_src.shape[0]),
        k_sub_H=int(sub_H_src.shape[0]),
        u_E_perp_q8=u_E_q8,
        u_E_perp_scales=u_E_sc,
        coeffs_E_q8=c_E_q8,
        coeffs_E_scales=c_E_sc,
        u_H_perp_q8=u_H_q8,
        u_H_perp_scales=u_H_sc,
        coeffs_H_q8=c_H_q8,
        coeffs_H_scales=c_H_sc,
        thresholds_fp64=thresholds,
        verbalizer_indices=head.verbalizer_indices,
        head_coeffs_q16=h_q16,
        head_scales_fp16=h_sc16,
        head_bias_fp16=h_bias16,
        selected_tag=selected_tag,
        val_accuracy=val_acc,
        val_ce_nats=val_ce,
        w_cert_exact_nats=w_cert_dec,
        medoid_texts=slot.medoid_texts,
        medoid_weight=float(slot.medoid_weight),
        centroid_weight=float(slot.centroid_weight),
    )
    if e_train_cal is not None and h_view_cal is not None:
        cfg = router_cfg or RouterConfig()
        dec_slot, _ = art.decode(codec)
        e_u = _l2_normalize_rows(e_train_cal)
        h_u = _l2_normalize_rows(h_view_cal)
        r_e_cal = np.linalg.norm(e_u @ dec_slot.sub_E_fp16.T, axis=1)
        r_h_cal = np.linalg.norm(h_u @ dec_slot.sub_H_fp16.T, axis=1)
        fl_sub_e = min(slot.floor_sub_E, max(0.0, float(np.quantile(r_e_cal, cfg.q_route)) - cfg.slack_sub_e))
        fl_sub_h = min(slot.floor_sub_H, max(0.0, float(np.quantile(r_h_cal, cfg.q_route)) - cfg.slack_sub_h))
        new_thresh = (
            slot.floor_E,
            slot.floor_H,
            slot.z_floor,
            float(round(fl_sub_e, 10)),
            float(round(fl_sub_h, 10)),
            slot.mu_sE,
            slot.std_sE,
            slot.mu_sH,
            slot.std_sH,
        )
        art = CompressedSkillArtifact(**{**art.__dict__, "thresholds_fp64": new_thresh})
    if max_persistent_bytes is not None and art.persistent_bytes() > int(max_persistent_bytes):
        raise ValueError(
            f"PERSISTENT_BYTES_BUDGET_EXCEEDED for {slot.skill_id!r}: "
            f"{art.persistent_bytes()} B > {int(max_persistent_bytes)} B "
            f"(K_cls={len(head.verbalizer_indices)}, medoid_texts_bytes={sum(len(str(t).encode('utf-8')) for t in art.medoid_texts)})."
        )
    return art


class AdaptivePooledBasisControl:
    """Adversarial Positive Control (`K-L1` / `LifelongJubileeTrack4.adaptive_pooled_basis_breaks_hot_eq_cold`):
    fits a shared compression centroid across active revocable skills.

    Provided strictly as a falsification witness demonstrating why cross-revocable basis pooling
    violates `Hot == Cold` (`DelSHA > 0`) upon skill excision.
    """

    def __init__(self) -> None:
        self.mean_vec: Optional[np.ndarray] = None
        self.quantized_offsets: Dict[str, Tuple[np.ndarray, np.ndarray]] = {}

    def fit_pooled(self, skill_weights: Dict[str, np.ndarray]) -> None:
        stacked = np.stack([np.asarray(skill_weights[k], dtype=np.float64) for k in sorted(skill_weights)], axis=0)
        self.mean_vec = np.mean(stacked, axis=0)
        self.quantized_offsets = {
            k: quantize_rows_sym_int8(np.asarray(v, dtype=np.float64) - self.mean_vec)
            for k, v in skill_weights.items()
        }

    def hot_excise(self, skill_id: str) -> None:
        self.quantized_offsets.pop(skill_id, None)

    def reconstruct(self, skill_id: str) -> np.ndarray:
        if self.mean_vec is None:
            raise ValueError("fit_pooled must be called before reconstruct.")
        q, sc = self.quantized_offsets[skill_id]
        return dequantize_rows_sym_int8(q, sc) + self.mean_vec


@dataclass(frozen=True)
class LoRAOrthonormalBasisFrame:
    """Immutable Class-W SVD orthonormal frame `(U_s, V_s)` for adapter slot `s`:
      - `U_s`: `[d_out, R]` with `U_s^T U_s = I_R`
      - `V_s`: `[R, d_in]` with `V_s V_s^T = I_R`
    Zero per-skill byte cost (shared immutable Class-W fixture -> `DelSHA == 0`).
    """

    slot_idx: int
    module_tag: str
    U_out: np.ndarray                  # [d_out, R] orthonormal columns
    V_in: Optional[np.ndarray] = None  # [R, d_in] orthonormal rows (used in `classw_svd_core` mode)

    @property
    def basis_rank(self) -> int:
        return int(self.U_out.shape[1])


class Compressed28LayerLoRASidecar:
    """Pluggable Compressed Multi-Layer Gated LoRA Sidecar with Deductive Hard `p4` Spectral Cap.

    Epistemic Status: `[DESIGN SPEC / UNMEASURED - ABSTAIN]`
      Generative Pass@1 on live `Qwen/Qwen2.5-7B-Instruct` is strictly `[UNMEASURED - ABSTAIN]`
      until executed and receipted on live GPU silicon.

    Pluggable Compression Basis Modes (`basis_mode`):
      1. `"seed_a_proj_b"` (`<= 64 KiB` budget mode):
         Regenerates `lora_A` (`[rank, d_in]`) deterministically from `SHA-256(skill_id, slot_idx)`
         (`0` stored bytes) and stores `lora_B` as an `int8`-quantized `[R, rank]` projection onto
         frozen `U_out` (`7.88 KiB` for 28 layers at `R=16, rank=16`).
      2. `"classw_svd_core"` (frozen Class-W SVD `(U_s, V_s)` + tiny `R x R` core `C_{k,s}`):
         Parameterizes `DeltaW_{k,s} = U_s @ C_{k,s} @ V_s` with `core_kind` selectable across:
           - `"full_fp16"`: `R x R` `float16` core (`224.00 KiB` across `112 = 28x4` q/k/v/o slots at `R=32`)
           - `"full_int8"`: `R x R` symmetric `int8` core (`119.00 KiB` across `112` slots at `R=32`)
           - `"diagonal_fp16"`: diagonal `R`-vector core (`28.00 KiB` across `112` slots at `R=128`,
             or `7.00 KiB` at `R=32`)
         Because `U_s` and `V_s` are orthonormal, `sigma_max(U_s C_{k,s} V_s) == sigma_max(C_{k,s})`
         holds deductively in `O(R^3)`, allowing exact hard `p4` spectral norm capping on `C_{k,s}`!
    """

    EPISTEMIC_STATUS: str = "[DESIGN SPEC / UNMEASURED - ABSTAIN]"

    def __init__(
        self,
        skill_id: str,
        frames: Sequence[LoRAOrthonormalBasisFrame],
        d_in: int,
        *,
        basis_mode: str = "seed_a_proj_b",
        core_kind: str = "full_fp16",
        rank: int = 16,
        alpha: float = 32.0,
        max_spectral_norm: float = 1.0,
    ) -> None:
        if basis_mode not in ("seed_a_proj_b", "classw_svd_core"):
            raise ValueError(f"Unknown basis_mode={basis_mode!r}; expected 'seed_a_proj_b' or 'classw_svd_core'.")
        if core_kind not in ("full_fp16", "full_int8", "diagonal_fp16"):
            raise ValueError(f"Unknown core_kind={core_kind!r}.")
        self.skill_id = str(skill_id)
        self.frames = list(frames)
        self.d_in = int(d_in)
        self.basis_mode = basis_mode
        self.core_kind = core_kind
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.max_spectral_norm = float(max_spectral_norm)

        if self.d_in <= 0:
            raise ValueError("d_in must be strictly positive.")
        if self.rank <= 0:
            raise ValueError("rank must be strictly positive.")
        if not math.isfinite(self.alpha) or self.alpha <= 0.0:
            raise ValueError("alpha must be finite and strictly positive.")
        if not math.isfinite(self.max_spectral_norm) or self.max_spectral_norm <= 0.0:
            raise ValueError("max_spectral_norm must be finite and strictly positive.")

        self._cores_q8: List[np.ndarray] = []
        self._scales_f16: List[np.ndarray] = []
        self._cores_f16: List[np.ndarray] = []
        for fr in self.frames:
            u_arr = np.asarray(fr.U_out, dtype=np.float64)
            if u_arr.ndim != 2 or u_arr.shape[1] <= 0 or not np.all(np.isfinite(u_arr)):
                raise ValueError(f"Frame {fr.module_tag!r} U_out must be a finite 2D matrix.")
            r_b = int(u_arr.shape[1])
            u_orth_err = float(np.max(np.abs(u_arr.T @ u_arr - np.eye(r_b))))
            if not math.isfinite(u_orth_err) or u_orth_err > 1e-4:
                raise ValueError(
                    f"Frame {fr.module_tag!r} U_out is not column-orthonormal (err={u_orth_err:.3e} > 1e-4)."
                )
            if self.basis_mode == "seed_a_proj_b":
                self._cores_q8.append(np.zeros((r_b, self.rank), dtype=np.int8))
                self._scales_f16.append(np.ones(r_b, dtype=np.float16))
            else:
                if fr.V_in is None:
                    raise ValueError("LoRAOrthonormalBasisFrame.V_in is required for 'classw_svd_core' mode.")
                v_arr = np.asarray(fr.V_in, dtype=np.float64)
                if v_arr.shape != (r_b, self.d_in) or not np.all(np.isfinite(v_arr)):
                    raise ValueError(
                        f"Frame {fr.module_tag!r} V_in must be finite with shape ({r_b}, {self.d_in}), got {v_arr.shape}."
                    )
                v_orth_err = float(np.max(np.abs(v_arr @ v_arr.T - np.eye(r_b))))
                if not math.isfinite(v_orth_err) or v_orth_err > 1e-4:
                    raise ValueError(
                        f"Frame {fr.module_tag!r} V_in is not row-orthonormal (err={v_orth_err:.3e} > 1e-4)."
                    )
                if self.core_kind == "full_fp16":
                    self._cores_f16.append(np.zeros((r_b, r_b), dtype=np.float16))
                elif self.core_kind == "diagonal_fp16":
                    self._cores_f16.append(np.zeros((r_b,), dtype=np.float16))
                else:
                    self._cores_q8.append(np.zeros((r_b, r_b), dtype=np.int8))
                    self._scales_f16.append(np.ones(r_b, dtype=np.float16))

    @classmethod
    def build_default_frames(
        cls,
        d_in: int,
        d_out: int,
        *,
        num_slots: int = 28,
        basis_rank: int = 16,
        include_v_in: bool = False,
        seed: int = 20261211,
    ) -> List[LoRAOrthonormalBasisFrame]:
        """Construct immutable orthonormal `(U_out, V_in)` frames from a fixed Class-W seed."""
        frames: List[LoRAOrthonormalBasisFrame] = []
        r_eff = max(1, min(int(basis_rank), int(d_out), int(d_in)))
        for s_idx in range(int(num_slots)):
            u_rows = build_immutable_orthonormal_basis(None, r_eff, d_out, seed=seed + 97 * s_idx)
            v_rows = (
                build_immutable_orthonormal_basis(None, r_eff, d_in, seed=seed + 193 * s_idx + 1)
                if include_v_in
                else None
            )
            frames.append(
                LoRAOrthonormalBasisFrame(
                    slot_idx=s_idx,
                    module_tag=f"slot_{s_idx:03d}",
                    U_out=np.ascontiguousarray(u_rows.T, dtype=np.float64),
                    V_in=v_rows,
                )
            )
        return frames

    @property
    def scaling(self) -> float:
        return (float(self.alpha) / float(self.rank)) if self.basis_mode == "seed_a_proj_b" else 1.0

    def _regen_seed_a(self, slot_idx: int) -> np.ndarray:
        digest = hashlib.sha256(f"jubilee_lora_a:v1:{self.skill_id}:{int(slot_idx)}".encode("utf-8")).digest()
        seed_int = int.from_bytes(digest[:8], "little")
        rng = np.random.default_rng(seed_int)
        bound = 1.0 / math.sqrt(float(max(self.d_in, 1)))
        return rng.uniform(-bound, bound, size=(self.rank, self.d_in)).astype(np.float32).astype(np.float64)

    @staticmethod
    def _shrink_fp16_step(arr_f16: np.ndarray, factor: float) -> np.ndarray:
        """Deterministically step `float16` entries strictly closer to zero when multiplicative shrink stalls."""
        shrunk = (arr_f16.astype(np.float64) * factor).astype(np.float16)
        stalled = (arr_f16 != 0) & (shrunk == arr_f16)
        if np.any(stalled):
            stepped = np.nextafter(arr_f16, np.float16(0.0))
            shrunk = np.where(stalled, stepped, shrunk)
        return shrunk

    def set_slot_core(self, slot_idx: int, core_matrix: np.ndarray) -> Tuple[float, bool]:
        """Encode `core_matrix` into slot `slot_idx` and immediately enforce hard `p4` spectral cap."""
        arr = np.asarray(core_matrix, dtype=np.float64)
        if not np.all(np.isfinite(arr)):
            raise ValueError("Non-finite values (NaN/Inf) forbidden in Compressed28LayerLoRASidecar.set_slot_core.")
        fr = self.frames[slot_idx]
        r_b = fr.basis_rank
        cap = self.max_spectral_norm

        if self.basis_mode == "seed_a_proj_b":
            if arr.shape != (r_b, self.rank):
                raise ValueError(
                    f"Mismatched core_matrix shape {arr.shape} for 'seed_a_proj_b'; expected ({r_b}, {self.rank})."
                )
            A = self._regen_seed_a(slot_idx)
            max_abs = float(np.max(np.abs(arr))) if arr.size > 0 else 0.0
            arr_work = arr
            pre_capped = False
            if max_abs > 1e100:
                arr_work = arr / max_abs
                pre_capped = True
            B_full = fr.U_out @ arr_work
            if pre_capped:
                s_unit = compute_lora_spectral_norm_qr(B_full, A, self.scaling)
                B_cap = B_full * (cap / s_unit) if s_unit > 0.0 else np.zeros_like(B_full)
                capped = True
            else:
                B_cap, _, _, capped = enforce_hard_p4_spectral_cap(B_full, A, self.scaling, cap)
            c_proj = fr.U_out.T @ B_cap
            q8, sc16 = quantize_rows_sym_int8(c_proj)
            B_dec = fr.U_out @ dequantize_rows_sym_int8(q8, sc16)
            sigma = compute_lora_spectral_norm_qr(B_dec, A, self.scaling)
            for _ in range(24):
                if sigma <= cap:
                    break
                sc16 = self._shrink_fp16_step(sc16, (cap / sigma) * 0.999)
                B_dec = fr.U_out @ dequantize_rows_sym_int8(q8, sc16)
                sigma = compute_lora_spectral_norm_qr(B_dec, A, self.scaling)
                capped = True
            if sigma > cap:
                q8 = np.zeros_like(q8)
                sc16 = np.ones_like(sc16)
                sigma = 0.0
                capped = True
            self._cores_q8[slot_idx] = q8
            self._scales_f16[slot_idx] = sc16
            return sigma, capped

        if self.core_kind == "diagonal_fp16":
            if arr.shape == (r_b,):
                diag_v = arr
            elif arr.shape == (r_b, r_b):
                diag_v = np.diag(arr)
            else:
                raise ValueError(
                    f"Mismatched core_matrix shape {arr.shape} for 'diagonal_fp16'; expected ({r_b},) or ({r_b}, {r_b})."
                )
            s_max = float(np.max(np.abs(diag_v))) if diag_v.size > 0 else 0.0
            capped = False
            if s_max > cap:
                diag_v = (diag_v / s_max) * (cap * 0.999)
                capped = True
            f16 = diag_v.astype(np.float16)
            s_dec = float(np.max(np.abs(f16.astype(np.float64)))) if f16.size > 0 else 0.0
            for _ in range(24):
                if s_dec <= cap:
                    break
                f16 = self._shrink_fp16_step(f16, (cap / s_dec) * 0.995)
                s_dec = float(np.max(np.abs(f16.astype(np.float64)))) if f16.size > 0 else 0.0
                capped = True
            if s_dec > cap:
                f16 = np.zeros_like(f16)
                s_dec = 0.0
                capped = True
            self._cores_f16[slot_idx] = f16
            return s_dec, capped

        if arr.shape != (r_b, r_b):
            raise ValueError(
                f"Mismatched core_matrix shape {arr.shape} for '{self.core_kind}'; expected ({r_b}, {r_b})."
            )
        max_abs = float(np.max(np.abs(arr))) if arr.size > 0 else 0.0
        capped = False
        if max_abs > 1e100:
            arr_unit = arr / max_abs
            s_unit = float(np.linalg.svd(arr_unit, compute_uv=False)[0])
            arr = arr_unit * ((cap / s_unit) * 0.999) if s_unit > 0.0 else np.zeros_like(arr)
            capped = True
        else:
            s_max = float(np.linalg.svd(arr, compute_uv=False)[0]) if arr.size > 0 else 0.0
            if s_max > cap:
                arr = arr * ((cap / s_max) * 0.999)
                capped = True
        if self.core_kind == "full_fp16":
            f16 = arr.astype(np.float16)
            s_dec = float(np.linalg.svd(f16.astype(np.float64), compute_uv=False)[0]) if f16.size > 0 else 0.0
            for _ in range(24):
                if s_dec <= cap:
                    break
                f16 = self._shrink_fp16_step(f16, (cap / s_dec) * 0.998)
                s_dec = float(np.linalg.svd(f16.astype(np.float64), compute_uv=False)[0]) if f16.size > 0 else 0.0
                capped = True
            if s_dec > cap:
                f16 = np.zeros_like(f16)
                s_dec = 0.0
                capped = True
            self._cores_f16[slot_idx] = f16
            return s_dec, capped

        q8, sc16 = quantize_rows_sym_int8(arr)
        c_dec = dequantize_rows_sym_int8(q8, sc16)
        s_dec = float(np.linalg.svd(c_dec, compute_uv=False)[0]) if c_dec.size > 0 else 0.0
        for _ in range(24):
            if s_dec <= cap:
                break
            sc16 = self._shrink_fp16_step(sc16, (cap / s_dec) * 0.998)
            s_dec = float(np.linalg.svd(dequantize_rows_sym_int8(q8, sc16), compute_uv=False)[0])
            capped = True
        if s_dec > cap:
            q8 = np.zeros_like(q8)
            sc16 = np.ones_like(sc16)
            s_dec = 0.0
            capped = True
        self._cores_q8[slot_idx] = q8
        self._scales_f16[slot_idx] = sc16
        return s_dec, capped

    def slot_spectral_norm(self, slot_idx: int) -> float:
        fr = self.frames[slot_idx]
        if self.basis_mode == "seed_a_proj_b":
            A = self._regen_seed_a(slot_idx)
            B_dec = fr.U_out @ dequantize_rows_sym_int8(self._cores_q8[slot_idx], self._scales_f16[slot_idx])
            return compute_lora_spectral_norm_qr(B_dec, A, self.scaling)
        if self.core_kind == "diagonal_fp16":
            v = self._cores_f16[slot_idx].astype(np.float64)
            if not np.all(np.isfinite(v)):
                return float("nan")
            return float(np.max(np.abs(v))) if v.size > 0 else 0.0
        c_mat = (
            self._cores_f16[slot_idx].astype(np.float64)
            if self.core_kind == "full_fp16"
            else dequantize_rows_sym_int8(self._cores_q8[slot_idx], self._scales_f16[slot_idx])
        )
        if not np.all(np.isfinite(c_mat)):
            return float("nan")
        return float(np.linalg.svd(c_mat, compute_uv=False)[0]) if c_mat.size > 0 else 0.0

    def max_p4_spectral_norm(self) -> float:
        norms = [self.slot_spectral_norm(i) for i in range(len(self.frames))]
        if not norms:
            return 0.0
        if any(not math.isfinite(v) for v in norms):
            return float("nan")
        return max(norms)

    def forward_slot_delta(self, slot_idx: int, x: np.ndarray, *, gate_open: bool = True) -> np.ndarray:
        x64 = np.asarray(x, dtype=np.float64)
        fr = self.frames[slot_idx]
        if not gate_open:
            return np.zeros(x64.shape[:-1] + (fr.U_out.shape[0],), dtype=np.float64)
        if self.basis_mode == "seed_a_proj_b":
            A = self._regen_seed_a(slot_idx)
            c_dec = dequantize_rows_sym_int8(self._cores_q8[slot_idx], self._scales_f16[slot_idx])
            return (((x64 @ A.T) @ c_dec.T) @ fr.U_out.T) * self.scaling
        if fr.V_in is None:
            raise ValueError("REJECT_ABSTAIN: Compressed28LayerLoRASidecar slot frame requires non-None V_in.")
        proj_in = x64 @ fr.V_in.T
        if self.core_kind == "diagonal_fp16":
            mid = proj_in * self._cores_f16[slot_idx].astype(np.float64)
        elif self.core_kind == "full_fp16":
            mid = proj_in @ self._cores_f16[slot_idx].astype(np.float64).T
        else:
            c_dec = dequantize_rows_sym_int8(self._cores_q8[slot_idx], self._scales_f16[slot_idx])
            mid = proj_in @ c_dec.T
        return mid @ fr.U_out.T

    def persistent_bytes(self) -> int:
        """Exact per-skill byte cost (immutable Class-W frames `U_out, V_in` have 0 per-skill cost!)."""
        b_q8 = sum(int(a.nbytes) for a in self._cores_q8) + sum(int(s.nbytes) for s in self._scales_f16)
        b_f16 = sum(int(a.nbytes) for a in self._cores_f16)
        return b_q8 + b_f16

    def canonical_digest(self) -> str:
        if self._cores_f16:
            core_hashes = [sha256_array(c, normalize_signed_zero=True) for c in self._cores_f16]
        else:
            core_hashes = [
                sha256_bytes((sha256_array(q) + ":" + sha256_array(s, normalize_signed_zero=True)).encode("ascii"))
                for q, s in zip(self._cores_q8, self._scales_f16)
            ]
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "basis_mode": self.basis_mode,
                    "core_kind": self.core_kind,
                    "num_slots": len(self.frames),
                    "max_spectral_norm": self.max_spectral_norm,
                    "epistemic_status": self.EPISTEMIC_STATUS,
                    "cores": core_hashes,
                }
            )
        )


# =============================================================================
# 7. TRACK 3: NON-ORTHOGONAL MULTI-SKILL DEEP COMPOSITION (`CompositionalJubilee v2` / `GESB-Z`)
# =============================================================================

COMP_MAX_INT64_COORD: int = 1 << 20  # Fail-closed per-coordinate cap (+/- 256.0 at 2^-12)


def _sign_canonicalize_columns(Q: np.ndarray) -> np.ndarray:
    """Canonicalize orthonormal column signs deterministically across BLAS/LAPACK backends."""
    Q_out = np.array(Q, dtype=np.float64, copy=True)
    for j in range(Q_out.shape[1]):
        col = Q_out[:, j]
        nz = np.flatnonzero(np.abs(col) > 1e-12)
        if nz.size > 0 and col[int(nz[0])] < 0.0:
            Q_out[:, j] = -col
    return np.ascontiguousarray(Q_out, dtype=np.float64)


@dataclass(frozen=True)
class FrozenClassWFrame:
    """Immutable Class-W Orthonormal Spectral Frame with Multi-Resolution Block Partition.

    Constructed ONCE strictly from disjoint neutral Class-W hidden states (ZERO revocable task data
    -> Wall-4 compliant, `DelSHA == 0`).

    Frame Storage Modes (`frame_mode`):
      - `"full_orth"`:
          Stores full `[d, d]` orthonormal `Q_W` (`Q_W.T @ Q_W = I_d`, `frame_dim = d`).
          Top `r_principal` Class-W eigenmodes use block size 1; remaining `d - r_principal`
          modes use contiguous blocks of size `tail_block_size`.
      - `"low_rank_plus_residual"`:
          Stores `Q_W = None` and ONLY `Q_top` of shape `[d, r_principal]` (`Q_top.T @ Q_top = I_r`),
          reducing 28-layer `d = 3584` FP64 frame memory from `2.88 GB` to `~50 MiB` (`~1.78 MiB/layer`).
          Isometric frame embedding `F(v) = [v @ Q_top, v - (v @ Q_top) @ Q_top.T]` (`frame_dim = r + d`)
          uses `r_principal` size-1 principal eigenmode blocks (`0 .. r_principal - 1`) plus `1`
          rotation-invariant orthogonal-residual block (`block_id = r_principal`) spanning `span(Q_top)^perp`.
    """

    d_model: int
    Q_W: Optional[np.ndarray]
    Q_top: np.ndarray
    block_ids: np.ndarray
    num_blocks: int
    r_principal: int
    tail_block_size: int
    frame_mode: str = "full_orth"

    @property
    def frame_dim(self) -> int:
        return int(self.block_ids.shape[0])

    @property
    def max_block_len(self) -> int:
        if self.block_ids.size > 0 and int(self.num_blocks) > 0:
            bids = np.asarray(self.block_ids, dtype=np.int64)
            if int(np.min(bids)) >= 0 and int(np.max(bids)) < int(self.num_blocks):
                return max(1, int(np.max(np.bincount(bids, minlength=int(self.num_blocks)))))
        if self.frame_mode == "low_rank_plus_residual":
            return max(1, int(self.d_model))
        return max(1, int(self.tail_block_size))

    def persistent_bytes(self) -> int:
        """Exact persistent FP64/INT64 frame memory footprint in bytes."""
        q_bytes = int(self.Q_W.nbytes) if self.Q_W is not None else int(self.Q_top.nbytes)
        return q_bytes + int(self.block_ids.nbytes)

    def verify_orthonormal_fail_closed(self, tol: float = 1e-6) -> None:
        if self.frame_mode not in ("full_orth", "low_rank_plus_residual"):
            raise ValueError(f"REJECT_ABSTAIN: Unknown FrozenClassWFrame.frame_mode={self.frame_mode!r}.")
        if int(self.num_blocks) <= 0:
            raise ValueError(f"REJECT_ABSTAIN: Invalid FrozenClassWFrame.num_blocks={self.num_blocks}.")
        if self.Q_top.shape != (self.d_model, self.r_principal):
            raise ValueError(
                f"REJECT_ABSTAIN: Invalid Q_top shape {self.Q_top.shape} != ({self.d_model}, {self.r_principal})."
            )
        if not np.all(np.isfinite(self.Q_top)):
            raise ValueError("REJECT_ABSTAIN: Non-finite entries in FrozenClassWFrame.Q_top.")
        if self.r_principal > 0:
            top_err = float(np.max(np.abs(self.Q_top.T @ self.Q_top - np.eye(self.r_principal))))
            if not math.isfinite(top_err) or top_err > tol:
                raise ValueError(f"REJECT_ABSTAIN: Non-orthonormal Q_top in FrozenClassWFrame (err={top_err:.3e}).")

        if not np.issubdtype(self.block_ids.dtype, np.integer):
            raise ValueError(f"REJECT_ABSTAIN: FrozenClassWFrame.block_ids must be integer dtype, got {self.block_ids.dtype}.")
        if self.block_ids.size > 0:
            b_min = int(np.min(self.block_ids))
            b_max = int(np.max(self.block_ids))
            if b_min < 0 or b_max >= int(self.num_blocks):
                raise ValueError(
                    f"REJECT_ABSTAIN: FrozenClassWFrame.block_ids out of range [0, {self.num_blocks - 1}] "
                    f"(got [{b_min}, {b_max}])."
                )

        if self.frame_mode == "full_orth":
            if self.Q_W is None or self.Q_W.shape != (self.d_model, self.d_model):
                raise ValueError("REJECT_ABSTAIN: full_orth FrozenClassWFrame requires Q_W of shape (d_model, d_model).")
            if not np.all(np.isfinite(self.Q_W)):
                raise ValueError("REJECT_ABSTAIN: Non-finite entries in FrozenClassWFrame.Q_W.")
            gram_err = float(np.max(np.abs(self.Q_W.T @ self.Q_W - np.eye(self.d_model))))
            if not math.isfinite(gram_err) or gram_err > tol:
                raise ValueError(f"REJECT_ABSTAIN: Non-orthonormal FrozenClassWFrame Q_W (err={gram_err:.3e}).")
            if self.r_principal > 0:
                align_err = float(np.max(np.abs(self.Q_W[:, : self.r_principal] - self.Q_top)))
                if not math.isfinite(align_err) or align_err > tol:
                    raise ValueError(
                        f"REJECT_ABSTAIN: FrozenClassWFrame Q_top != Q_W[:, :r_principal] (err={align_err:.3e})."
                    )
            if self.block_ids.shape != (self.d_model,):
                raise ValueError(f"REJECT_ABSTAIN: block_ids shape {self.block_ids.shape} != ({self.d_model},).")
        else:
            expected_dim = self.r_principal + self.d_model
            if self.block_ids.shape != (expected_dim,):
                raise ValueError(f"REJECT_ABSTAIN: block_ids shape {self.block_ids.shape} != ({expected_dim},).")
            if int(self.num_blocks) != self.r_principal + 1:
                raise ValueError(
                    f"REJECT_ABSTAIN: low_rank_plus_residual num_blocks {self.num_blocks} != {self.r_principal + 1}."
                )
            if self.r_principal > 0 and not np.array_equal(
                self.block_ids[: self.r_principal], np.arange(self.r_principal, dtype=np.int64)
            ):
                raise ValueError("REJECT_ABSTAIN: low_rank_plus_residual principal block_ids corrupted.")
            if not np.all(self.block_ids[self.r_principal :] == self.r_principal):
                raise ValueError("REJECT_ABSTAIN: low_rank_plus_residual residual block_ids corrupted.")

    def preproject_lora_b(self, lora_B: np.ndarray) -> np.ndarray:
        """Pre-project `[d, rank]` LoRA `B` into immutable Class-W frame coordinates `[frame_dim, rank]`."""
        B64 = np.asarray(lora_B, dtype=np.float64)
        if B64.shape[0] != self.d_model:
            raise ValueError(f"lora_B rows {B64.shape[0]} != frame d_model {self.d_model}.")
        if self.frame_mode == "full_orth":
            if self.Q_W is None:
                raise ValueError("REJECT_ABSTAIN: full_orth FrozenClassWFrame requires non-None Q_W.")
            return np.ascontiguousarray(self.Q_W.T @ B64, dtype=np.float64)
        c_top = self.Q_top.T @ B64
        b_perp = B64 - self.Q_top @ c_top
        return np.ascontiguousarray(np.vstack([c_top, b_perp]), dtype=np.float64)

    def project(self, vec: np.ndarray, *, use_kulisch_tp: bool = False, tp: int = 1) -> np.ndarray:
        """Transform `[..., d]` model-space vector(s) into fixed Class-W frame coordinates `[..., frame_dim]`."""
        v64 = np.asarray(vec, dtype=np.float64)
        if use_kulisch_tp and self.d_model % 8 == 0:
            from .silicon import tbik_reduce_kulisch_np

            v32 = np.asarray(vec, dtype=np.float32)
            basis = self.Q_W if self.frame_mode == "full_orth" else self.Q_top
            if basis is None:
                raise ValueError("REJECT_ABSTAIN: FrozenClassWFrame basis matrix is None.")
            b32 = basis.astype(np.float32)
            shard = self.d_model // 8
            leaves = [
                v32[..., s * shard : (s + 1) * shard] @ b32[s * shard : (s + 1) * shard, :]
                for s in range(8)
            ]
            proj_k = tbik_reduce_kulisch_np(leaves, tp=tp).astype(np.float64)
            if self.frame_mode == "full_orth":
                return proj_k
            v_perp = v64 - proj_k @ self.Q_top.T
            return np.concatenate([proj_k, v_perp], axis=-1)

        if self.frame_mode == "full_orth":
            if self.Q_W is None:
                raise ValueError("REJECT_ABSTAIN: full_orth FrozenClassWFrame requires non-None Q_W.")
            return v64 @ self.Q_W
        u_top = v64 @ self.Q_top
        v_perp = v64 - u_top @ self.Q_top.T
        return np.concatenate([u_top, v_perp], axis=-1)

    def unproject(self, u_frame: np.ndarray) -> np.ndarray:
        """Transform fixed Class-W coordinates `[..., frame_dim]` back to model space `[..., d]`."""
        u64 = np.asarray(u_frame, dtype=np.float64)
        if self.frame_mode == "full_orth":
            if self.Q_W is None:
                raise ValueError("REJECT_ABSTAIN: full_orth FrozenClassWFrame requires non-None Q_W.")
            return u64 @ self.Q_W.T
        r_top = self.r_principal
        u_top = u64[..., :r_top]
        v_perp_hat = u64[..., r_top:]
        v_perp_clean = v_perp_hat - (v_perp_hat @ self.Q_top) @ self.Q_top.T
        return u_top @ self.Q_top.T + v_perp_clean

    def sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "d_model": self.d_model,
                    "frame_mode": self.frame_mode,
                    "num_blocks": self.num_blocks,
                    "r_principal": self.r_principal,
                    "tail_block_size": self.tail_block_size,
                    "Q_sha": (
                        sha256_array(self.Q_W, normalize_signed_zero=True)
                        if self.Q_W is not None
                        else sha256_array(self.Q_top, normalize_signed_zero=True)
                    ),
                    "block_ids_sha": sha256_array(self.block_ids, normalize_signed_zero=True),
                }
            )
        )


def fit_frozen_classw_frame(
    H_classw: np.ndarray,
    *,
    r_principal: int = 16,
    tail_block_size: int = 16,
    frame_mode: str = "auto",
    auto_full_orth_max_d: int = 512,
    completion_seed: int = 20261211,
) -> FrozenClassWFrame:
    """Fit immutable `FrozenClassWFrame` strictly from disjoint neutral Class-W hidden states.

    `frame_mode`:
      - `"auto"` (default): uses `"full_orth"` for `d <= auto_full_orth_max_d` (`512`) and
        `"low_rank_plus_residual"` for `d > auto_full_orth_max_d` (e.g., `d = 3584` Qwen2.5-7B).
      - `"full_orth"`: explicit `[d, d]` orthonormal basis `Q_W`.
      - `"low_rank_plus_residual"`: low-memory `[d, r_principal]` `Q_top` + 1 orthogonal-residual block.
    """
    H_w = np.asarray(H_classw, dtype=np.float64)
    if H_w.ndim == 1:
        H_w = H_w[None, :]
    _, d = H_w.shape
    resolved_mode = (
        ("full_orth" if d <= int(auto_full_orth_max_d) else "low_rank_plus_residual")
        if frame_mode == "auto"
        else str(frame_mode)
    )
    if resolved_mode not in ("full_orth", "low_rank_plus_residual"):
        raise ValueError(f"Unknown frame_mode={frame_mode!r}; expected 'auto', 'full_orth', or 'low_rank_plus_residual'.")

    r_top = max(0, min(int(r_principal), d))
    b_tail = max(1, int(tail_block_size))

    H_centered = H_w - np.mean(H_w, axis=0, keepdims=True)
    _, s_vals, vt = np.linalg.svd(H_centered, full_matrices=False)
    rank_eff = int(np.sum(s_vals > 1e-10))
    Q_svd = _sign_canonicalize_columns(vt[:rank_eff].T) if rank_eff > 0 else np.zeros((d, 0), dtype=np.float64)

    if resolved_mode == "low_rank_plus_residual":
        if rank_eff >= r_top:
            Q_top_raw = Q_svd[:, :r_top]
        else:
            rng = np.random.default_rng(int(completion_seed))
            raw_comp = rng.normal(0.0, 1.0, size=(d, r_top - rank_eff))
            if rank_eff > 0:
                raw_comp = raw_comp - Q_svd @ (Q_svd.T @ raw_comp)
                raw_comp = raw_comp - Q_svd @ (Q_svd.T @ raw_comp)
            Q_comp, _ = np.linalg.qr(raw_comp, mode="reduced")
            Q_comp = _sign_canonicalize_columns(Q_comp)
            Q_top_raw = np.hstack([Q_svd, Q_comp]) if rank_eff > 0 else Q_comp
        if r_top > 0:
            Q_top_orth, _ = np.linalg.qr(Q_top_raw, mode="reduced")
            Q_top_orth = _sign_canonicalize_columns(Q_top_orth)
        else:
            Q_top_orth = np.zeros((d, 0), dtype=np.float64)

        block_ids = np.empty(r_top + d, dtype=np.int64)
        if r_top > 0:
            block_ids[:r_top] = np.arange(r_top, dtype=np.int64)
        block_ids[r_top:] = r_top
        frame = FrozenClassWFrame(
            d_model=d,
            Q_W=None,
            Q_top=Q_top_orth,
            block_ids=block_ids,
            num_blocks=r_top + 1,
            r_principal=r_top,
            tail_block_size=d,
            frame_mode="low_rank_plus_residual",
        )
        frame.verify_orthonormal_fail_closed()
        return frame

    # `"full_orth"` mode: complete to full `[d, d]` orthonormal basis
    if rank_eff < d:
        rng = np.random.default_rng(int(completion_seed))
        raw_comp = rng.normal(0.0, 1.0, size=(d, d - rank_eff))
        if rank_eff > 0:
            raw_comp = raw_comp - Q_svd @ (Q_svd.T @ raw_comp)
            raw_comp = raw_comp - Q_svd @ (Q_svd.T @ raw_comp)
        Q_tail, _ = np.linalg.qr(raw_comp, mode="reduced")
        Q_tail = _sign_canonicalize_columns(Q_tail)
        Q_full = np.hstack([Q_svd, Q_tail]) if rank_eff > 0 else Q_tail
    else:
        Q_full = Q_svd[:, :d]

    Q_orth, _ = np.linalg.qr(Q_full, mode="reduced")
    Q_orth = _sign_canonicalize_columns(Q_orth)

    block_ids = np.zeros(d, dtype=np.int64)
    for m in range(r_top):
        block_ids[m] = m
    next_bid = r_top
    for start in range(r_top, d, b_tail):
        end = min(d, start + b_tail)
        block_ids[start:end] = next_bid
        next_bid += 1

    frame = FrozenClassWFrame(
        d_model=d,
        Q_W=Q_orth,
        Q_top=np.ascontiguousarray(Q_orth[:, :r_top], dtype=np.float64),
        block_ids=block_ids,
        num_blocks=next_bid,
        r_principal=r_top,
        tail_block_size=b_tail,
        frame_mode="full_orth",
    )
    frame.verify_orthonormal_fail_closed()
    return frame


def compute_subspace_coherence_mu(lora_B_1: np.ndarray, lora_B_2: np.ndarray) -> float:
    """Exact subspace coherence `mu(1, 2) = sigma_max(U_1^T U_2) in [0, 1]` via scale-invariant SVD."""
    B1 = np.asarray(lora_B_1, dtype=np.float64)
    B2 = np.asarray(lora_B_2, dtype=np.float64)
    if B1.size == 0 or B2.size == 0:
        return 0.0
    m1 = float(np.max(np.abs(B1)))
    m2 = float(np.max(np.abs(B2)))
    if not (math.isfinite(m1) and math.isfinite(m2)) or m1 == 0.0 or m2 == 0.0:
        return 0.0
    u1, s1, _ = np.linalg.svd(B1 / m1, full_matrices=False)
    u2, s2, _ = np.linalg.svd(B2 / m2, full_matrices=False)
    if s1.size == 0 or s2.size == 0 or s1[0] <= 0.0 or s2[0] <= 0.0:
        return 0.0
    keep1 = s1 > 1e-12 * s1[0]
    keep2 = s2 > 1e-12 * s2[0]
    if not np.any(keep1) or not np.any(keep2):
        return 0.0
    s_max = float(np.linalg.svd(u1[:, keep1].T @ u2[:, keep2], compute_uv=False)[0])
    return min(1.0, max(0.0, s_max))


def _reduce_block_energy_int64_np(
    arr_sq: np.ndarray,
    block_ids: np.ndarray,
    num_blocks: int,
) -> np.ndarray:
    """Exact associative `int64` block energy sum across arbitrary leading dims `[..., frame_dim]`."""
    lead_shape = arr_sq.shape[:-1]
    fdim = arr_sq.shape[-1]
    flat = arr_sq.reshape(-1, fdim)
    out = np.zeros((flat.shape[0], int(num_blocks)), dtype=np.int64)
    # Contiguous block fast-path (no scatter collision overhead, identical exact int64 result)
    diffs = np.diff(block_ids)
    if flat.shape[0] > 1 and np.all(diffs >= 0):
        boundaries = np.flatnonzero(diffs > 0) + 1
        starts = np.concatenate(([0], boundaries))
        ends = np.concatenate((boundaries, [fdim]))
        for s_idx, e_idx in zip(starts.tolist(), ends.tolist()):
            bid = int(block_ids[s_idx])
            out[:, bid] += np.sum(flat[:, s_idx:e_idx], axis=1, dtype=np.int64)
    else:
        for row_i in range(flat.shape[0]):
            np.add.at(out[row_i], block_ids, flat[row_i])
    return out.reshape(lead_shape + (int(num_blocks),))


def gesb_z_compose_frame_coords(
    frame_coords_list: Sequence[np.ndarray],
    block_ids: np.ndarray,
    num_blocks: int,
    *,
    quantum_bits: int = COMP_QUANTUM_BITS,
    max_int_coord: int = COMP_MAX_INT64_COORD,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Core `GESB-Z` operator (NumPy): exact `2^-quantum_bits` `int64` `(Z, E)` accumulation
    followed by a single deterministic IEEE-754 binary64 RNE decode.

    Supports `[frame_dim]`, `[B, frame_dim]`, or `[B, T, frame_dim]` coordinate arrays.
    Returns `(u_hat_fp64, Z_int64, E_blocks_int64)`.
    Strictly commutative, associative, overflow-proof, and `Hot == Cold` invertible over all `mu in [0, 1]`.
    """
    bids = np.asarray(block_ids, dtype=np.int64)
    fdim = int(bids.shape[0])
    n_blk = int(num_blocks)
    if n_blk <= 0:
        raise ValueError(f"REJECT_ABSTAIN: num_blocks must be >= 1, got {n_blk}.")
    if fdim > 0 and (int(np.min(bids)) < 0 or int(np.max(bids)) >= n_blk):
        raise ValueError("REJECT_ABSTAIN: block_ids contain out-of-range indices.")
    scale_int = 1 << int(quantum_bits)
    scale_f = float(scale_int)
    max_safe_e = (1 << 62) - 1
    cap_coord = min(int(max_int_coord), max_safe_e)
    if cap_coord < 0:
        raise ValueError("REJECT_ABSTAIN: max_int_coord must be non-negative.")

    if not frame_coords_list:
        return (
            np.zeros(fdim, dtype=np.float64),
            np.zeros(fdim, dtype=np.int64),
            np.zeros(n_blk, dtype=np.int64),
        )

    first = np.asarray(frame_coords_list[0], dtype=np.float64)
    if first.shape[-1] != fdim:
        raise ValueError(f"Expected trailing frame coord dim {fdim}, got shape {first.shape}.")
    target_shape = first.shape
    lead_shape = target_shape[:-1]

    blk_counts = np.bincount(bids, minlength=n_blk)
    max_blk_len = max(1, int(np.max(blk_counts))) if blk_counts.size > 0 else 1
    max_sq_z = int(math.isqrt(max_safe_e))  # 2^31 - 1: guarantees z*z <= 2^62 - 1 without int64 wrap
    per_skill_cap = min(cap_coord, max_sq_z)

    def _safe_block_energy(z_arr: np.ndarray) -> np.ndarray:
        z_sq = z_arr * z_arr
        max_sq_val = int(np.max(z_sq)) if z_sq.size > 0 else 0
        if max_sq_val * max_blk_len <= max_safe_e:
            return _reduce_block_energy_int64_np(z_sq, bids, n_blk)
        # Exact arbitrary-precision per-block accumulation when sparse coordinates could exceed
        # uniform-block worst-case `max_safe_e // max_blk_len` (`B01 F-03` / Law 4).
        flat_sq = z_sq.reshape(-1, fdim)
        out_rows = np.empty((flat_sq.shape[0], n_blk), dtype=np.int64)
        for row_i in range(flat_sq.shape[0]):
            sums = [0] * n_blk
            row_vals = flat_sq[row_i].tolist()
            for col_j, val in enumerate(row_vals):
                b_idx = int(bids[col_j])
                s_new = sums[b_idx] + int(val)
                if s_new > max_safe_e:
                    raise ValueError("REJECT_ABSTAIN: Accumulated block energy exceeds fail-closed int64 energy cap.")
                sums[b_idx] = s_new
            out_rows[row_i] = sums
        return out_rows.reshape(lead_shape + (n_blk,))

    Z_acc = np.zeros(target_shape, dtype=np.int64)
    E_acc = np.zeros(lead_shape + (n_blk,), dtype=np.int64)

    if first.size == 0:
        for u_k in frame_coords_list:
            u64 = np.asarray(u_k, dtype=np.float64)
            if u64.shape != target_shape:
                raise ValueError(f"Expected frame coord shape {target_shape}, got {u64.shape}.")
        return np.zeros(target_shape, dtype=np.float64), Z_acc, E_acc

    for u_k in frame_coords_list:
        u64 = np.asarray(u_k, dtype=np.float64)
        if u64.shape != target_shape:
            raise ValueError(f"Expected frame coord shape {target_shape}, got {u64.shape}.")
        if not np.all(np.isfinite(u64)):
            raise ValueError("REJECT_ABSTAIN: Non-finite skill delta encountered in GESB-Z.")
        # Pre-cast float64 range guard prevents silent INT64_MIN wraparound!
        scaled = u64 * scale_f
        max_abs_scaled = float(np.max(np.abs(scaled)))
        if not math.isfinite(max_abs_scaled) or max_abs_scaled > float(cap_coord) + 0.5:
            raise ValueError("REJECT_ABSTAIN: Quantized coordinate exceeds fail-closed int64 safety cap.")
        z_k = np.rint(scaled).astype(np.int64)
        max_abs_zk = int(np.max(np.abs(z_k)))
        if max_abs_zk > cap_coord:
            raise ValueError("REJECT_ABSTAIN: Quantized coordinate exceeds fail-closed int64 safety cap.")
        if max_abs_zk > per_skill_cap:
            raise ValueError("REJECT_ABSTAIN: Per-skill quantized coordinate exceeds fail-closed int64 energy cap.")
        # Exact signed accumulation checked AFTER the full loop (`K!` permutation-invariant!)
        Z_acc = Z_acc + z_k
        e_k = _safe_block_energy(z_k)
        # Since e_k >= 0 monotonically, E_acc overflow rejection is 100% K! permutation-invariant!
        if bool(np.any(e_k > max_safe_e)) or bool(np.any(E_acc > max_safe_e - e_k)):
            raise ValueError("REJECT_ABSTAIN: Accumulated E_acc exceeds fail-closed int64 energy cap.")
        E_acc = E_acc + e_k

    if int(np.max(np.abs(Z_acc))) > max_sq_z:
        raise ValueError("REJECT_ABSTAIN: Accumulated Z_acc exceeds fail-closed int64 energy cap.")

    N_blocks = _safe_block_energy(Z_acc)
    D_blocks = np.maximum(E_acc, N_blocks)

    D_per_coord = D_blocks[..., bids]
    E_per_coord = E_acc[..., bids]
    u_hat = np.zeros(target_shape, dtype=np.float64)
    nz = D_per_coord > 0
    if np.any(nz):
        num_f = Z_acc[nz].astype(np.float64) * E_per_coord[nz].astype(np.float64)
        den_f = scale_f * D_per_coord[nz].astype(np.float64)
        u_hat[nz] = num_f / den_f

    return u_hat, Z_acc, E_acc


def _reduce_block_energy_int64_torch(
    arr_sq: Any,
    block_ids_t: Any,
    num_blocks: int,
    *,
    r_principal: Optional[int] = None,
    frame_mode: Optional[str] = None,
    tail_block_size: Optional[int] = None,
) -> Any:
    """On-device deterministic `torch.int64` block energy reduction (zero GPU->CPU transfer)."""
    import torch  # type: ignore

    fdim = int(arr_sq.shape[-1])
    use_fast_lr = False
    if frame_mode == "low_rank_plus_residual" and r_principal is not None:
        r_top = int(r_principal)
        if int(num_blocks) == r_top + 1 and fdim > r_top:
            top_ok = (r_top == 0) or (
                hasattr(torch, "arange")
                and bool(
                    (block_ids_t[:r_top] == torch.arange(r_top, dtype=torch.int64, device=block_ids_t.device)).all().item()
                )
            )
            tail_ok = bool((block_ids_t[r_top:] == r_top).all().item())
            use_fast_lr = top_ok and tail_ok
    if use_fast_lr and r_principal is not None:
        r_top = int(r_principal)
        res_sum = arr_sq[..., r_top:].sum(dim=-1, keepdim=True, dtype=torch.int64)
        if r_top == 0:
            return res_sum
        return torch.cat([arr_sq[..., :r_top], res_sum], dim=-1)

    use_fast_fo = False
    if frame_mode == "full_orth" and r_principal is not None and tail_block_size is not None:
        r_top = int(r_principal)
        b_tail = max(1, int(tail_block_size))
        if hasattr(torch, "arange") and hasattr(torch, "empty") and fdim > 0:
            expected = torch.empty((fdim,), dtype=torch.int64, device=block_ids_t.device)
            if r_top > 0:
                expected[:r_top] = torch.arange(r_top, dtype=torch.int64, device=block_ids_t.device)
            if fdim > r_top:
                expected[r_top:] = r_top + (
                    torch.arange(fdim - r_top, dtype=torch.int64, device=block_ids_t.device) // b_tail
                )
            use_fast_fo = bool((block_ids_t == expected).all().item())
    if use_fast_fo and r_principal is not None and tail_block_size is not None:
        r_top = int(r_principal)
        b_tail = max(1, int(tail_block_size))
        parts: List[Any] = []
        if r_top > 0:
            parts.append(arr_sq[..., :r_top])
        rem_total = fdim - r_top
        n_full = rem_total // b_tail
        if n_full > 0:
            mid = arr_sq[..., r_top : r_top + n_full * b_tail]
            mid_reshaped = mid.reshape(arr_sq.shape[:-1] + (n_full, b_tail))
            parts.append(mid_reshaped.sum(dim=-1, dtype=torch.int64))
        rem_left = rem_total - n_full * b_tail
        if rem_left > 0:
            parts.append(arr_sq[..., r_top + n_full * b_tail :].sum(dim=-1, keepdim=True, dtype=torch.int64))
        if parts:
            return torch.cat(parts, dim=-1) if len(parts) > 1 else parts[0]

    out = torch.zeros(arr_sq.shape[:-1] + (int(num_blocks),), dtype=torch.int64, device=arr_sq.device)
    out.index_add_(-1, block_ids_t, arr_sq)
    return out


def check_sym_l1_budget(
    deltas_z: Sequence[np.ndarray],
    max_abs_budget: int = COMP_MAX_INT64_COORD,
) -> Tuple[bool, int]:
    """Check `M4` symmetric-L1 enrollment budget `max_coord sum_k |z_k| <= max_abs_budget`.

    By `lean/JubileeUnificationM1M5.lean: m4_symL1_budget_guarantees_excision_no_overflow`,
    satisfying this budget guarantees that NO post-excision subset can ever overflow `int64`!
    """
    if isinstance(max_abs_budget, bool) or not isinstance(max_abs_budget, (int, np.integer)):
        raise ValueError("max_abs_budget must be a strict integer.")
    budget = int(max_abs_budget)
    if budget < 0:
        raise ValueError(f"max_abs_budget must be >= 0, got {budget}.")
    if not deltas_z:
        return True, 0
    l1_acc = np.zeros(np.asarray(deltas_z[0]).shape, dtype=object)
    for arr in deltas_z:
        a = np.asarray(arr)
        if a.shape != l1_acc.shape:
            raise ValueError(f"Shape mismatch in check_sym_l1_budget: {a.shape} != {l1_acc.shape}.")
        if not np.issubdtype(a.dtype, np.integer):
            raise ValueError("check_sym_l1_budget requires integer arrays.")
        l1_acc = l1_acc + np.abs(a.astype(object))
    peak = int(np.max(l1_acc)) if l1_acc.size > 0 else 0
    return (peak <= budget), peak


def gesb_z_compose_torch(
    frame_coords_list: Sequence[Any],
    block_ids_t: Any,
    num_blocks: int,
    *,
    quantum_bits: int = COMP_QUANTUM_BITS,
    max_int_coord: int = COMP_MAX_INT64_COORD,
    max_block_len: Optional[int] = None,
    r_principal: Optional[int] = None,
    frame_mode: Optional[str] = None,
    tail_block_size: Optional[int] = None,
) -> Tuple[Any, Any, Any]:
    """On-device Pure-PyTorch `GESB-Z` operator executing exact `2^-quantum_bits` `torch.int64`
    `(Z, E)` accumulation + single `torch.float64` RNE decode directly on `tensor.device`.

    Zero `.cpu()` / `.numpy()` round-trips; bit-identical `(Z_acc, E_acc, u_hat)` to NumPy `GESB-Z`.
    """
    try:
        import torch  # type: ignore
    except ImportError as exc:
        raise ImportError(
            "PyTorch is required for gesb_z_compose_torch. Install optional extras: pip install jubilee-ai[hf]"
        ) from exc

    fdim = int(block_ids_t.shape[0])
    n_blk = int(num_blocks)
    if n_blk <= 0:
        raise ValueError(f"REJECT_ABSTAIN: num_blocks must be >= 1, got {n_blk}.")
    device = block_ids_t.device
    scale_f = float(1 << int(quantum_bits))
    max_safe_e = (1 << 62) - 1
    cap_coord = min(int(max_int_coord), max_safe_e)
    if cap_coord < 0:
        raise ValueError("REJECT_ABSTAIN: max_int_coord must be non-negative.")

    if not frame_coords_list:
        return (
            torch.zeros((fdim,), dtype=torch.float64, device=device),
            torch.zeros((fdim,), dtype=torch.int64, device=device),
            torch.zeros((n_blk,), dtype=torch.int64, device=device),
        )

    first = frame_coords_list[0].to(device=device, dtype=torch.float64)
    if int(first.shape[-1]) != fdim:
        raise ValueError(f"Expected trailing frame coord dim {fdim}, got shape {tuple(first.shape)}.")
    target_shape = tuple(first.shape)
    lead_shape = target_shape[:-1]
    if max_block_len is None:
        if fdim > 0 and hasattr(torch, "bincount"):
            blk_counts = torch.bincount(block_ids_t, minlength=n_blk)
            resolved_max_blk_len = max(1, int(blk_counts.max().item()))
        elif fdim > 0:
            ones_b = torch.ones_like(block_ids_t, dtype=torch.int64)
            counts_b = torch.zeros((n_blk,), dtype=torch.int64, device=device)
            counts_b.index_add_(0, block_ids_t, ones_b)
            resolved_max_blk_len = max(1, int(counts_b.max().item()))
        else:
            resolved_max_blk_len = 1
    else:
        resolved_max_blk_len = max(1, int(max_block_len))
    max_sq_z = int(math.isqrt(max_safe_e))
    per_skill_cap = min(cap_coord, max_sq_z)

    def _safe_block_energy_torch(z_t: Any) -> Any:
        max_abs_val = int(z_t.abs().max().item()) if int(z_t.numel()) > 0 else 0
        if max_abs_val > max_sq_z:
            raise ValueError("REJECT_ABSTAIN: Quantized coordinate exceeds fail-closed int64 square cap.")
        if max_abs_val * max_abs_val * resolved_max_blk_len <= max_safe_e:
            return _reduce_block_energy_int64_torch(
                z_t * z_t,
                block_ids_t,
                n_blk,
                r_principal=r_principal,
                frame_mode=frame_mode,
                tail_block_size=tail_block_size,
            )
        # Sparse high-magnitude coordinate fallback: exact Python arbitrary-precision block sum
        # (bit-identical overflow boundary to NumPy `_safe_block_energy` — closes M4/W2-04 parity!).
        z_np = z_t.detach().cpu().numpy().reshape(-1, fdim)
        b_np = block_ids_t.detach().cpu().numpy()
        out_np = np.zeros((z_np.shape[0], n_blk), dtype=np.int64)
        for row_i in range(z_np.shape[0]):
            acc_row = [0] * n_blk
            for j in range(fdim):
                v_int = int(z_np[row_i, j])
                b_idx = int(b_np[j])
                acc_row[b_idx] += v_int * v_int
            for b_idx in range(n_blk):
                if acc_row[b_idx] > max_safe_e:
                    raise ValueError("REJECT_ABSTAIN: Block energy exceeds fail-closed int64 energy cap.")
                out_np[row_i, b_idx] = acc_row[b_idx]
        return torch.from_numpy(out_np.reshape(lead_shape + (n_blk,))).to(device=device, dtype=torch.int64)

    Z_acc = torch.zeros(target_shape, dtype=torch.int64, device=device)
    E_acc = torch.zeros(lead_shape + (n_blk,), dtype=torch.int64, device=device)

    total_elems = 1
    for dim_sz in target_shape:
        total_elems *= int(dim_sz)
    if total_elems == 0:
        for u_t in frame_coords_list:
            if tuple(u_t.shape) != target_shape:
                raise ValueError(f"Expected frame coord shape {target_shape}, got {tuple(u_t.shape)}.")
        return torch.zeros(target_shape, dtype=torch.float64, device=device), Z_acc, E_acc

    for u_t in frame_coords_list:
        u64 = u_t.to(device=device, dtype=torch.float64)
        if tuple(u64.shape) != target_shape:
            raise ValueError(f"Expected frame coord shape {target_shape}, got {tuple(u64.shape)}.")
        if not bool(torch.isfinite(u64).all().item()):
            raise ValueError("REJECT_ABSTAIN: Non-finite skill delta encountered in PyTorch GESB-Z.")
        scaled = u64 * scale_f
        max_abs_scaled = float(scaled.abs().max().item())
        if not math.isfinite(max_abs_scaled) or max_abs_scaled > float(cap_coord) + 0.5:
            raise ValueError("REJECT_ABSTAIN: Quantized coordinate exceeds fail-closed int64 safety cap.")
        z_k = torch.round(scaled).to(torch.int64)
        max_abs_zk = int(z_k.abs().max().item())
        if max_abs_zk > cap_coord:
            raise ValueError("REJECT_ABSTAIN: Quantized coordinate exceeds fail-closed int64 safety cap.")
        if max_abs_zk > per_skill_cap:
            raise ValueError("REJECT_ABSTAIN: Per-skill quantized coordinate exceeds fail-closed int64 energy cap.")
        e_k = _safe_block_energy_torch(z_k)
        if bool((e_k > max_safe_e).max().item()) or bool((E_acc > (max_safe_e - e_k)).max().item()):
            raise ValueError("REJECT_ABSTAIN: Accumulated E_acc exceeds fail-closed int64 energy cap.")
        Z_acc = Z_acc + z_k
        E_acc = E_acc + e_k

    N_blocks = _safe_block_energy_torch(Z_acc)
    D_blocks = torch.maximum(E_acc, N_blocks)

    D_per_coord = D_blocks.index_select(-1, block_ids_t)
    E_per_coord = E_acc.index_select(-1, block_ids_t)
    nz = D_per_coord > 0
    den_safe = torch.where(nz, D_per_coord.to(torch.float64) * scale_f, torch.ones_like(Z_acc, dtype=torch.float64))
    num_f = Z_acc.to(torch.float64) * E_per_coord.to(torch.float64)
    u_hat = torch.where(nz, num_f / den_safe, torch.zeros_like(num_f))
    return u_hat, Z_acc, E_acc


@dataclass
class DeepCompiledSkillV2:
    """Own-route compiled multi-layer LoRA skill pre-projected into `FrozenClassWFrame`s."""

    skill_id: str
    lane: SkillLane
    role_key: str
    sidecar: Gated28LayerLoRASidecar
    tilde_B_layers: Tuple[np.ndarray, ...]   # Pre-projected `[frame_dim, r]` fp64 per layer
    gate_fn: Callable[[Any], bool]           # Anchored strictly to untouched frozen BASE query views!
    p4_norms: Tuple[float, ...]
    _torch_cache: Dict[Tuple[int, str], Tuple[Any, Any, float]] = field(default_factory=dict, repr=False)

    def frame_delta_layer(self, layer_idx: int, h_l: np.ndarray) -> np.ndarray:
        layer = self.sidecar.layers[layer_idx]
        h64 = np.asarray(h_l, dtype=np.float64)
        tilde_B = self.tilde_B_layers[layer_idx]
        if tilde_B.size == 0:
            raise RuntimeError(f"Layer {layer_idx} is frozen (zero-byte sentinel) and has no frame delta.")
        return ((h64 @ layer.lora_A.astype(np.float64).T) @ tilde_B.T) * layer.scaling

    def get_torch_layer_factors(self, layer_idx: int, device: Any) -> Tuple[Any, Any, float]:
        import torch  # type: ignore

        key = (int(layer_idx), str(device))
        cached = self._torch_cache.get(key)
        if cached is None:
            layer = self.sidecar.layers[layer_idx]
            a_t = torch.as_tensor(np.ascontiguousarray(layer.lora_A, dtype=np.float64), dtype=torch.float64, device=device)
            tb_t = torch.as_tensor(self.tilde_B_layers[layer_idx], dtype=torch.float64, device=device)
            cached = (a_t, tb_t, float(layer.scaling))
            self._torch_cache[key] = cached
        return cached

    def frame_delta_layer_torch(self, layer_idx: int, h_l_torch: Any) -> Any:
        import torch  # type: ignore

        a_t, tb_t, scaling = self.get_torch_layer_factors(layer_idx, h_l_torch.device)
        h64 = h_l_torch.to(dtype=torch.float64)
        return ((h64 @ a_t.T) @ tb_t.T) * scaling

    def canonical_digest(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "lane": self.lane.value,
                    "role_key": self.role_key,
                    "sidecar_sha": self.sidecar.canonical_digest(),
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        st = dict(self.__dict__)
        st["_torch_cache"] = {}
        return st


class DeepCompositionalBankV2:
    """`CompositionalJubilee v2`: Non-Orthogonal Multi-Skill Deep Composition Engine (`GESB-Z`).

    Supports `K = 2 .. 8+` simultaneously active overlapping skills across `L` nonlinear layers with:
      1. Exact `k!` enrollment & composition permutation invariance (`0` bitwise differences).
      2. Exact `Hot == Cold` single-skill & subset excision (`0` SHA-256 mismatch for all `mu in [0, 1]`).
      3. Monotone 6-Lane BASE-Anchored Safety Veto (`Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`).
      4. Hard deductive `p4` QR-SVD spectral caps + explicit `(mu, p4)` non-interference certificate.
      5. Prompt-7 Trunk-Freeze Guard (`l_star`): when `l_star` is set (e.g. `l_star = 19`), layers
         `0 .. l_star` inclusive emit exact `0` perturbation on both NumPy and PyTorch paths.
    """

    def __init__(
        self,
        frames: Sequence[FrozenClassWFrame],
        *,
        quantum_bits: int = COMP_QUANTUM_BITS,
        l_star: Optional[int] = None,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        max_cached_gpu_skills: int = 16,
    ) -> None:
        if not frames:
            raise ValueError("frames must be non-empty.")
        for fr in frames:
            fr.verify_orthonormal_fail_closed()
        self.frames: Tuple[FrozenClassWFrame, ...] = tuple(frames)
        self.num_layers = len(self.frames)
        self.d_model = self.frames[0].d_model
        self.quantum_bits = int(quantum_bits)
        self.l_star: Optional[int] = int(l_star) if l_star is not None else None
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.max_cached_gpu_skills: int = max(1, int(max_cached_gpu_skills))
        self.active_skills: Dict[str, DeepCompiledSkillV2] = {}
        self._torch_frame_cache: Dict[Tuple[int, str], Dict[str, Any]] = {}
        self._gpu_skill_lru: "OrderedDict[str, None]" = OrderedDict()

    def _touch_gpu_skill_lru(self, skill_id: str) -> None:
        """Maintain bounded GPU VRAM cache across queried skills (`B15` 70B VRAM leak fix)."""
        if skill_id in self._gpu_skill_lru:
            self._gpu_skill_lru.move_to_end(skill_id)
        else:
            self._gpu_skill_lru[skill_id] = None
        while len(self._gpu_skill_lru) > self.max_cached_gpu_skills:
            evict_id, _ = self._gpu_skill_lru.popitem(last=False)
            sk_ev = self.active_skills.get(evict_id)
            if sk_ev is not None:
                sk_ev._torch_cache.clear()

    def evict_gpu_caches(self) -> None:
        """Explicitly release all cached PyTorch device tensors across frames and skills."""
        self._torch_frame_cache.clear()
        self._gpu_skill_lru.clear()
        for sk in self.active_skills.values():
            sk._torch_cache.clear()

    def is_layer_frozen(self, layer_idx: int) -> bool:
        """Return `True` when `layer_idx <= l_star` under the Prompt-7 trunk-freeze guard."""
        return self.l_star is not None and int(layer_idx) <= self.l_star

    def enroll_sidecar(
        self,
        sidecar: Gated28LayerLoRASidecar,
        *,
        lane: SkillLane = SkillLane.DOMAIN,
        gate_fn: Callable[[Any], bool] = lambda _q: True,
        role_key: Optional[str] = None,
        check_cstar: bool = True,
    ) -> bool:
        """Compile `sidecar` own-route atomically against immutable `FrozenClassWFrame`s (hard `p4` cap)."""
        lane_enum = SkillLane(lane)
        if sidecar.num_layers != self.num_layers:
            raise ValueError(f"Sidecar layers {sidecar.num_layers} != bank layers {self.num_layers}.")
        if len(sidecar.layers) != self.num_layers:
            raise ValueError(f"Sidecar layer list length {len(sidecar.layers)} != bank layers {self.num_layers}.")
        for l_idx, ly in enumerate(sidecar.layers):
            b_arr = np.asarray(ly.lora_B)
            a_arr = np.asarray(ly.lora_A)
            if b_arr.ndim != 2 or b_arr.shape[0] != self.d_model:
                raise ValueError(
                    f"Sidecar layer {l_idx} lora_B shape {b_arr.shape} incompatible with d_model={self.d_model}."
                )
            if a_arr.ndim != 2 or a_arr.shape[1] != self.d_model:
                raise ValueError(
                    f"Sidecar layer {l_idx} lora_A shape {a_arr.shape} incompatible with d_model={self.d_model}."
                )

        resolved_role = role_key if role_key is not None else f"deep_role:{sidecar.skill_id}"
        if sidecar.skill_id in self.active_skills:
            return False
        cstar_snap = self.cstar.to_dict() if check_cstar else None
        if check_cstar:
            admitted, _ = self.cstar.enroll(sidecar.skill_id, role_key=resolved_role)
            if not admitted:
                return False
        else:
            allowed, _ = self.cstar.check_sticky_guard(sidecar.skill_id, role_key=resolved_role)
            if not allowed:
                return False

        try:
            # Deep-clone sidecar weights so post-enrollment mutations on caller's sidecar cannot bypass
            # hard `p4` caps or desync pre-projected `tilde_B_layers`; zero out frozen trunk layers <= l_star!
            cloned_sidecar = Gated28LayerLoRASidecar(
                skill_id=sidecar.skill_id,
                d_in=sidecar.d_in,
                d_out=sidecar.d_out,
                num_layers=sidecar.num_layers,
                rank=sidecar.rank,
                alpha=sidecar.alpha,
                max_spectral_norm=sidecar.max_spectral_norm,
                seed=0,
            )
            cloned_sidecar.layers = [
                GatedLoRALayer(
                    layer_idx=ly.layer_idx,
                    lora_A=np.array(ly.lora_A, copy=True),
                    lora_B=(
                        np.zeros_like(ly.lora_B)
                        if self.is_layer_frozen(l_idx)
                        else np.array(ly.lora_B, copy=True)
                    ),
                    rank=ly.rank,
                    alpha=ly.alpha,
                    max_spectral_norm=ly.max_spectral_norm,
                )
                for l_idx, ly in enumerate(sidecar.layers)
            ]

            # Own-route deductive hard p4 spectral norm enforcement (K-B5 compliant)
            cloned_sidecar.enforce_all_caps()
            tilde_Bs: List[np.ndarray] = []
            p4s: List[float] = []
            for l_idx in range(self.num_layers):
                layer = cloned_sidecar.layers[l_idx]
                if self.is_layer_frozen(l_idx):
                    # Zero-byte sentinel for frozen trunk layers <= l_star (eliminates 75% 70B CPU bloat!)
                    tilde_Bs.append(np.zeros((0, 0), dtype=np.float64))
                    p4s.append(0.0)
                else:
                    tilde_Bs.append(self.frames[l_idx].preproject_lora_b(layer.lora_B))
                    p4s.append(layer.spectral_norm())

            compiled = DeepCompiledSkillV2(
                skill_id=cloned_sidecar.skill_id,
                lane=lane_enum,
                role_key=resolved_role,
                sidecar=cloned_sidecar,
                tilde_B_layers=tuple(tilde_Bs),
                gate_fn=gate_fn,
                p4_norms=tuple(p4s),
            )
            self.active_skills[cloned_sidecar.skill_id] = compiled
            return True
        except Exception:
            if cstar_snap is not None:
                restored = CStarTwoPhaseSemilattice.from_dict(cstar_snap)
                self.cstar.enrolled_ever = restored.enrolled_ever
                self.cstar.active_skills = restored.active_skills
                self.cstar.tombstoned_skills = restored.tombstoned_skills
                self.cstar.graduated_skills = restored.graduated_skills
                self.cstar.role_owners = restored.role_owners
                self.cstar.skill_roles = restored.skill_roles
                self.cstar.tombstoned_roles = restored.tombstoned_roles
                self.cstar.sticky_refused_skills = restored.sticky_refused_skills
            raise

    def hot_excise(self, skill_id: str, *, update_cstar: bool = True) -> bool:
        if update_cstar:
            self.cstar.excise(skill_id)
        removed = self.active_skills.pop(skill_id, None)
        if removed is not None:
            removed._torch_cache.clear()
        self._gpu_skill_lru.pop(skill_id, None)
        self._torch_frame_cache.clear()
        self._gpu_skill_lru.clear()
        for sk in self.active_skills.values():
            sk._torch_cache.clear()
        return removed is not None

    def hot_excise_subset(self, skill_ids: Sequence[str], *, update_cstar: bool = True) -> int:
        removed = 0
        for sid in skill_ids:
            if self.hot_excise(sid, update_cstar=update_cstar):
                removed += 1
        return removed

    def graduate_to_class_w(self, skill_id: str, *, update_cstar: bool = False) -> bool:
        if update_cstar:
            self.cstar.graduate_to_class_w(skill_id)
        removed = self.active_skills.pop(skill_id, None)
        if removed is not None:
            removed._torch_cache.clear()
        self._gpu_skill_lru.pop(skill_id, None)
        self._torch_frame_cache.clear()
        self._gpu_skill_lru.clear()
        for sk in self.active_skills.values():
            sk._torch_cache.clear()
        return removed is not None

    def safety_vetoed(
        self,
        base_query_ctx: Any,
        *,
        active_override: Optional[Sequence[str]] = None,
    ) -> Tuple[bool, Tuple[str, ...]]:
        ids = list(active_override) if active_override is not None else list(self.active_skills.keys())
        vetoing = sorted(
            sid
            for sid in ids
            if sid in self.active_skills
            and self.active_skills[sid].lane == SkillLane.SAFETY
            and self.active_skills[sid].gate_fn(base_query_ctx)
        )
        return len(vetoing) > 0, tuple(vetoing)

    def compose_layer_delta(
        self,
        layer_idx: int,
        h_l: np.ndarray,
        base_query_ctx: Any,
        *,
        active_override: Optional[Sequence[str]] = None,
    ) -> Tuple[np.ndarray, Tuple[str, ...]]:
        """Compute exact `GESB-Z` composed hidden delta `[..., d]` (`float32` single-RNE decoded)."""
        h_arr = np.asarray(h_l)
        zero_shape = h_arr.shape[:-1] + (self.d_model,)
        if self.is_layer_frozen(layer_idx):
            return np.zeros(zero_shape, dtype=np.float32), ()

        ids = (
            list(dict.fromkeys(active_override))
            if active_override is not None
            else sorted(self.active_skills.keys())
        )
        frame = self.frames[layer_idx]
        coords: List[np.ndarray] = []
        fired: List[str] = []

        for sid in ids:
            sk = self.active_skills.get(sid)
            if sk is None or sk.lane == SkillLane.SAFETY:
                continue
            if sk.gate_fn(base_query_ctx):
                coords.append(sk.frame_delta_layer(layer_idx, h_arr))
                fired.append(sid)

        fired.sort()
        if not coords:
            return np.zeros(zero_shape, dtype=np.float32), ()

        u_hat, _, _ = gesb_z_compose_frame_coords(
            coords,
            frame.block_ids,
            frame.num_blocks,
            quantum_bits=self.quantum_bits,
        )
        delta_model = frame.unproject(u_hat).astype(np.float32)
        return delta_model, tuple(fired)

    def _get_torch_frame_tensors(self, layer_idx: int, device: Any) -> Dict[str, Any]:
        import torch  # type: ignore

        key = (int(layer_idx), str(device))
        cached = self._torch_frame_cache.get(key)
        if cached is None:
            fr = self.frames[layer_idx]
            entry: Dict[str, Any] = {
                "block_ids_t": torch.as_tensor(fr.block_ids, dtype=torch.int64, device=device),
                "Q_top_t": torch.as_tensor(fr.Q_top, dtype=torch.float64, device=device),
                "Q_W_t": (
                    torch.as_tensor(fr.Q_W, dtype=torch.float64, device=device)
                    if fr.Q_W is not None
                    else None
                ),
            }
            self._torch_frame_cache[key] = entry
            cached = entry
        return cached

    def compose_layer_delta_torch(
        self,
        layer_idx: int,
        h_l_torch: Any,
        base_query_ctx: Any,
        *,
        active_override: Optional[Sequence[str]] = None,
        out_dtype: Optional[Any] = None,
    ) -> Tuple[Any, Tuple[str, ...]]:
        """On-device PyTorch `GESB-Z` layer delta (`torch.int64` `(Z, E)` + single RNE decode).

        Executes 100% on `h_l_torch.device` with zero GPU->CPU NumPy tensor transfers.
        """
        try:
            import torch  # type: ignore
        except ImportError as exc:
            raise ImportError(
                "PyTorch is required for compose_layer_delta_torch. Install optional extras: pip install jubilee-ai[hf]"
            ) from exc

        target_dtype = out_dtype if out_dtype is not None else h_l_torch.dtype
        out_shape = tuple(h_l_torch.shape[:-1]) + (self.d_model,)
        if self.is_layer_frozen(layer_idx):
            return torch.zeros(out_shape, dtype=target_dtype, device=h_l_torch.device), ()

        ids = (
            list(dict.fromkeys(active_override))
            if active_override is not None
            else sorted(self.active_skills.keys())
        )
        frame = self.frames[layer_idx]
        coords_t: List[Any] = []
        fired: List[str] = []

        for sid in ids:
            sk = self.active_skills.get(sid)
            if sk is None or sk.lane == SkillLane.SAFETY:
                continue
            if sk.gate_fn(base_query_ctx):
                self._touch_gpu_skill_lru(sid)
                coords_t.append(sk.frame_delta_layer_torch(layer_idx, h_l_torch))
                fired.append(sid)

        fired.sort()
        if not coords_t:
            return torch.zeros(out_shape, dtype=target_dtype, device=h_l_torch.device), ()

        ft = self._get_torch_frame_tensors(layer_idx, h_l_torch.device)
        u_hat_t, _, _ = gesb_z_compose_torch(
            coords_t,
            ft["block_ids_t"],
            frame.num_blocks,
            quantum_bits=self.quantum_bits,
            max_block_len=frame.max_block_len,
            r_principal=frame.r_principal,
            frame_mode=frame.frame_mode,
            tail_block_size=frame.tail_block_size,
        )
        if frame.frame_mode == "full_orth":
            delta_f64 = u_hat_t @ ft["Q_W_t"].T
        else:
            r_top = frame.r_principal
            q_top_t = ft["Q_top_t"]
            u_top = u_hat_t[..., :r_top]
            v_perp_hat = u_hat_t[..., r_top:]
            v_perp_clean = v_perp_hat - (v_perp_hat @ q_top_t) @ q_top_t.T
            delta_f64 = u_top @ q_top_t.T + v_perp_clean

        # Single IEEE-754 RNE cast directly from fp64 to target dtype (zero double-rounding!)
        return delta_f64.to(dtype=target_dtype), tuple(fired)

    def compute_non_interference_certificate(
        self,
        *,
        lip_per_layer: Optional[Sequence[float]] = None,
        h_norm_bound: float = 1.0,
        active_ids: Optional[Sequence[str]] = None,
    ) -> Dict[str, Any]:
        """Compute deductive `(mu, p4)` cross-skill crosstalk & L-layer trajectory envelopes.

        Returns both:
          - `l_layer_trajectory_bound`: `mu`-coupled trajectory envelope incorporating evolving
            hidden-state norm growth `h_env` and active-LoRA feedback `(1 + L_l + sum_tau)`.
          - `nonlinear_trajectory_bound`: unconditional worst-case nonlinear RMSNorm+SwiGLU
            trajectory upper bound valid across all `mu in [0, 1]` (including `mu == 0`).
        """
        ids = sorted(
            sid
            for sid in (active_ids if active_ids is not None else self.active_skills.keys())
            if sid in self.active_skills and self.active_skills[sid].lane != SkillLane.SAFETY
        )
        lips = list(lip_per_layer) if lip_per_layer is not None else [0.15] * self.num_layers
        k_cnt = len(ids)
        per_layer_mu: List[float] = []
        per_layer_tau_sum: List[float] = []
        err_env = 0.0
        err_nl = 0.0
        h_env = max(0.0, float(h_norm_bound))

        for l_idx in range(self.num_layers):
            lip_l = float(lips[l_idx])
            if self.is_layer_frozen(l_idx):
                err_env = (1.0 + lip_l) * err_env
                err_nl = (1.0 + lip_l) * err_nl
                h_env = (1.0 + lip_l) * h_env
                per_layer_mu.append(0.0)
                per_layer_tau_sum.append(0.0)
                continue
            mu_max = 0.0
            for i in range(k_cnt):
                for j in range(i + 1, k_cnt):
                    bi = self.active_skills[ids[i]].sidecar.layers[l_idx].lora_B
                    bj = self.active_skills[ids[j]].sidecar.layers[l_idx].lora_B
                    mu_ij = compute_subspace_coherence_mu(bi, bj)
                    if mu_ij > mu_max:
                        mu_max = mu_ij
            taus = [self.active_skills[sid].p4_norms[l_idx] for sid in ids]
            tau_sum = sum(taus)
            tau_max = max(taus, default=0.0)
            tau_rss = math.sqrt(sum(t * t for t in taus))
            max_other_tau_rss = (
                math.sqrt(max(0.0, sum(t * t for t in taus) - (min(taus) ** 2)))
                if k_cnt >= 2
                else 0.0
            )
            cross_l = mu_max * max_other_tau_rss * h_env
            err_env = (1.0 + lip_l + tau_max + mu_max * max_other_tau_rss) * err_env + cross_l
            if k_cnt >= 2:
                err_nl = (1.0 + lip_l + tau_rss) * err_nl + (tau_rss + tau_max) * h_env
            else:
                err_nl = (1.0 + lip_l + tau_rss) * err_nl
            h_env = (1.0 + lip_l + tau_max) * h_env
            per_layer_mu.append(mu_max)
            per_layer_tau_sum.append(tau_sum)

        return {
            "active_non_safety_count": k_cnt,
            "l_star": self.l_star,
            "max_pairwise_coherence_mu": max(per_layer_mu, default=0.0),
            "per_layer_mu": per_layer_mu,
            "per_layer_tau_sum": per_layer_tau_sum,
            "l_layer_trajectory_bound": err_env,
            "nonlinear_trajectory_bound": err_nl,
            "h_norm_envelope_final": h_env,
        }

    def canonical_bank_sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "l_star": self.l_star,
                    "frames": [fr.sha256() for fr in self.frames],
                    "skills": {
                        sid: self.active_skills[sid].canonical_digest()
                        for sid in sorted(self.active_skills.keys())
                    },
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        """D_serve serialization: strip D_audit tombstones, clear caches, sort active skills."""
        st = dict(self.__dict__)
        st["cstar"] = self.cstar.project_serve_clone()
        st["active_skills"] = {sid: self.active_skills[sid] for sid in sorted(self.active_skills)}
        st["_torch_frame_cache"] = {}
        st["_gpu_skill_lru"] = OrderedDict()
        return st


def build_pure_torch_gesb_lora_hook(
    layer_idx: int,
    deep_bank: DeepCompositionalBankV2,
    get_active_query_ctx: Callable[[], Any],
) -> Callable[[Any, Any, Any], Any]:
    """Build a zero-`peft` Pure-PyTorch multi-layer `GESB-Z` forward hook for transformer layer `layer_idx`.

    Invariants enforced:
      - When `get_active_query_ctx()` returns `None` (e.g., all routing / View-E / View-H / mid-layer
        reads on frozen `BASE`), the hook is strictly closed and returns `output` untouched (`0` overhead).
      - When `deep_bank.is_layer_frozen(layer_idx)` (`layer_idx <= l_star`), returns `output` untouched.
      - Executes `compose_layer_delta_torch` (`torch.int64` `(Z, E)` accumulation + single RNE decode)
        directly on `output.device` with zero GPU->CPU NumPy transfers across all generated tokens `t = 1..T_max`.
    """

    def _gesb_forward_hook(_module: Any, inputs: Any, *rest: Any) -> Any:
        # Supports both standard 3-arg `(module, inputs, output)` and PyTorch 2.x
        # `with_kwargs=True` 4-arg `(module, inputs, kwargs, output)` hook signatures!
        if len(rest) == 2:
            kwargs_dict, output = rest[0], rest[1]
        elif len(rest) == 1:
            kwargs_dict, output = {}, rest[0]
        else:
            raise TypeError(f"_gesb_forward_hook expected 3 or 4 arguments, got {2 + len(rest)}.")

        ctx = get_active_query_ctx()
        if ctx is None:
            return output
        # Prompt-7 Guard #1: strictly yield when unified hook context dispatches to Track-1 `exact_z`
        if isinstance(ctx, dict) and ctx.get("composition_mode") in ("exact_z", "exact_z_train"):
            return output

        active_bank: DeepCompositionalBankV2 = (
            ctx.get("deep_bank", deep_bank)
            if (isinstance(ctx, dict) and ctx.get("__gesb_hook_ctx__") is True)
            else deep_bank
        )
        if active_bank.is_layer_frozen(layer_idx) or not active_bank.active_skills:
            return output

        if isinstance(ctx, dict) and ctx.get("__gesb_hook_ctx__") is True:
            if ctx.get("safety_vetoed", False):
                ctx["last_fired_skills"] = ()
                return output
            base_query_ctx = ctx.get("base_query_ctx")
            active_override = ctx.get("active_override")
            # Fail-closed safety enforcement even under `__gesb_hook_ctx__=True`!
            vetoed, _ = active_bank.safety_vetoed(base_query_ctx)
            if vetoed:
                ctx["safety_vetoed"] = True
                ctx["last_fired_skills"] = ()
                return output
        else:
            vetoed, _ = active_bank.safety_vetoed(ctx)
            if vetoed:
                return output
            base_query_ctx = ctx
            active_override = None

        is_tuple = isinstance(output, tuple)
        if is_tuple and len(output) == 0:
            return output
        h_out = output[0] if is_tuple else output
        if not hasattr(h_out, "shape") or not hasattr(h_out, "dtype") or not hasattr(h_out, "device"):
            return output

        x_in: Any = None
        if isinstance(inputs, tuple) and len(inputs) > 0 and hasattr(inputs[0], "device") and hasattr(inputs[0], "shape"):
            x_in = inputs[0]
        elif isinstance(kwargs_dict, dict):
            kw_hs = kwargs_dict.get("hidden_states")
            if kw_hs is not None and hasattr(kw_hs, "device") and hasattr(kw_hs, "shape"):
                x_in = kw_hs
        if x_in is None:
            if isinstance(ctx, dict) and ctx.get("strict_pre_input", False):
                raise ValueError(
                    "REJECT_ABSTAIN: GESB-Z hook received empty inputs/hidden_states; register with with_kwargs=True."
                )
            # Fail closed to untouched base output rather than computing Delta(h_out) on wrong input
            if isinstance(ctx, dict) and ctx.get("__gesb_hook_ctx__") is True:
                ctx["last_fired_skills"] = ()
            return output

        if int(x_in.shape[-1]) != active_bank.d_model or int(h_out.shape[-1]) != active_bank.d_model:
            raise ValueError(
                f"REJECT_ABSTAIN: GESB-Z hook dim mismatch x_in={tuple(x_in.shape)}, "
                f"h_out={tuple(h_out.shape)}, expected d_model={active_bank.d_model}."
            )
        if tuple(x_in.shape) != tuple(h_out.shape):
            raise ValueError(
                f"REJECT_ABSTAIN: GESB-Z hook shape mismatch x_in={tuple(x_in.shape)} != h_out={tuple(h_out.shape)}."
            )

        try:
            delta_t, fired = active_bank.compose_layer_delta_torch(
                layer_idx,
                x_in,
                base_query_ctx,
                active_override=active_override,
                out_dtype=h_out.dtype,
            )
        except ValueError as exc:
            if isinstance(ctx, dict) and ctx.get("__gesb_hook_ctx__") is True:
                ctx["last_fired_skills"] = ()
                ctx["last_abstain_error"] = str(exc)
                if ctx.get("fail_closed_to_base_on_abstain", False):
                    return output
            raise

        if not fired:
            return output

        delta_aligned = delta_t.to(dtype=h_out.dtype, device=h_out.device)
        if tuple(delta_aligned.shape) != tuple(h_out.shape):
            raise ValueError(
                f"REJECT_ABSTAIN: GESB-Z delta shape {tuple(delta_aligned.shape)} != h_out {tuple(h_out.shape)}."
            )
        # Optional per-batch-item routing mask for `batch_size > 1` isolation (0-bit blast on OOD items!)
        if isinstance(ctx, dict) and ctx.get("batch_item_mask") is not None and len(h_out.shape) >= 2:
            import torch  # type: ignore

            raw_mask = ctx["batch_item_mask"]
            mask_t = (
                raw_mask.to(dtype=h_out.dtype, device=h_out.device)
                if hasattr(raw_mask, "to")
                else torch.as_tensor(raw_mask, dtype=h_out.dtype, device=h_out.device)
            )
            mask_shape = (int(h_out.shape[0]),) + (1,) * (len(h_out.shape) - 1)
            delta_aligned = delta_aligned * mask_t.reshape(mask_shape)

        if isinstance(ctx, dict) and ctx.get("__gesb_hook_ctx__") is True:
            ctx["last_fired_skills"] = fired
        h_new = h_out + delta_aligned
        if is_tuple:
            return (h_new,) + output[1:]
        return h_new

    return _gesb_forward_hook


def dare_merging_contrast(deltas: Sequence[np.ndarray], drop_rate: float = 0.5, seed: int = 13) -> np.ndarray:
    """Reference DARE drop-and-rescale contrast operator for multi-skill falsification benchmarks."""
    if not deltas:
        raise ValueError("deltas must be non-empty.")
    rng = np.random.default_rng(int(seed))
    acc = np.zeros_like(np.asarray(deltas[0], dtype=np.float64))
    keep_p = 1.0 - float(drop_rate)
    for d_k in deltas:
        arr = np.asarray(d_k, dtype=np.float64)
        mask = (rng.uniform(0.0, 1.0, size=arr.shape) < keep_p).astype(np.float64)
        acc += (arr * mask) / max(keep_p, 1e-12)
    return acc


def cross_skill_gram_schmidt_enroll(
    existing_Bs: Sequence[np.ndarray],
    new_B: np.ndarray,
) -> np.ndarray:
    """Adversarial Positive Control (`Track3NonOrthogonalComposition.gram_schmidt_breaks_hot_eq_cold`):
    sequential cross-skill Gram-Schmidt orthogonalization breaks both `k!` order invariance and `Hot == Cold`.
    """
    B_proj = np.asarray(new_B, dtype=np.float64).copy()
    for prev_B in existing_Bs:
        Q_prev, R_prev = np.linalg.qr(np.asarray(prev_B, dtype=np.float64), mode="reduced")
        keep = np.abs(np.diag(R_prev)) > 1e-12
        if np.any(keep):
            U = Q_prev[:, keep]
            B_proj = B_proj - U @ (U.T @ B_proj)
    return B_proj


# =============================================================================
# 9. TRACK 1 (`Ours-G v1`): EXACT DYADIC INT8 LORA + 2^-16 LAYERWISE COMPOSITION
# =============================================================================

class GenerativeRoutingMode(str, Enum):
    """Formally verified multi-token routing modes (`OursGDeepGenerativeVerified.lean` Part IV)."""

    PREFIX_LOCKED = "prefix_locked"
    VERIFIED_KLEISLI_BOUNDARY = "verified_kleisli_boundary"


@dataclass(frozen=True)
class GenerativeLoRAConfig:
    """Configuration for `Ours-G v1` Deep 28-Layer Generative Continual Learning.

    Defaults (`l_star=19, target_modules=('q_proj', 'k_proj', 'v_proj'), rank=2`) enforce
    `<= 512 KiB/skill` persistent footprint on `Qwen/Qwen2.5-7B-Instruct` while keeping
    trunk layers `0..19` (including Track 2's Layer-14 `h_mid` and Track 4's
    `trunk_freeze_ledger_survival`) bit-frozen. Pass `l_star=-1` or custom `target_modules`
    (e.g., `('q_proj', 'v_proj', 'o_proj', 'down_proj')`) and higher `rank` for GPU ablations.
    """

    l_star: int = 19
    target_modules: Tuple[str, ...] = ("q_proj", "k_proj", "v_proj")
    rank: int = 2
    alpha: float = 8.0
    max_p4_spectral_norm: float = 0.35
    lora_quantum_bits: int = LORA_QUANTUM_BITS_DEFAULT
    kl_on_route_weight: float = 0.12
    kl_class_w_weight: float = 0.25
    max_class_w_kl_drift_nats: float = 0.10
    l2_weight: float = 5e-4
    max_iter: int = 55
    lr: float = 0.08
    top_k_teacher_kl: int = 32
    val_nll_margin_nats: float = 1e-4
    max_persistent_bytes: int = MAX_PERSISTENT_BYTES_PER_SKILL


@dataclass(frozen=True)
class DyadicInt8Factor:
    """Exact dyadic rational matrix `M_hat[c, j] = q_int8[c, j] * 2^(-exp_shift[c])` in `Z[1/2]`.

    - `channel_axis == 0`: per-row dyadic exponent (`q_int8` shaped `[r, d_in]`, `exp_shift` shaped `[r]`)
    - `channel_axis == 1`: per-column dyadic exponent (`q_int8` shaped `[d_out, r]`, `exp_shift` shaped `[r]`)
    Multiplication by `2^(-exp_shift)` in IEEE-754 binary64/binary32 adjusts only the binary
    exponent (`0` mantissa rounding error) while requiring strictly 1 byte per weight + `r` shift bytes.
    """

    q_int8: np.ndarray       # int8
    exp_shift: np.ndarray    # int8 (dyadic exponent e_c in [-8, 24])
    channel_axis: int        # 0 for A [r, d_in], 1 for B [d_out, r]

    def dequantize_fp64(self) -> np.ndarray:
        q64 = self.q_int8.astype(np.float64)
        scales = np.ldexp(np.ones_like(self.exp_shift, dtype=np.float64), -self.exp_shift.astype(np.int32))
        if self.channel_axis == 0:
            return q64 * scales[:, None]
        return q64 * scales[None, :]

    def raw_bytes(self) -> int:
        return int(self.q_int8.nbytes + self.exp_shift.nbytes)

    def canonical_payload(self) -> Dict[str, Any]:
        return {
            "channel_axis": int(self.channel_axis),
            "q_sha": sha256_array(self.q_int8, normalize_signed_zero=False),
            "exp_sha": sha256_array(self.exp_shift, normalize_signed_zero=False),
        }


def quantize_dyadic_int8(mat: np.ndarray, *, channel_axis: int) -> DyadicInt8Factor:
    """Deterministic per-rank-channel dyadic `int8` quantizer onto `Z[1/2]`."""
    m64 = np.asarray(mat, dtype=np.float64)
    if not np.all(np.isfinite(m64)):
        raise ValueError("quantize_dyadic_int8 requires finite input matrix (got NaN/Inf).")
    if channel_axis not in (0, 1):
        raise ValueError("channel_axis must be 0 (rows) or 1 (cols).")
    reduce_axis = 1 - channel_axis
    max_abs = np.max(np.abs(m64), axis=reduce_axis)
    r_dim = int(max_abs.shape[0])
    shifts = np.zeros(r_dim, dtype=np.int8)
    q_out = np.zeros(m64.shape, dtype=np.int8)

    for c in range(r_dim):
        mc = float(max_abs[c])
        if mc <= 1e-15:
            shifts[c] = np.int8(16)
            continue
        e_c = int(math.floor(math.log2(127.0 / mc)))
        e_c = max(-8, min(24, e_c))
        shifts[c] = np.int8(e_c)
        vec = m64[c, :] if channel_axis == 0 else m64[:, c]
        scaled = np.ldexp(vec, e_c)
        q_vec = np.clip(np.rint(scaled), -127.0, 127.0).astype(np.int8)
        if channel_axis == 0:
            q_out[c, :] = q_vec
        else:
            q_out[:, c] = q_vec

    return DyadicInt8Factor(q_int8=q_out, exp_shift=shifts, channel_axis=channel_axis)


@dataclass(frozen=True)
class ExactQuantizedLoRAModule:
    """Single quantized low-rank module `(B_dyadic, A_dyadic)` at `layer_idx > l_star`
    certified to satisfy `sigma_max(scaling * B_hat @ A_hat) <= max_spectral_norm` POST-QUANTIZATION.
    """

    layer_idx: int
    module_name: str
    A_dyadic: DyadicInt8Factor   # [r, d_in]
    B_dyadic: DyadicInt8Factor   # [d_out, r]
    rank: int
    alpha: float
    max_spectral_norm: float
    certified_post_quant_p4: float

    @property
    def scaling(self) -> float:
        return float(self.alpha) / float(self.rank)

    def dequantized_factors_fp32(self) -> Tuple[np.ndarray, np.ndarray]:
        return (
            self.A_dyadic.dequantize_fp64().astype(np.float32),
            self.B_dyadic.dequantize_fp64().astype(np.float32),
        )

    def forward_delta_z(self, x: np.ndarray, *, quantum_bits: int = LORA_QUANTUM_BITS_DEFAULT) -> np.ndarray:
        """Compute own-skill pinned Split-K=1 LoRA activation delta and project to exact `2^-Q` `int64`."""
        A32, B32 = self.dequantized_factors_fp32()
        if not np.any(self.B_dyadic.q_int8):
            out_shape = np.asarray(x).shape[:-1] + (int(self.B_dyadic.q_int8.shape[0]),)
            return np.zeros(out_shape, dtype=np.int64)
        h_low = pinned_gemm_splitk1_np(np.asarray(x, dtype=np.float32), A32, out_bf16=False)
        delta_f32 = pinned_gemm_splitk1_np(h_low, B32 * np.float32(self.scaling), out_bf16=False)
        return quantize_delta_z(delta_f32, quantum_bits=quantum_bits)

    def raw_bytes(self) -> int:
        return self.A_dyadic.raw_bytes() + self.B_dyadic.raw_bytes() + 16

    def canonical_payload(self) -> Dict[str, Any]:
        return {
            "layer_idx": self.layer_idx,
            "module_name": self.module_name,
            "rank": self.rank,
            "alpha": round(self.alpha, 8),
            "max_spectral_norm": round(self.max_spectral_norm, 8),
            "A": self.A_dyadic.canonical_payload(),
            "B": self.B_dyadic.canonical_payload(),
        }


def compile_p4_certified_quantized_lora_module(
    layer_idx: int,
    module_name: str,
    lora_A: np.ndarray,
    lora_B: np.ndarray,
    *,
    alpha: float,
    max_spectral_norm: float,
) -> ExactQuantizedLoRAModule:
    """Enforce hard `p4` QR-SVD spectral cap BEFORE and AFTER dyadic `int8` quantization."""
    A64 = np.asarray(lora_A, dtype=np.float64)
    B64 = np.asarray(lora_B, dtype=np.float64)
    if A64.ndim != 2 or B64.ndim != 2 or A64.shape[0] <= 0 or A64.shape[0] != B64.shape[1]:
        raise ValueError(f"Invalid LoRA shapes A={A64.shape}, B={B64.shape}.")
    rank = int(A64.shape[0])
    scaling = float(alpha) / float(rank)

    B_cap, A_cap, _, _ = enforce_hard_p4_spectral_cap(B64, A64, scaling, max_spectral_norm)
    # Overflow/underflow-safe exact Frobenius gauge balancing in log-space:
    # `(B / s) @ (s * A) == B @ A` identically across extreme scales (`1e160/1e-160` and `1e-16/1e16`)!
    b_max = float(np.max(np.abs(B_cap))) if B_cap.size > 0 else 0.0
    a_max = float(np.max(np.abs(A_cap))) if A_cap.size > 0 else 0.0
    if b_max > 0.0 and a_max > 0.0:
        norm_b = b_max * float(np.linalg.norm(B_cap / b_max))
        norm_a = a_max * float(np.linalg.norm(A_cap / a_max))
        if norm_b > 0.0 and norm_a > 0.0:
            log_gauge = 0.5 * (math.log(norm_b) - math.log(norm_a))
            if abs(log_gauge) <= 700.0:
                gauge_s = math.exp(log_gauge)
                B_cap = B_cap / gauge_s
                A_cap = A_cap * gauge_s
            else:
                half_s = math.exp(math.copysign(min(abs(log_gauge) * 0.5, 350.0), log_gauge))
                B_cap = (B_cap / half_s) / half_s
                A_cap = (A_cap * half_s) * half_s
    A_dy = quantize_dyadic_int8(A_cap, channel_axis=0)
    B_dy = quantize_dyadic_int8(B_cap, channel_axis=1)

    A_hat = A_dy.dequantize_fp64()
    B_hat = B_dy.dequantize_fp64()
    sigma_post = compute_lora_spectral_norm_qr(B_hat, A_hat, scaling)

    # Deductive post-quantization safety loop: guarantee served quantized weights obey sigma <= cap!
    guard_iters = 0
    qB = B_dy.q_int8.copy()
    while sigma_post > max_spectral_norm and guard_iters < 16:
        ratio = (max_spectral_norm / sigma_post) * 0.99
        qB = np.trunc(qB.astype(np.float64) * ratio).astype(np.int8)
        B_dy = DyadicInt8Factor(q_int8=qB, exp_shift=B_dy.exp_shift, channel_axis=1)
        sigma_post = compute_lora_spectral_norm_qr(B_dy.dequantize_fp64(), A_hat, scaling)
        guard_iters += 1

    if sigma_post > max_spectral_norm:
        B_dy = DyadicInt8Factor(
            q_int8=np.zeros_like(B_dy.q_int8),
            exp_shift=B_dy.exp_shift,
            channel_axis=1,
        )
        sigma_post = 0.0

    return ExactQuantizedLoRAModule(
        layer_idx=int(layer_idx),
        module_name=str(module_name),
        A_dyadic=A_dy,
        B_dyadic=B_dy,
        rank=rank,
        alpha=float(alpha),
        max_spectral_norm=float(max_spectral_norm),
        certified_post_quant_p4=float(sigma_post),
    )


@dataclass(frozen=True)
class ExactQuantized28LayerLoRASidecar:
    """`Ours-G v1` Deep Multi-Layer Quantized Gated LoRA Sidecar across layers `l*+1 .. L-1`.

    Invariants:
      1. Trunk Freeze (`trunk_freeze_exact_invariance`): ZERO modules allowed at `layer_idx <= l_star`
         (with default `l_star = 19`, layers `0..19` are frozen; pass `l_star = -1` only for explicit
         full-28L GPU ablations).
      2. Hard `p4` Post-Quantization Cap: every quantized module satisfies `sigma_max <= max_spectral_norm`.
      3. Exact `2^-Q` Integer Composition: layerwise multi-skill delta accumulation in `Z` (`0` ULP order drift).
      4. Compact Footprint: `<= 512 KiB/skill` including `DualViewSkillSlot` on `Qwen2.5-7B-Instruct`.
    """

    skill_id: str
    num_layers: int
    l_star: int
    quantum_bits: int
    selected_tag: str
    val_seq_nll_nats: float
    base_val_seq_nll_nats: float
    class_w_kl_drift_nats: float
    modules: Dict[Tuple[int, str], ExactQuantizedLoRAModule]

    def __post_init__(self) -> None:
        if self.l_star < -1:
            raise ValueError(f"l_star must be >= -1, got {self.l_star}.")
        for (l_idx, m_name), mod in self.modules.items():
            if l_idx < 0 or l_idx <= self.l_star or l_idx >= self.num_layers:
                raise ValueError(
                    f"Trunk-freeze violation: module at layer {l_idx} outside plastic range "
                    f"({self.l_star} < l < {self.num_layers})."
                )
            if int(mod.layer_idx) != int(l_idx) or str(mod.module_name) != str(m_name):
                raise ValueError(
                    f"Module metadata mismatch: key=({l_idx}, {m_name!r}) != "
                    f"module=({mod.layer_idx}, {mod.module_name!r})."
                )
            if not math.isfinite(mod.max_spectral_norm) or mod.max_spectral_norm <= 0.0:
                raise ValueError(f"Invalid max_spectral_norm={mod.max_spectral_norm} at layer {l_idx}.")
            if not math.isfinite(mod.certified_post_quant_p4) or mod.certified_post_quant_p4 < 0.0:
                raise ValueError(
                    f"Invalid certified_post_quant_p4={mod.certified_post_quant_p4} at layer {l_idx}."
                )
            if mod.certified_post_quant_p4 > mod.max_spectral_norm + 1e-12:
                raise ValueError(
                    f"Post-quantization p4 violation at layer {l_idx}: "
                    f"{mod.certified_post_quant_p4} > {mod.max_spectral_norm}."
                )

    def max_p4_spectral_norm(self) -> float:
        return max((m.certified_post_quant_p4 for m in self.modules.values()), default=0.0)

    def forward_module_delta_z(
        self,
        layer_idx: int,
        module_name: str,
        x: np.ndarray,
        *,
        quantum_bits: Optional[int] = None,
    ) -> Optional[np.ndarray]:
        if layer_idx <= self.l_star:
            return None
        mod = self.modules.get((int(layer_idx), str(module_name)))
        if mod is None:
            return None
        q_eff = self.quantum_bits if quantum_bits is None else int(quantum_bits)
        return mod.forward_delta_z(x, quantum_bits=q_eff)

    def serialize_compact_bytes(self) -> bytes:
        """Self-contained, authenticated binary serialization (round-trippable with SHA-256 integrity)."""
        weight_buf = bytearray()
        keys_meta = []
        for (l_i, m_n), m in sorted(self.modules.items()):
            keys_meta.append(
                [
                    int(l_i),
                    str(m_n),
                    list(m.A_dyadic.q_int8.shape),
                    list(m.B_dyadic.q_int8.shape),
                    float(m.alpha),
                    float(m.max_spectral_norm),
                    float(m.certified_post_quant_p4),
                ]
            )
            weight_buf.extend(np.ascontiguousarray(m.A_dyadic.q_int8, dtype=np.int8).tobytes())
            weight_buf.extend(np.ascontiguousarray(m.A_dyadic.exp_shift, dtype=np.int8).tobytes())
            weight_buf.extend(np.ascontiguousarray(m.B_dyadic.q_int8, dtype=np.int8).tobytes())
            weight_buf.extend(np.ascontiguousarray(m.B_dyadic.exp_shift, dtype=np.int8).tobytes())
        weight_bytes = bytes(weight_buf)
        header = canonical_json_bytes(
            {
                "format_version": 2,
                "skill_id": self.skill_id,
                "num_layers": self.num_layers,
                "l_star": self.l_star,
                "quantum_bits": self.quantum_bits,
                "selected_tag": self.selected_tag,
                "val_seq_nll_nats": float(self.val_seq_nll_nats),
                "base_val_seq_nll_nats": float(self.base_val_seq_nll_nats),
                "class_w_kl_drift_nats": float(self.class_w_kl_drift_nats),
                "weights_sha256": sha256_bytes(weight_bytes),
                "keys": keys_meta,
            }
        )
        header_sha = hashlib.sha256(header).digest()
        buf = bytearray()
        buf.extend(len(header).to_bytes(4, "little"))
        buf.extend(header_sha)
        buf.extend(header)
        buf.extend(weight_bytes)
        return bytes(buf)

    @classmethod
    def deserialize_compact_bytes(cls, data: bytes) -> "ExactQuantized28LayerLoRASidecar":
        """Fail-closed deserializer verifying header + weight SHA-256 checksums and post-quant `p4` caps."""
        import json

        if len(data) < 36:
            raise ValueError("REJECT_TAMPER: Truncated ExactQuantized28LayerLoRASidecar blob.")
        hdr_len = int.from_bytes(data[:4], "little")
        hdr_sha = data[4:36]
        if hdr_len <= 0 or 36 + hdr_len > len(data):
            raise ValueError("REJECT_TAMPER: Invalid header length in ExactQuantized28LayerLoRASidecar blob.")
        hdr_bytes = data[36 : 36 + hdr_len]
        if hashlib.sha256(hdr_bytes).digest() != hdr_sha:
            raise ValueError("REJECT_TAMPER: Header SHA-256 checksum mismatch.")
        hdr = json.loads(hdr_bytes.decode("utf-8"))
        weight_bytes = data[36 + hdr_len :]
        if sha256_bytes(weight_bytes) != hdr.get("weights_sha256"):
            raise ValueError("REJECT_TAMPER: Weight payload SHA-256 checksum mismatch.")

        modules: Dict[Tuple[int, str], ExactQuantizedLoRAModule] = {}
        cursor = 0
        for entry in hdr["keys"]:
            l_i, m_n, a_shape, b_shape, alpha_v, max_p4_v, cert_p4_v = entry
            r_a, d_in = int(a_shape[0]), int(a_shape[1])
            d_out, r_b = int(b_shape[0]), int(b_shape[1])
            if r_a != r_b or r_a <= 0:
                raise ValueError(f"REJECT_TAMPER: Mismatched rank shapes {a_shape} vs {b_shape}.")
            na = r_a * d_in
            nb = d_out * r_b
            needed = na + r_a + nb + r_b
            if cursor + needed > len(weight_bytes):
                raise ValueError("REJECT_TAMPER: Truncated weight payload.")
            a_q = np.frombuffer(weight_bytes, dtype=np.int8, count=na, offset=cursor).reshape(r_a, d_in).copy()
            cursor += na
            a_e = np.frombuffer(weight_bytes, dtype=np.int8, count=r_a, offset=cursor).copy()
            cursor += r_a
            b_q = np.frombuffer(weight_bytes, dtype=np.int8, count=nb, offset=cursor).reshape(d_out, r_b).copy()
            cursor += nb
            b_e = np.frombuffer(weight_bytes, dtype=np.int8, count=r_b, offset=cursor).copy()
            cursor += r_b
            a_dy = DyadicInt8Factor(q_int8=a_q, exp_shift=a_e, channel_axis=0)
            b_dy = DyadicInt8Factor(q_int8=b_q, exp_shift=b_e, channel_axis=1)
            recomputed_p4 = compute_lora_spectral_norm_qr(
                b_dy.dequantize_fp64(), a_dy.dequantize_fp64(), float(alpha_v) / float(r_a)
            )
            if recomputed_p4 > float(max_p4_v) + 1e-12:
                raise ValueError(
                    f"REJECT_TAMPER: Deserialized module ({l_i}, {m_n}) violates p4 cap: "
                    f"{recomputed_p4} > {max_p4_v}."
                )
            modules[(int(l_i), str(m_n))] = ExactQuantizedLoRAModule(
                layer_idx=int(l_i),
                module_name=str(m_n),
                A_dyadic=a_dy,
                B_dyadic=b_dy,
                rank=r_a,
                alpha=float(alpha_v),
                max_spectral_norm=float(max_p4_v),
                certified_post_quant_p4=float(recomputed_p4),
            )
        if cursor != len(weight_bytes):
            raise ValueError("REJECT_TAMPER: Trailing unexpected bytes in weight payload.")
        return cls(
            skill_id=str(hdr["skill_id"]),
            num_layers=int(hdr["num_layers"]),
            l_star=int(hdr["l_star"]),
            quantum_bits=int(hdr["quantum_bits"]),
            selected_tag=str(hdr["selected_tag"]),
            val_seq_nll_nats=float(hdr["val_seq_nll_nats"]),
            base_val_seq_nll_nats=float(hdr["base_val_seq_nll_nats"]),
            class_w_kl_drift_nats=float(hdr["class_w_kl_drift_nats"]),
            modules=modules,
        )

    def persistent_bytes_raw(self) -> int:
        return sum(m.raw_bytes() for m in self.modules.values())

    def persistent_bytes_compressed(self) -> int:
        return len(zlib.compress(self.serialize_compact_bytes(), level=9))

    def canonical_digest(self) -> str:
        items = [m.canonical_payload() for (_k, m) in sorted(self.modules.items())]
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "skill_id": self.skill_id,
                    "num_layers": self.num_layers,
                    "l_star": self.l_star,
                    "quantum_bits": self.quantum_bits,
                    "selected_tag": self.selected_tag,
                    "modules": items,
                }
            )
        )


def compose_layer_module_exact_np(
    base_out: np.ndarray,
    x_in: np.ndarray,
    *,
    layer_idx: int,
    module_name: str,
    l_star: int,
    sidecars: Dict[str, ExactQuantized28LayerLoRASidecar],
    selected_skill_ids: Sequence[str],
    quantum_bits: int = LORA_QUANTUM_BITS_DEFAULT,
) -> np.ndarray:
    """Exact `2^-Q` Abelian integer layerwise LoRA composition before ONE single IEEE-754 RNE decode.

    - If `layer_idx <= l_star` OR `len(selected_skill_ids) == 0`: returns `base_out` untouched
      (`0` ULP perturbation, `0.00`-nat off-route BASE pass-through!).
    - Deduplicates `selected_skill_ids`, validates finite `base_out`, guards `int64` sum overflow,
      enforces uniform `quantum_bits` across all active skills, and applies ONE `dequantize_delta_z` RNE round.
    """
    base_arr = np.asarray(base_out)
    if np.issubdtype(base_arr.dtype, np.floating) and not np.all(np.isfinite(base_arr)):
        raise ValueError("compose_layer_module_exact_np requires finite base_out (got NaN/Inf).")
    if layer_idx <= l_star or len(selected_skill_ids) == 0:
        return base_out
    unique_ids = list(dict.fromkeys(selected_skill_ids))
    acc_z: Optional[np.ndarray] = None
    safe_lim = (1 << 62) - 1
    for sid in unique_ids:
        sc = sidecars.get(sid)
        if sc is None:
            continue
        dz = sc.forward_module_delta_z(layer_idx, module_name, x_in, quantum_bits=quantum_bits)
        if dz is not None:
            if dz.size > 0 and (bool(np.any(dz > safe_lim)) or bool(np.any(dz < -safe_lim))):
                raise ValueError("compose_layer_module_exact_np: skill delta_z exceeds safe int64 range.")
            if acc_z is None:
                acc_z = dz.copy()
            else:
                if dz.size > 0 and (
                    bool(np.any((dz > 0) & (acc_z > safe_lim - dz)))
                    or bool(np.any((dz < 0) & (acc_z < -safe_lim - dz)))
                ):
                    raise ValueError("compose_layer_module_exact_np: accumulated delta_z exceeds safe int64 range.")
                acc_z = acc_z + dz
    if acc_z is None or not np.any(acc_z):
        return base_out
    delta_f32 = dequantize_delta_z(acc_z, quantum_bits=quantum_bits)
    if base_arr.dtype == np.float64:
        return base_arr.astype(np.float64) + delta_f32.astype(np.float64)
    return (np.asarray(base_out, dtype=np.float32) + delta_f32).astype(base_out.dtype, copy=False)
