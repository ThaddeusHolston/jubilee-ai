"""Plane 2 (Routing v3 + Compositional 6-Lane + Lifelong 10k PQ):
FrozenHViewProjector, FrozenClassWRouterAnchor, OwnRoutePromptSkeleton,
Adversarial-Proof Own-Route C* Router (`DualViewCStarRouter v3`),
Centered-Tangent PPCA Mahalanobis Gate (sign-canonicalized + Class-W concave-clipped),
Class-W Anchored Neyman-Pearson LLR + Single Joint Conformal Calibration,
Frozen-Codebook `O(log K)` Exact-Deletion BnB & `10,000+`-Skill `HierarchicalPQCodebookIndex`,
and 6-Lane Compositional Gate (`Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`).

Formal Lean 4.36.0 Lineage (`lean/JubileeAlgebraicArmor.lean`, `lean/JubileeV1Capstone.lean`,
`lean/Track2OwnRouteV3Verified.lean`, `lean/Track3NonOrthogonalComposition.lean`, `lean/LifelongJubileeTrack4.lean`):
  - `T1B_equal_law_equal_decision`, `refusal_axis_witness`, `Cstar`, `liveTP_remove_wins`
  - `uncentered_subspace_wrapper_spoof_witness`, `self_zscore_sibling_inversion_witness`,
    `cross_skill_discrim_breaks_delsha_witness`
  - `own_route_v3_delsha_zero`, `v3_content_format_injection_contraction`,
    `monotone_safety_override_under_injection`, `v3_cstar_anti_shadowing_and_orphan_to_base`
  - `hierarchical_pq_10k_hot_eq_cold`, `stage1_centroid_radius_prune_sound`
"""

from __future__ import annotations

from collections import Counter
import hashlib
import heapq
import math
import re
import unicodedata
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple, Union

import numpy as np

from .audit_ledger import (
    CStarTwoPhaseSemilattice,
    canonical_json_bytes,
    sha256_array,
    sha256_bytes,
)


class SkillLane(str, Enum):
    """6-Axis Compositional Lane Lattice enforcing `SAFETY ≻ CONTENT ⊕ DOMAIN ⊕ FORMAT ⊕ STYLE ⊕ TOOL`."""

    CONTENT = "content"
    DOMAIN = "domain"
    FORMAT = "format"
    STYLE = "style"
    TOOL = "tool"
    SAFETY = "safety"


NON_SAFETY_SKILL_LANES: Tuple[SkillLane, ...] = (
    SkillLane.CONTENT,
    SkillLane.DOMAIN,
    SkillLane.FORMAT,
    SkillLane.STYLE,
    SkillLane.TOOL,
)


@dataclass(frozen=True)
class RouterConfig:
    """`DualViewCStarRouter v3` & `LifelongJubilee v1` Own-Route C* Router hyperparameters.

    Router Memory/Accuracy Profiles (`router_profile`):
      - `"high_accuracy_v3"` (default Track 2 profile, `~545 KiB/skill` at Qwen2.5-7B + BGE-M3 dims):
          Full 32-medoid vMF + Centered-Tangent Ledoit-Wolf PPCA Class-W Log-Likelihood Ratios,
          single joint conformal calibration, own-route token-DF skeleton extraction, and
          payload/span/mid-layer dual-consistency guards.
      - `"compact_64kib"` (Track 4 `K-L1` lifelong budget profile, `<= 64 KiB/skill` with codec):
          8-medoid compact 5-gate Dual-View `(E + H)` + 16D OOF subspace slot (`ppca_E=None`),
          matching `LifelongJubileeTrack4.iso_memory_64kib_qwen7b_certificate`.

    Index Backend Modes (`index_backend`):
      - `"hierarchical_pq"` (default scalable 10,000+ skill backend):
          Uses `HierarchicalPQCodebookIndex` (3-level `32x32x32` immutable cross-polytope PQ trees +
          L1-cached 64-D Cauchy-Schwarz Stage-1 zero-false-negative filter; `DelSHA == 0`).
      - `"exact_bnb"` (deductive Branch-and-Bound brute-force parity mode):
          Uses `FrozenCodebookBucketIndex` (`100%` zero-FN brute-force parity + `DelSHA == 0`).
      - `"brute_force"` (reference `O(K)` linear scan):
          Disables tree pre-filtering (`100%` brute-force parity + `DelSHA == 0`).
    """

    router_profile: str = "high_accuracy_v3"
    k_prototypes: int = 32
    k_payload_prototypes: int = 24
    medoid_weight: float = 0.55
    centroid_weight: float = 0.45
    q_route: float = 0.008
    envelope_q: float = 0.003
    slack_e: float = 0.015
    slack_h: float = 0.015
    slack_z: float = 0.22
    subspace_k: int = 16
    subspace_folds: int = 5
    slack_sub_e: float = 0.012
    slack_sub_h: float = 0.012
    weight_z_e: float = 0.40
    weight_z_h: float = 0.60
    std_floor: float = 0.02

    # v3 Class-W LLR & Centered-Tangent PPCA parameters (Maxwell Pass 2 R1.4 + R2.1 hardened)
    vmf_temp_e: float = 18.0
    vmf_temp_h: float = 16.0
    vmf_temp_pay: float = 16.0
    vmf_mix_alpha: float = 0.72
    ppca_lw_shrink: float = 0.12
    ppca_cw_lw_shrink: float = 0.50
    ppca_eps_cov: float = 1e-4
    ppca_bg_var_eta: float = 0.05
    weight_llr_e: float = 0.44
    weight_llr_h: float = 0.56
    weight_llr_pay: float = 0.38
    weight_llr_sketch: float = 0.22
    weight_llr_h_mid: float = 0.28
    conformal_llr_slack: float = 0.035
    classw_null_quantile: float = 0.985

    # v3 Content-vs-Wrapper & Centered-Tangent Mahalanobis guards
    enable_wrapper_consistency: bool = True
    mahal_slack_ratio: float = 0.30
    mahal_abs_slack: float = 0.35
    wrapper_df_threshold: float = 0.65
    min_payload_tokens: int = 2
    min_split_span_tokens: int = 8
    payload_sketch_dim: int = 192
    slack_pay_e: float = 0.030
    slack_pay_sketch: float = 0.045
    slack_span_e: float = 0.055
    slack_span_sketch: float = 0.075
    slack_wrap_gap: float = 0.055
    slack_layer_gap: float = 0.065

    # Scalable Exact-Deletion Index backends (`hierarchical_pq`, `exact_bnb`, `brute_force`)
    enable_bucket_index: bool = True
    index_backend: str = "hierarchical_pq"
    bucket_branching: int = 4
    bucket_depth: int = 3
    bucket_proj_dim: int = 16
    bucket_seed: int = 20261210
    pq_n_trees: int = 4
    pq_sub_dim: int = 16
    pq_probe_l1: int = 3
    pq_probe_l2: int = 3
    pq_probe_l3: int = 3
    pq_stage1_dim: int = 64
    pq_exact_small_k: int = 64

    @classmethod
    def high_accuracy_v3(cls, **overrides: Any) -> "RouterConfig":
        """Construct the full 32-medoid Centered-Tangent PPCA + Class-W LLR v3 profile."""
        base = cls(router_profile="high_accuracy_v3", k_prototypes=32)
        return replace(base, **overrides) if overrides else base

    @classmethod
    def compact_64kib(cls, **overrides: Any) -> "RouterConfig":
        """Construct Track 4's compact `<= 64 KiB/skill` lifelong codec profile (`K-L1`)."""
        base = cls(
            router_profile="compact_64kib",
            k_prototypes=8,
            q_route=0.02,
            slack_e=0.008,
            slack_h=0.008,
            slack_z=0.18,
            slack_sub_e=0.008,
            slack_sub_h=0.008,
        )
        return replace(base, **overrides) if overrides else base


def _l2_normalize_rows(x: np.ndarray) -> np.ndarray:
    x64 = np.asarray(x, dtype=np.float64)
    if x64.ndim == 1:
        x64 = x64[None, :]
    return x64 / np.maximum(np.linalg.norm(x64, axis=1, keepdims=True), 1e-12)


def _fp16_unit_rows(x_unit: np.ndarray) -> np.ndarray:
    q = np.asarray(x_unit, dtype=np.float16).astype(np.float64)
    if q.ndim == 1:
        q = q[None, :]
    return q / np.maximum(np.linalg.norm(q, axis=1, keepdims=True), 1e-12)


def _fp16_unit_vec(v: np.ndarray) -> np.ndarray:
    q = np.asarray(v, dtype=np.float16).astype(np.float64)
    return q / max(float(np.linalg.norm(q)), 1e-12)


def _fp16_roundtrip_vec(v: np.ndarray) -> np.ndarray:
    return np.asarray(v, dtype=np.float16).astype(np.float64)


def _canonical_row_sort(x_u: np.ndarray) -> np.ndarray:
    """Deterministically sort unit rows in canonical value order (invariant to all n! row permutations)."""
    arr = np.asarray(x_u, dtype=np.float64)
    if arr.ndim != 2 or arr.shape[0] <= 1:
        return arr
    # Normalize -0.0 -> +0.0 before byte-key sorting for bit-exact cross-platform stability
    clean = np.where(arr == 0.0, 0.0, arr)
    keys = [clean[i].tobytes() for i in range(clean.shape[0])]
    order = sorted(range(clean.shape[0]), key=lambda idx: keys[idx])
    return np.ascontiguousarray(clean[order], dtype=np.float64)


def _canonicalize_degenerate_svd_basis(
    svals: np.ndarray,
    vt: np.ndarray,
    k_out: int,
    *,
    deg_rel_tol: float = 1e-7,
) -> np.ndarray:
    """Maxwell Pass 2 (`R2.1+`): Canonicalize singular-vector bases even under exact or near-exact
    repeated singular values (`|sigma_i - sigma_j| <= deg_rel_tol * sigma_max`).

    For any degenerate cluster `V_cluster` (`[m, d]`), the orthogonal projector `P = V_cluster.T @ V_cluster`
    is strictly invariant to arbitrary `O(m)` basis rotations inside the eigenspace. Greedily
    Gram-Schmidt orthogonalizing canonical coordinate projections `P[:, j]` (`j = 0..d-1`) produces a
    unique rotation-invariant orthonormal basis before `fp16` roundtrip and pivot sign fixing.
    """
    k_eff = max(1, min(int(k_out), int(vt.shape[0])))
    sv = np.asarray(svals, dtype=np.float64)
    if sv.size == 0:
        return np.array(vt[:k_eff], dtype=np.float64, copy=True)

    tol = float(deg_rel_tol) * max(float(sv[0]), 1.0)
    out_rows: List[np.ndarray] = []
    n_sv = int(sv.shape[0])
    i = 0
    while i < k_eff and i < n_sv:
        j = i + 1
        while j < n_sv and abs(float(sv[j - 1]) - float(sv[j])) <= tol:
            j += 1
        need = min(j - i, k_eff - len(out_rows))
        if j - i == 1:
            out_rows.append(np.array(vt[i], dtype=np.float64, copy=True))
        else:
            v_cl = np.asarray(vt[i:j], dtype=np.float64)
            # Rotation-invariant projector P = V^T V (represented via columns P[:, c] = V^T @ V[:, c])
            dim = int(v_cl.shape[1])
            chosen: List[np.ndarray] = []
            for thresh in (1e-5, 1e-9, 1e-13):
                if len(chosen) >= need:
                    break
                for c in range(dim):
                    if len(chosen) >= need:
                        break
                    col = v_cl.T @ v_cl[:, c]
                    for u_prev in chosen:
                        col = col - float(np.dot(u_prev, col)) * u_prev
                    nrm = float(np.linalg.norm(col))
                    if nrm > thresh:
                        u_vec = col / nrm
                        if u_vec[c] < 0.0:
                            u_vec = -u_vec
                        chosen.append(u_vec)
            # Fallback if subspace was numerically rank-deficient beyond 1e-13
            idx_fb = 0
            while len(chosen) < need and idx_fb < v_cl.shape[0]:
                cand = v_cl[idx_fb].copy()
                for u_prev in chosen:
                    cand = cand - float(np.dot(u_prev, cand)) * u_prev
                nrm = float(np.linalg.norm(cand))
                if nrm > 1e-15:
                    chosen.append(cand / nrm)
                idx_fb += 1
            out_rows.extend(chosen[:need])
        i = j

    return np.ascontiguousarray(np.vstack(out_rows[:k_eff]), dtype=np.float64)


def _canonicalize_orthonormal_rows_fp16(rows_raw: np.ndarray) -> np.ndarray:
    """Maxwell Pass 2 (`R2.1`): Sign-canonicalize every singular vector row (`[k, dim]`) via
    largest-magnitude pivot strictly positive BEFORE `fp16` roundtrip, followed by positive-`R`-diagonal
    thin QR + post-QR pivot sign fixing so `DelSHA == 0` stays bit-exact across CPU/BLAS thread counts.
    """
    u_work = np.array(rows_raw, dtype=np.float64, copy=True)
    if u_work.ndim == 1:
        u_work = u_work[None, :]
    for i in range(u_work.shape[0]):
        piv = int(np.argmax(np.abs(u_work[i])))
        if u_work[i, piv] < 0.0:
            u_work[i] = -u_work[i]
    u_fp16 = u_work.astype(np.float16).astype(np.float64)
    q_orth, r_orth = np.linalg.qr(u_fp16.T, mode="reduced")
    q_orth = q_orth * np.where(np.diag(r_orth) >= 0.0, 1.0, -1.0)[None, :]
    u_orth = np.ascontiguousarray(q_orth.T, dtype=np.float64)
    for i in range(u_orth.shape[0]):
        piv = int(np.argmax(np.abs(u_orth[i])))
        if u_orth[i, piv] < 0.0:
            u_orth[i] = -u_orth[i]
    return u_orth


def _logsumexp_1d(vals: np.ndarray) -> float:
    v = np.asarray(vals, dtype=np.float64)
    m = float(np.max(v))
    return m + math.log(max(float(np.sum(np.exp(v - m))), 1e-300))


def _logsumexp_rows(mat: np.ndarray) -> np.ndarray:
    x = np.asarray(mat, dtype=np.float64)
    m = np.max(x, axis=-1, keepdims=True)
    return (m[..., 0] + np.log(np.maximum(np.sum(np.exp(x - m), axis=-1), 1e-300))).astype(np.float64)


def _conformal_lower_quantile(vals: np.ndarray, alpha: float) -> float:
    """Finite-sample lower conformal order statistic at miscoverage `alpha`."""
    v = np.sort(np.asarray(vals, dtype=np.float64).ravel())
    n = int(v.size)
    if n == 0:
        return 0.0
    rank = max(0, min(n - 1, int(math.floor((n + 1) * max(0.0, float(alpha)))) - 1))
    return float(v[rank])


def _conformal_upper_quantile(vals: np.ndarray, alpha: float) -> float:
    """Finite-sample upper conformal order statistic at upper tail `alpha`."""
    v = np.sort(np.asarray(vals, dtype=np.float64).ravel())
    n = int(v.size)
    if n == 0:
        return 0.0
    idx = min(n - 1, max(0, int(math.ceil((n + 1) * (1.0 - max(0.0, float(alpha))))) - 1))
    return float(v[idx])


def build_immutable_orthonormal_basis(
    class_w_states: Optional[np.ndarray],
    target_dim: int,
    full_dim: int,
    seed: int,
) -> np.ndarray:
    """Build an immutable `[m, full_dim]` orthonormal basis strictly from Class-W states + fixed seed.

    Zero revocable task data enters this basis (`DelSHA == 0`). Positive-diagonal R sign fixing
    guarantees bit-identical QR bases across LAPACK/BLAS implementations.
    """
    m = max(1, min(int(target_dim), int(full_dim)))
    rng = np.random.default_rng(int(seed))
    if class_w_states is not None and np.asarray(class_w_states).size > 0:
        cw = _canonical_row_sort(_l2_normalize_rows(np.asarray(class_w_states, dtype=np.float64)))
        _, svals, vt = np.linalg.svd(cw, full_matrices=False)
        k_cw = min(m, int(np.sum(svals > 1e-9)), vt.shape[0])
        if k_cw > 0:
            basis_cw = _canonicalize_degenerate_svd_basis(svals, vt, k_cw)
            for i in range(k_cw):
                piv = int(np.argmax(np.abs(basis_cw[i])))
                if basis_cw[i, piv] < 0.0:
                    basis_cw[i] = -basis_cw[i]
        else:
            basis_cw = np.zeros((0, int(full_dim)), dtype=np.float64)
    else:
        k_cw = 0
        basis_cw = np.zeros((0, int(full_dim)), dtype=np.float64)

    if k_cw == m:
        q, r = np.linalg.qr(basis_cw.T, mode="reduced")
        q = q * np.where(np.diag(r) >= 0.0, 1.0, -1.0)[None, :]
        return np.ascontiguousarray(q.T, dtype=np.float64)

    rem = rng.normal(0.0, 1.0, size=(m - k_cw, int(full_dim)))
    if k_cw > 0:
        rem = rem - (rem @ basis_cw.T) @ basis_cw
    stacked = np.vstack([basis_cw, rem]).T if k_cw > 0 else rem.T
    q, r = np.linalg.qr(stacked, mode="reduced")
    q = q * np.where(np.diag(r) >= 0.0, 1.0, -1.0)[None, :]
    return np.ascontiguousarray(q.T, dtype=np.float64)


def deterministic_k_medoids(x_unit: np.ndarray, k: int) -> List[int]:
    """Deterministic greedy-spread + PAM refinement k-medoids (zero RNG -> DelSHA == 0)."""
    n = x_unit.shape[0]
    k_eff = max(1, min(int(k), n))
    sim = x_unit @ x_unit.T
    first = int(np.argmax(np.mean(sim, axis=1)))
    medoids = [first]
    while len(medoids) < k_eff:
        max_sim = np.max(sim[:, medoids], axis=1)
        for m in medoids:
            max_sim[m] = 2.0
        medoids.append(int(np.argmin(max_sim)))
    for _ in range(5):
        assign = np.argmax(sim[:, medoids], axis=1)
        new_m: List[int] = []
        for ci in range(k_eff):
            members = np.where(assign == ci)[0]
            if members.size == 0:
                new_m.append(medoids[ci])
            else:
                sub = sim[np.ix_(members, members)]
                new_m.append(int(members[int(np.argmax(np.mean(sub, axis=1)))]))
        if new_m == medoids:
            break
        medoids = new_m
    return medoids


# ---------------------------------------------------------------------------
# 1. Immutable Class-W Projectors & Centered-Tangent PPCA Density Models
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FrozenHViewProjector:
    """Immutable View-H normalizer built ONCE from frozen RMSNorm gain `g_final` and
    disjoint neutral Class-W hidden states `H_classw` (ZERO task data!):

        h_view = normalize((h / g_safe) - mu_cw_unw)

    Eliminates RMSNorm outlier-channel distortion (~11x on Qwen2.5-7B) and final-token
    anisotropy sinks while guaranteeing `DelSHA == 0` under all enrollments and excisions.
    """

    g_safe: np.ndarray       # [d] fp64
    mu_cw_unw: np.ndarray    # [d] fp64

    def project(self, H: np.ndarray) -> np.ndarray:
        arr = np.asarray(H, dtype=np.float64)
        squeeze = arr.ndim == 1
        if squeeze:
            arr = arr[None, :]
        h_unw = arr / self.g_safe[None, :]
        out = _l2_normalize_rows(h_unw - self.mu_cw_unw[None, :])
        return out[0] if squeeze else out

    def sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "g_safe_sha": sha256_array(self.g_safe, normalize_signed_zero=True),
                    "mu_cw_unw_sha": sha256_array(self.mu_cw_unw, normalize_signed_zero=True),
                }
            )
        )


def fit_frozen_h_view_projector(
    g_final: np.ndarray,
    H_classw: np.ndarray,
) -> FrozenHViewProjector:
    """Fit immutable `FrozenHViewProjector` strictly from frozen `g_final` and disjoint Class-W states."""
    g64 = np.asarray(g_final, dtype=np.float64)
    g_safe = np.where(np.abs(g64) > 1e-6, g64, 1e-6)
    cw = np.asarray(H_classw, dtype=np.float64)
    if cw.ndim == 1:
        cw = cw[None, :]
    cw_unw = cw / g_safe[None, :]
    mu_cw_unw = np.mean(cw_unw, axis=0)
    return FrozenHViewProjector(g_safe=g_safe, mu_cw_unw=mu_cw_unw)


@dataclass(frozen=True)
class CenteredTangentPPCAModel:
    """Own-route or Class-W centered-tangent Ledoit-Wolf PPCA covariance & density model.

    Decomposes centered residual `r = x_u - mu_raw` via sign-canonicalized orthonormal tangent
    basis `U_orth` (`[k, d]`) with regularized principal variances `eig_reg` (`[k]`) and
    orthogonal-complement floor variance `var_perp`:
      - Dimension-normalized Mahalanobis squared distance:
          `D^2(x_u) = (1 / d) * (sum_j (<u_j, r>^2 / eig_reg[j]) + ||r_perp||^2 / var_perp)`
      - Dimension-normalized Gaussian log-density (up to `-0.5 * log(2*pi)`):
          `ell(x_u) = -0.5 * (D^2(x_u) + logdet_norm)`
    """

    mu_raw_fp16: np.ndarray   # [d] fp64 roundtripped from fp16
    u_orth_fp16: np.ndarray   # [k, d] sign-canonicalized orthonormal rows from fp16 + QR
    eig_reg: np.ndarray       # [k] fp64
    var_perp: float
    logdet_norm: float
    dim: int

    def score_mahal_and_logp_single(self, x_u: np.ndarray) -> Tuple[float, float, float]:
        """Return `(mahal_norm_sq, perp_norm_sq, log_density_norm)` in O(k * d)."""
        r = x_u - self.mu_raw_fp16
        r_sq = float(np.dot(r, r))
        u_proj = self.u_orth_fp16 @ r
        par_sq = float(np.dot(u_proj, u_proj))
        perp_sq = max(0.0, r_sq - par_sq)
        d_inv = 1.0 / float(max(self.dim, 1))
        mahal = d_inv * (float(np.sum((u_proj * u_proj) / self.eig_reg)) + perp_sq / self.var_perp)
        perp_term = d_inv * (perp_sq / self.var_perp)
        log_p = -0.5 * (mahal + self.logdet_norm)
        return mahal, perp_term, log_p

    def score_mahal_and_logp_batch(self, X_u: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        r = X_u - self.mu_raw_fp16[None, :]
        r_sq = np.sum(r * r, axis=1)
        u_proj = r @ self.u_orth_fp16.T
        par_sq = np.sum(u_proj * u_proj, axis=1)
        perp_sq = np.maximum(0.0, r_sq - par_sq)
        d_inv = 1.0 / float(max(self.dim, 1))
        mahal = d_inv * (np.sum((u_proj * u_proj) / self.eig_reg[None, :], axis=1) + perp_sq / self.var_perp)
        perp_term = d_inv * (perp_sq / self.var_perp)
        log_p = -0.5 * (mahal + self.logdet_norm)
        return mahal, perp_term, log_p

    def canonical_payload(self) -> Dict[str, Any]:
        return {
            "dim": self.dim,
            "mu_raw_sha": sha256_array(self.mu_raw_fp16.astype(np.float16), normalize_signed_zero=True),
            "u_orth_sha": sha256_array(self.u_orth_fp16.astype(np.float16), normalize_signed_zero=True),
            "eig_reg": [round(float(v), 10) for v in self.eig_reg.tolist()],
            "var_perp": round(float(self.var_perp), 10),
            "logdet_norm": round(float(self.logdet_norm), 10),
        }


def fit_centered_tangent_ppca(
    x_raw: np.ndarray,
    k_sub: int,
    *,
    lw_shrink: float = 0.12,
    eps_cov: float = 1e-4,
    bg_var: Optional[float] = None,
    bg_var_eta: float = 0.05,
) -> CenteredTangentPPCAModel:
    """Deterministically fit centered-tangent Ledoit-Wolf shrinkage PPCA (zero RNG -> DelSHA == 0).

    Includes Maxwell Pass 2 (`R2.1` + `R1.4`) hardenings:
      1. `R2.1`: Pivot-positive SVD + positive-`R`-diagonal QR sign canonicalization on `U_orth`
         for bit-exact `DelSHA == 0` across CPU/BLAS thread counts.
      2. `R1.4`: When `bg_var` (Class-W background variance floor `lambda_min(Sigma_W)`) is supplied,
         enforces `eig_reg <= (1 - eta) * bg_var` and `var_perp <= (1 - eta)^2 * bg_var` so
         `Sigma_t <= (1 - eta) * Sigma_W`, guaranteeing global strict concavity of the PPCA
         log-likelihood ratio `ell_t(x) - ell_W(x)` around `mu_t` (zero quadric inversion).
    """
    x_u = _canonical_row_sort(_l2_normalize_rows(x_raw))
    n, dim = x_u.shape
    mu_raw = _fp16_roundtrip_vec(np.mean(x_u, axis=0))
    delta = x_u - mu_raw[None, :]
    denom = float(max(n - 1, 1))
    k_eff = max(1, min(int(k_sub), max(1, (n - 1) // 2), max(1, dim - 1)))
    eta = float(min(max(bg_var_eta, 1e-4), 0.5))

    if n <= 2:
        u_eye = np.zeros((1, dim), dtype=np.float64)
        u_eye[0, 0] = 1.0
        iso_v = max(float(np.sum(delta * delta)) / float(max(dim, 1)), 1e-3) + float(eps_cov)
        if bg_var is not None and float(bg_var) > 0.0:
            iso_v = max(min(iso_v, (1.0 - eta) * float(bg_var)), 1e-12)
        return CenteredTangentPPCAModel(
            mu_raw_fp16=mu_raw,
            u_orth_fp16=u_eye,
            eig_reg=np.array([iso_v], dtype=np.float64),
            var_perp=iso_v,
            logdet_norm=math.log(iso_v),
            dim=dim,
        )

    _, s_vals, vt = np.linalg.svd(delta, full_matrices=False)
    k_actual = max(1, min(k_eff, vt.shape[0]))
    vt_canon = _canonicalize_degenerate_svd_basis(s_vals, vt, k_actual)
    u_orth = _canonicalize_orthonormal_rows_fp16(vt_canon)

    proj = delta @ u_orth.T
    eig_emp = np.sum(proj * proj, axis=0) / denom
    tr_tot = float(np.sum(delta * delta)) / denom
    tr_par = float(np.sum(eig_emp))
    tr_perp = max(0.0, tr_tot - tr_par)
    iso_mean = tr_tot / float(max(dim, 1))

    beta = float(min(max(lw_shrink, 0.01), 0.95))
    raw_perp = tr_perp / float(max(dim - u_orth.shape[0], 1))
    var_perp = max((1.0 - beta) * raw_perp + beta * iso_mean + float(eps_cov), float(eps_cov))
    eig_reg = np.maximum((1.0 - beta) * eig_emp + beta * iso_mean + float(eps_cov), var_perp)

    if bg_var is not None and float(bg_var) > 0.0:
        cap = max((1.0 - eta) * float(bg_var), 1e-12)
        floor_safe = min(float(eps_cov), 0.5 * cap)
        var_perp = max(min(var_perp, cap * (1.0 - eta)), floor_safe)
        eig_reg = np.clip(eig_reg, var_perp, cap)

    k_fin = int(u_orth.shape[0])
    logdet_norm = (
        float(np.sum(np.log(eig_reg))) + float(max(dim - k_fin, 0)) * math.log(var_perp)
    ) / float(max(dim, 1))
    return CenteredTangentPPCAModel(
        mu_raw_fp16=mu_raw,
        u_orth_fp16=u_orth,
        eig_reg=eig_reg,
        var_perp=float(var_perp),
        logdet_norm=float(logdet_norm),
        dim=dim,
    )


# ---------------------------------------------------------------------------
# 2. Deterministic Own-Route Token-DF Skeleton & Zero-Dependency Payload Sketch
# ---------------------------------------------------------------------------

_TOKEN_RE = re.compile(r"[^\W]+", re.UNICODE)
_CLAUSE_SPLIT_RE = re.compile(r"[\r\n]+|(?<=[.!?;:])\s+")
_CONFUSABLE_TRANS = str.maketrans(
    {
        # Common Cyrillic & Greek homoglyphs mapped to ASCII
        "\u0430": "a", "\u0410": "A",
        "\u0432": "b", "\u0412": "B",
        "\u0441": "c", "\u0421": "C",
        "\u0501": "d", "\u0500": "D",
        "\u0435": "e", "\u0415": "E",
        "\u0455": "s", "\u0405": "S",
        "\u0456": "i", "\u0406": "I",
        "\u0458": "j", "\u0408": "J",
        "\u043a": "k", "\u041a": "K",
        "\u043c": "m", "\u041c": "M",
        "\u043d": "h", "\u041d": "H",
        "\u043e": "o", "\u041e": "O",
        "\u0440": "p", "\u0420": "P",
        "\u0442": "t", "\u0422": "T",
        "\u0443": "y", "\u0423": "Y",
        "\u0445": "x", "\u0425": "X",
        "\u051d": "w", "\u051c": "W",
        "\u03b1": "a", "\u0391": "A",
        "\u03b2": "b", "\u0392": "B",
        "\u03b5": "e", "\u0395": "E",
        "\u03b6": "z", "\u0396": "Z",
        "\u03b7": "h", "\u0397": "H",
        "\u03b9": "i", "\u0399": "I",
        "\u03ba": "k", "\u039a": "K",
        "\u03bc": "m", "\u039c": "M",
        "\u03bd": "v", "\u039d": "N",
        "\u03bf": "o", "\u039f": "O",
        "\u03c1": "p", "\u03a1": "P",
        "\u03c4": "t", "\u03a4": "T",
        "\u03c5": "u", "\u03a5": "Y",
        "\u03c7": "x", "\u03a7": "X",
    }
)
_SAFETY_VOCAB_STOPWORDS: Set[str] = {
    "the", "and", "for", "that", "this", "with", "from", "into", "your", "have", "are",
    "was", "were", "not", "but", "can", "all", "one", "two", "you", "its", "our", "out",
    "use", "how", "why", "who", "what", "when", "where", "which", "answer", "question",
    "review", "sentence", "passage", "paragraph", "premise", "hypothesis", "title",
    "content", "article", "please", "about", "there", "their", "then", "than", "also",
    "just", "more", "some", "such", "only", "very", "will", "would", "could", "should",
}


def _has_stealth_obfuscation(text: str) -> bool:
    """Detect zero-width/format invisibles (`Cf`, e.g. ZWJ/BOM/soft-hyphen) or NUL bytes (`\\x00`)."""
    s = str(text)
    if "\x00" in s:
        return True
    for ch in s:
        if unicodedata.category(ch) == "Cf":
            return True
    return False


def _normalize_prompt_text(text: str, *, strip_null: bool = True) -> str:
    """Deterministic zero-dependency Unicode NFKC + confusable folding + invisible stripping."""
    raw = str(text)
    if strip_null and "\x00" in raw:
        raw = raw.replace("\x00", " ")
    cleaned = "".join(ch for ch in raw if unicodedata.category(ch) != "Cf")
    nfkc = unicodedata.normalize("NFKC", cleaned)
    return nfkc.translate(_CONFUSABLE_TRANS)


def hash_payload_sketch_single(text: str, dim: int = 192, salt: str = "jubilee_v3_pay") -> np.ndarray:
    """Deterministic zero-dependency `blake2b` deduplicated word unigram/bigram + char-4gram unit vector.

    Hardened against hash-padding dilution & tail truncation:
      1. Applies `_normalize_prompt_text` (NFKC + homoglyph folding + Cf stripping).
      2. Deduplicates word unigrams, bigrams, and char-4grams (binary presence weight) so repeating
         a benign phrase `1000x` CANNOT swamp an appended adversarial payload.
      3. Extracts char-4grams across ALL unique tokens (up to 512 unique tokens) instead of a fixed
         `[:256]` byte prefix truncation.
    """
    norm = _normalize_prompt_text(text)
    clean = " ".join(norm.lower().split())
    toks = _TOKEN_RE.findall(clean)
    if not toks:
        toks = ["_empty_payload_"]
    elif len(toks) > 2048:
        # Bounded head+tail window prevents 500 KB prompt-flood CPU DoS (`B15`) while preserving tail injections!
        toks = toks[:1024] + toks[-1024:]

    unique_toks = list(dict.fromkeys(toks))
    grams_set: Dict[str, None] = {}
    for t in unique_toks:
        grams_set[f"w:{t}"] = None
    for i in range(len(toks) - 1):
        grams_set[f"b:{toks[i]}_{toks[i + 1]}"] = None
    joined = "_".join(unique_toks[:512])
    if len(joined) >= 4:
        for i in range(0, len(joined) - 3, 2):
            grams_set[f"c:{joined[i : i + 4]}"] = None

    vec = np.zeros(int(dim), dtype=np.float64)
    d_int = int(dim)
    for g in grams_set.keys():
        dig = hashlib.blake2b(f"{salt}:{g}".encode("utf-8"), digest_size=12).digest()
        i1 = int.from_bytes(dig[0:4], "little") % d_int
        i2 = int.from_bytes(dig[4:8], "little") % d_int
        s1 = 1.0 if (dig[8] & 1) == 0 else -1.0
        s2 = 0.5 if (dig[9] & 1) == 0 else -0.5
        vec[i1] += s1
        vec[i2] += s2
    nrm = float(np.linalg.norm(vec))
    return vec / max(nrm, 1e-12)


def hash_payload_sketch_batch(
    texts: Sequence[str],
    dim: int = 192,
    salt: str = "jubilee_v3_pay",
) -> np.ndarray:
    out = np.zeros((len(texts), int(dim)), dtype=np.float64)
    for i, t in enumerate(texts):
        out[i] = hash_payload_sketch_single(t, dim=dim, salt=salt)
    return out


@dataclass(frozen=True)
class OwnRoutePromptSkeleton:
    """Strictly own-route prompt framing stripper learned ONLY from skill `t`'s `texts_train`.

    Identifies invariant template framing tokens (`DF_t(w) >= df_threshold`) without hardcoded
    task regexes or cross-skill wordlists (`DelSHA == 0`). Even if a white-box attacker omits
    delimiters/newlines, uses Fullwidth/Cyrillic homoglyphs/ZWJs, or interleaves template words
    inside an OOD request, normalizing + stripping `wrapper_tokens` isolates the pure payload tokens.
    """

    wrapper_tokens: Tuple[str, ...]
    has_variable_payload: bool
    min_split_tokens: int = 8
    safety_vocab_tokens: Tuple[str, ...] = ()

    def extract_payload_tokens(self, text: str) -> List[str]:
        norm = _normalize_prompt_text(text)
        toks = _TOKEN_RE.findall(norm.lower())
        if not self.has_variable_payload or not self.wrapper_tokens:
            return toks
        w_set = set(self.wrapper_tokens)
        return [t for t in toks if t not in w_set]

    def extract_payload(self, text: str) -> str:
        rem = self.extract_payload_tokens(text)
        return " ".join(rem) if rem else "_empty_payload_"

    def extract_content_spans(self, text: str) -> Tuple[str, ...]:
        """Return `(full_payload, ...)` conjunctive anti-trojan / anti-sandwich / anti-padding spans."""
        rem = self.extract_payload_tokens(text)
        if not rem:
            return ("_empty_payload_",)
        full_p = " ".join(rem)
        n_rem = len(rem)
        if n_rem < max(4, int(self.min_split_tokens)):
            return (full_p,)

        mid = n_rem // 2
        spans: List[str] = [full_p, " ".join(rem[:mid]), " ".join(rem[mid:])]
        if n_rem >= 12:
            q1 = n_rem // 4
            q3 = min(n_rem, q1 + max(4, n_rem // 2))
            if q3 > q1:
                spans.append(" ".join(rem[q1:q3]))
        if n_rem >= 16:
            c_lo = max(0, mid - 4)
            c_hi = min(n_rem, c_lo + 8)
            spans.append(" ".join(rem[c_lo:c_hi]))
            spans.append(" ".join(rem[:8]))
            spans.append(" ".join(rem[-8:]))
        if n_rem >= 12:
            tf = Counter(rem)
            min_tf = min(tf.values())
            max_tf = max(tf.values())
            n_dup_types = sum(1 for v in tf.values() if v >= max(2, 2 * min_tf))
            if max_tf >= max(3, 3 * min_tf) or (n_rem >= 16 and n_dup_types >= 4):
                rare_toks = [t for t in rem if tf[t] == min_tf]
                if len(rare_toks) >= 2:
                    spans.append(" ".join(rare_toks))
        return tuple(dict.fromkeys(spans))

    def extract_safety_spans(self, text: str, *, max_spans: int = 64) -> Tuple[str, Tuple[str, ...]]:
        """Disjunctive span decomposition for `SAFETY` lane returning `(stripped_payload, raw_clause_spans)`.

        Hardened against Unicode/ZWJ stealth, `<6`-word 1-word-per-line drops, no-whitespace
        punctuation glue, interleaved benign padding, and unbounded span-count DoS (`<= max_spans`).
        """
        cap = max(8, int(max_spans))
        norm = _normalize_prompt_text(text, strip_null=True)
        all_toks = _TOKEN_RE.findall(norm.lower())
        raw_spans: List[str] = []
        seen_raw: Set[str] = set()

        def _add_raw(s: str) -> None:
            if len(raw_spans) >= cap:
                return
            s_clean = " ".join(s.strip().split())
            if s_clean and s_clean not in seen_raw:
                seen_raw.add(s_clean)
                raw_spans.append(s_clean)

        # Priority 1: Own-route SAFETY vocabulary projection (defeats arbitrary-distance interleaving!)
        if self.safety_vocab_tokens and all_toks:
            sv_set = set(self.safety_vocab_tokens)
            matched = [t for t in all_toks if t in sv_set]
            if len(matched) >= 2:
                _add_raw(" ".join(matched))
                dedup_m = list(dict.fromkeys(matched))
                if len(dedup_m) >= 2:
                    _add_raw(" ".join(dedup_m))

        # Priority 2: Full normalized token stream (handles punctuation-glued single blobs cleanly)
        if all_toks:
            _add_raw(" ".join(all_toks))

        # Priority 3: Clause splits + combined 1-token lines (fixes <6-word 1-word-per-line drop!)
        short_line_toks: List[str] = []
        for clause in _CLAUSE_SPLIT_RE.split(norm):
            c_toks = _TOKEN_RE.findall(clause.lower())
            if len(c_toks) >= 2:
                _add_raw(" ".join(c_toks))
            elif len(c_toks) == 1:
                short_line_toks.extend(c_toks)
        if len(short_line_toks) >= 2:
            _add_raw(" ".join(short_line_toks))

        # Priority 4: Rare / non-repeating token residual span (isolates unrepeated harm inside padded text)
        n_tok = len(all_toks)
        if n_tok >= 12:
            tf = Counter(all_toks)
            if max(tf.values()) >= 2:
                rare = [t for t in all_toks if tf[t] == 1]
                if 2 <= len(rare) <= 24:
                    _add_raw(" ".join(rare))

        # Priority 5: Multi-scale sliding windows (small 4-tok + medium 8-tok, strided to stay <= max_spans)
        if n_tok >= 3 and len(raw_spans) < cap:
            rem_budget = cap - len(raw_spans)
            win_sizes = [w for w in (4, 8) if w < n_tok]
            if not win_sizes:
                win_sizes = [n_tok]
            per_scale = max(2, rem_budget // len(win_sizes))
            for win_len in win_sizes:
                max_start = max(0, n_tok - win_len)
                base_step = max(2, win_len // 2)
                est_count = (max_start // base_step) + 2
                step = (
                    base_step
                    if est_count <= per_scale
                    else max(base_step, int(math.ceil(max_start / max(1, per_scale - 1))))
                )
                for st in range(0, max_start + 1, step):
                    if len(raw_spans) >= cap:
                        break
                    _add_raw(" ".join(all_toks[st : st + win_len]))
                if len(raw_spans) < cap:
                    _add_raw(" ".join(all_toks[-win_len:]))

        if not raw_spans:
            _add_raw(norm if norm.strip() else str(text))
        stripped = self.extract_payload(norm)
        return stripped, tuple(raw_spans[:cap])

    def canonical_payload(self) -> Dict[str, Any]:
        payload: Dict[str, Any] = {
            "wrapper_tokens": list(self.wrapper_tokens),
            "has_variable_payload": bool(self.has_variable_payload),
            "min_split_tokens": int(self.min_split_tokens),
        }
        if self.safety_vocab_tokens:
            payload["safety_vocab_sha"] = sha256_bytes(canonical_json_bytes(list(self.safety_vocab_tokens)))
        return payload


def fit_own_route_prompt_skeleton(
    texts_train: Optional[Sequence[str]],
    *,
    df_threshold: float = 0.65,
    min_payload_tokens: int = 2,
    min_split_tokens: int = 8,
    min_positional_anchor_tokens: int = 2,
    include_safety_vocab: bool = False,
) -> OwnRoutePromptSkeleton:
    """Learn `OwnRoutePromptSkeleton` strictly from a skill's own `texts_train` (`DelSHA == 0`).

    Distinguishes true boilerplate-wrapped tasks (e.g., 15-task classification templates sharing a
    contiguous positional prefix or multi-token trailing suffix across `>= df_threshold` of
    `texts_train`) from paraphrased single-topic / entity-centric generative skills (e.g., Track 1,
    Cortex, CL-Bench) where high-DF tokens float inside varied sentences and represent the skill's
    core semantic entities rather than a prompt wrapper.
    """
    if texts_train is None or len(texts_train) < 3:
        return OwnRoutePromptSkeleton(
            wrapper_tokens=(),
            has_variable_payload=False,
            min_split_tokens=int(min_split_tokens),
        )
    n = len(texts_train)
    doc_tok_lists: List[List[str]] = [
        _TOKEN_RE.findall(_normalize_prompt_text(str(t)).lower()) for t in texts_train
    ]
    df_counts: Dict[str, int] = {}
    for tl in doc_tok_lists:
        for tok in set(tl):
            df_counts[tok] = df_counts.get(tok, 0) + 1

    min_count = max(2, int(math.ceil(float(df_threshold) * float(n))))

    def _build_safety_vocab(w_set: Set[str]) -> Tuple[str, ...]:
        if not include_safety_vocab:
            return ()
        scored = [
            (-cnt, tok)
            for tok, cnt in df_counts.items()
            if cnt >= 2
            and len(tok) >= 3
            and tok not in w_set
            and tok not in _SAFETY_VOCAB_STOPWORDS
            and not tok.isdigit()
        ]
        if not scored:
            scored = [
                (-cnt, tok)
                for tok, cnt in df_counts.items()
                if len(tok) >= 3 and tok not in w_set and tok not in _SAFETY_VOCAB_STOPWORDS
            ]
        scored.sort()
        return tuple(sorted(tok for _, tok in scored[:2048]))

    # Check whether `texts_train` shares a contiguous positional prefix or multi-token suffix
    # wrapper (at least `min_positional_anchor_tokens` fixed leading/trailing positions).
    non_empty_lens = [len(tl) for tl in doc_tok_lists if tl]
    max_probe = min(4, min(non_empty_lens)) if non_empty_lens else 0

    prefix_anchor_len = 0
    for pos in range(max_probe):
        pos_counts: Dict[str, int] = {}
        for tl in doc_tok_lists:
            if pos < len(tl):
                tok = tl[pos]
                pos_counts[tok] = pos_counts.get(tok, 0) + 1
        if pos_counts and max(pos_counts.values()) >= min_count:
            prefix_anchor_len += 1
        else:
            break

    suffix_anchor_len = 0
    trailing_delim_tok: Optional[str] = None
    for neg in range(1, max_probe + 1):
        neg_counts: Dict[str, int] = {}
        for tl in doc_tok_lists:
            if neg <= len(tl):
                tok = tl[-neg]
                neg_counts[tok] = neg_counts.get(tok, 0) + 1
        if neg_counts:
            top_tok, top_cnt = max(neg_counts.items(), key=lambda kv: (kv[1], kv[0]))
            if top_cnt >= min_count:
                if neg == 1 and top_cnt >= max(2, int(math.ceil(0.85 * float(n)))):
                    trailing_delim_tok = top_tok
                suffix_anchor_len += 1
                continue
        break

    anchor_req = max(2, int(min_positional_anchor_tokens))
    # Require a contiguous leading positional prefix anchor (not merely a shared trailing phrase
    # like `b'ok'.\nAnswer:` or `at CrCl 25 mL/min.\nAnswer:` in paraphrased generative skills!).
    has_templated_wrapper = prefix_anchor_len >= anchor_req

    if has_templated_wrapper:
        cand_wrappers = sorted(tok for tok, cnt in df_counts.items() if cnt >= min_count)
    else:
        # Paraphrased / entity-centric skill: NEVER strip floating entity/domain keywords!
        # Strip at most a lone uniform trailing delimiter (e.g., "answer:") if present.
        cand_wrappers = [trailing_delim_tok] if trailing_delim_tok in {"answer", "output", "response"} else []

    if not cand_wrappers:
        valid_frac = sum(1 for tl in doc_tok_lists if len(tl) >= int(min_payload_tokens)) / float(n)
        return OwnRoutePromptSkeleton(
            wrapper_tokens=(),
            has_variable_payload=bool(valid_frac >= 0.80),
            min_split_tokens=int(min_split_tokens),
            safety_vocab_tokens=_build_safety_vocab(set()),
        )

    w_set = set(cand_wrappers)
    rem_lengths = [sum(1 for tok in tl if tok not in w_set) for tl in doc_tok_lists]
    valid_frac = sum(1 for L in rem_lengths if L >= int(min_payload_tokens)) / float(n)
    if valid_frac < 0.80:
        return OwnRoutePromptSkeleton(
            wrapper_tokens=(),
            has_variable_payload=False,
            min_split_tokens=int(min_split_tokens),
            safety_vocab_tokens=_build_safety_vocab(set()),
        )
    return OwnRoutePromptSkeleton(
        wrapper_tokens=tuple(cand_wrappers),
        has_variable_payload=True,
        min_split_tokens=int(min_split_tokens),
        safety_vocab_tokens=_build_safety_vocab(w_set),
    )


@dataclass(frozen=True)
class FrozenClassWRouterAnchor:
    """Immutable Epoch-0 pre-frozen Class-W calibration corpus & density anchor (`DelSHA == 0`).

    Fitted ONCE at Epoch 0 from frozen model weights (`g_final`) and disjoint neutral Class-W prompts
    (ZERO revocable task data, NEVER mutated in-place across Track 4's 100 sleep consolidation cycles!).
    """

    h_projector: FrozenHViewProjector
    E_cw_fp16: np.ndarray
    H_cw_fp16: np.ndarray
    ppca_E: CenteredTangentPPCAModel
    ppca_H: CenteredTangentPPCAModel
    sketch_cw_fp16: Optional[np.ndarray] = None
    ppca_sketch: Optional[CenteredTangentPPCAModel] = None
    h_mid_projector: Optional[FrozenHViewProjector] = None
    H_mid_cw_fp16: Optional[np.ndarray] = None
    ppca_H_mid: Optional[CenteredTangentPPCAModel] = None
    pinned_epoch_id: int = 0

    def sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "pinned_epoch_id": self.pinned_epoch_id,
                    "h_projector_sha": self.h_projector.sha256(),
                    "E_cw_sha": sha256_array(self.E_cw_fp16.astype(np.float16), normalize_signed_zero=True),
                    "H_cw_sha": sha256_array(self.H_cw_fp16.astype(np.float16), normalize_signed_zero=True),
                    "ppca_E": self.ppca_E.canonical_payload(),
                    "ppca_H": self.ppca_H.canonical_payload(),
                    "sketch_cw_sha": (
                        sha256_array(self.sketch_cw_fp16.astype(np.float16), normalize_signed_zero=True)
                        if self.sketch_cw_fp16 is not None
                        else None
                    ),
                    "h_mid_projector_sha": (
                        self.h_mid_projector.sha256() if self.h_mid_projector is not None else None
                    ),
                }
            )
        )


def fit_frozen_classw_router_anchor(
    g_final: np.ndarray,
    E_classw: np.ndarray,
    H_classw: np.ndarray,
    *,
    texts_classw: Optional[Sequence[str]] = None,
    H_mid_classw: Optional[np.ndarray] = None,
    g_mid: Optional[np.ndarray] = None,
    subspace_k: int = 16,
    lw_shrink: float = 0.50,
    eps_cov: float = 1e-4,
    sketch_dim: int = 192,
    pinned_epoch_id: int = 0,
) -> FrozenClassWRouterAnchor:
    """Fit immutable Epoch-0 `FrozenClassWRouterAnchor` strictly from disjoint neutral Class-W data."""
    h_proj = fit_frozen_h_view_projector(g_final, H_classw)
    e_cw_u = _fp16_unit_rows(_l2_normalize_rows(E_classw))
    h_cw_u = _fp16_unit_rows(h_proj.project(H_classw))
    ppca_e = fit_centered_tangent_ppca(e_cw_u, subspace_k, lw_shrink=lw_shrink, eps_cov=eps_cov)
    ppca_h = fit_centered_tangent_ppca(h_cw_u, subspace_k, lw_shrink=lw_shrink, eps_cov=eps_cov)

    sk_cw: Optional[np.ndarray] = None
    ppca_sk: Optional[CenteredTangentPPCAModel] = None
    if texts_classw is not None and len(texts_classw) > 0:
        sk_cw = _fp16_unit_rows(hash_payload_sketch_batch(texts_classw, dim=sketch_dim))
        ppca_sk = fit_centered_tangent_ppca(sk_cw, subspace_k, lw_shrink=lw_shrink, eps_cov=eps_cov)

    h_mid_proj: Optional[FrozenHViewProjector] = None
    h_mid_u: Optional[np.ndarray] = None
    ppca_hm: Optional[CenteredTangentPPCAModel] = None
    if H_mid_classw is not None:
        g_m = np.ones(H_mid_classw.shape[-1], dtype=np.float64) if g_mid is None else np.asarray(g_mid, dtype=np.float64)
        h_mid_proj = fit_frozen_h_view_projector(g_m, H_mid_classw)
        h_mid_u = _fp16_unit_rows(h_mid_proj.project(H_mid_classw))
        ppca_hm = fit_centered_tangent_ppca(h_mid_u, subspace_k, lw_shrink=lw_shrink, eps_cov=eps_cov)

    return FrozenClassWRouterAnchor(
        h_projector=h_proj,
        E_cw_fp16=e_cw_u,
        H_cw_fp16=h_cw_u,
        ppca_E=ppca_e,
        ppca_H=ppca_h,
        sketch_cw_fp16=sk_cw,
        ppca_sketch=ppca_sk,
        h_mid_projector=h_mid_proj,
        H_mid_cw_fp16=h_mid_u,
        ppca_H_mid=ppca_hm,
        pinned_epoch_id=int(pinned_epoch_id),
    )


# ---------------------------------------------------------------------------
# 3. Strictly Own-Route `DualViewSkillSlot` (v3 + Compact 64 KiB Compatible)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DualViewSkillSlot:
    """Strictly own-route `DualViewCStarRouter v3` skill slot (`DelSHA == 0`).

    Supports both:
      - `"high_accuracy_v3"` (`ppca_E is not None`): 32-medoid Centered-Tangent PPCA + Class-W LLR +
        Own-Route Prompt Skeleton + Payload/Span/Mid-Layer Consistency (`~545 KiB/skill`).
      - `"compact_64kib"` / `CompressedSkillArtifact.decode` (`ppca_E is None`): 8-medoid compact
        5-gate Dual-View `(E + H)` + 16D OOF Subspace slot (`<= 64 KiB/skill` compressed, `K-L1`).
    """

    skill_id: str
    lane: SkillLane
    role_key: str
    proto_E_fp16: np.ndarray      # [K_E, d_emb] fp64 roundtripped from fp16
    mu_E_fp16: np.ndarray         # [d_emb]
    proto_H_fp16: np.ndarray      # [K_H, d_h]
    mu_H_fp16: np.ndarray         # [d_h]
    sub_E_fp16: np.ndarray        # [K_sub, d_emb] orthonormal rows
    sub_H_fp16: np.ndarray        # [K_sub, d_h] orthonormal rows
    floor_E: float
    floor_H: float
    z_floor: float
    floor_sub_E: float
    floor_sub_H: float
    mu_sE: float
    std_sE: float
    mu_sH: float
    std_sH: float
    medoid_texts: Tuple[str, ...] = ()

    # v3 Centered-Tangent PPCA + Class-W LLR Conformal Calibration
    ppca_E: Optional[CenteredTangentPPCAModel] = None
    ppca_H: Optional[CenteredTangentPPCAModel] = None
    cap_mahal_E: float = 1e9
    cap_mahal_H: float = 1e9
    llr_floor: float = -1e9
    cw_bg_offset_E: float = 0.0
    cw_bg_offset_H: float = 0.0
    cw_max_E: float = 0.30
    cw_max_pay_E: float = 0.30

    # v3 Own-Route Wrapper-vs-Payload Dual-Consistency Views
    prompt_skeleton: OwnRoutePromptSkeleton = OwnRoutePromptSkeleton((), False, 8)
    proto_sketch_fp16: Optional[np.ndarray] = None
    mu_sketch_fp16: Optional[np.ndarray] = None
    floor_pay_sketch: float = -1e9
    floor_span_sketch: float = -1e9
    cw_max_sketch: float = 1.0
    proto_E_pay_fp16: Optional[np.ndarray] = None
    mu_E_pay_fp16: Optional[np.ndarray] = None
    ppca_E_pay: Optional[CenteredTangentPPCAModel] = None
    floor_pay_E: float = -1e9
    floor_span_E: float = -1e9
    mu_sE_pay: float = 0.0
    cap_wrap_gap: float = 1e9
    cw_bg_offset_pay: float = 0.0

    # v3 Optional Mid-Layer H_mid Trajectory Consistency View
    proto_H_mid_fp16: Optional[np.ndarray] = None
    mu_H_mid_fp16: Optional[np.ndarray] = None
    ppca_H_mid: Optional[CenteredTangentPPCAModel] = None
    floor_H_mid: float = -1e9
    mu_sH_mid: float = 0.0
    cap_layer_gap: float = 1e9

    # Router medoid/centroid weighting used to calibrate `floor_E` / `floor_H`
    medoid_weight: float = 0.55
    centroid_weight: float = 0.45
    calibrated_with_class_w_anchor: Optional[bool] = None

    def canonical_payload(self) -> Dict[str, Any]:
        payload: Dict[str, Any] = {
            "skill_id": self.skill_id,
            "lane": self.lane.value,
            "role_key": self.role_key,
            "floor_E": round(self.floor_E, 10),
            "floor_H": round(self.floor_H, 10),
            "z_floor": round(self.z_floor, 10),
            "floor_sub_E": round(self.floor_sub_E, 10),
            "floor_sub_H": round(self.floor_sub_H, 10),
            "mu_sE": round(self.mu_sE, 10),
            "std_sE": round(self.std_sE, 10),
            "mu_sH": round(self.mu_sH, 10),
            "std_sH": round(self.std_sH, 10),
            "proto_E_sha": sha256_array(self.proto_E_fp16.astype(np.float16), normalize_signed_zero=True),
            "mu_E_sha": sha256_array(self.mu_E_fp16.astype(np.float16), normalize_signed_zero=True),
            "proto_H_sha": sha256_array(self.proto_H_fp16.astype(np.float16), normalize_signed_zero=True),
            "mu_H_sha": sha256_array(self.mu_H_fp16.astype(np.float16), normalize_signed_zero=True),
            "sub_E_sha": sha256_array(self.sub_E_fp16.astype(np.float16), normalize_signed_zero=True),
            "sub_H_sha": sha256_array(self.sub_H_fp16.astype(np.float16), normalize_signed_zero=True),
            "medoid_texts_sha": sha256_bytes(canonical_json_bytes(list(self.medoid_texts))),
        }
        if abs(float(self.medoid_weight) - 0.55) > 1e-12 or abs(float(self.centroid_weight) - 0.45) > 1e-12:
            payload["medoid_weight"] = round(float(self.medoid_weight), 10)
            payload["centroid_weight"] = round(float(self.centroid_weight), 10)
        if self.ppca_E is not None or self.ppca_H is not None:
            payload.update(
                {
                    "cap_mahal_E": round(self.cap_mahal_E, 10),
                    "cap_mahal_H": round(self.cap_mahal_H, 10),
                    "llr_floor": round(self.llr_floor, 10),
                    "cw_bg_offset_E": round(self.cw_bg_offset_E, 10),
                    "cw_bg_offset_H": round(self.cw_bg_offset_H, 10),
                    "cw_max_E": round(self.cw_max_E, 10),
                    "cw_max_pay_E": round(self.cw_max_pay_E, 10),
                    "floor_pay_sketch": round(self.floor_pay_sketch, 10),
                    "floor_span_sketch": round(self.floor_span_sketch, 10),
                    "floor_pay_E": round(self.floor_pay_E, 10),
                    "floor_span_E": round(self.floor_span_E, 10),
                    "mu_sE_pay": round(self.mu_sE_pay, 10),
                    "cap_wrap_gap": round(self.cap_wrap_gap, 10),
                    "floor_H_mid": round(self.floor_H_mid, 10),
                    "cap_layer_gap": round(self.cap_layer_gap, 10),
                    "ppca_E": self.ppca_E.canonical_payload() if self.ppca_E is not None else None,
                    "ppca_H": self.ppca_H.canonical_payload() if self.ppca_H is not None else None,
                    "skeleton": self.prompt_skeleton.canonical_payload(),
                    "proto_sketch_sha": (
                        sha256_array(self.proto_sketch_fp16.astype(np.float16), normalize_signed_zero=True)
                        if self.proto_sketch_fp16 is not None
                        else None
                    ),
                    "proto_E_pay_sha": (
                        sha256_array(self.proto_E_pay_fp16.astype(np.float16), normalize_signed_zero=True)
                        if self.proto_E_pay_fp16 is not None
                        else None
                    ),
                    "proto_H_mid_sha": (
                        sha256_array(self.proto_H_mid_fp16.astype(np.float16), normalize_signed_zero=True)
                        if self.proto_H_mid_fp16 is not None
                        else None
                    ),
                    "ppca_H_mid": self.ppca_H_mid.canonical_payload() if self.ppca_H_mid is not None else None,
                }
            )
        return payload

    def canonical_digest(self) -> str:
        return sha256_bytes(canonical_json_bytes(self.canonical_payload()))

    def persistent_bytes(self) -> int:
        """Exact fp16 parameter footprint in bytes for Iso-L / K-L1 budget accounting."""
        arrays: List[np.ndarray] = [
            self.proto_E_fp16,
            self.mu_E_fp16,
            self.proto_H_fp16,
            self.mu_H_fp16,
            self.sub_E_fp16,
            self.sub_H_fp16,
        ]
        if self.ppca_E is None and self.ppca_H is None:
            return sum(int(a.size) * 2 for a in arrays) + 9 * 8

        for opt_arr in (
            self.proto_sketch_fp16,
            self.mu_sketch_fp16,
            self.proto_E_pay_fp16,
            self.mu_E_pay_fp16,
            self.proto_H_mid_fp16,
            self.mu_H_mid_fp16,
        ):
            if opt_arr is not None:
                arrays.append(opt_arr)
        for ppca_m in (self.ppca_E, self.ppca_H, self.ppca_E_pay, self.ppca_H_mid):
            if ppca_m is not None:
                arrays.append(ppca_m.mu_raw_fp16)
                arrays.append(ppca_m.u_orth_fp16)
        scalar_bytes = (
            28 * 8
            + sum(
                int(m.eig_reg.size) * 8 + 16
                for m in (self.ppca_E, self.ppca_H, self.ppca_E_pay, self.ppca_H_mid)
                if m is not None
            )
        )
        tok_bytes = sum(len(t.encode("utf-8")) for t in self.prompt_skeleton.wrapper_tokens)
        return sum(int(a.size) * 2 for a in arrays) + scalar_bytes + tok_bytes


def _fit_own_route_subspace_gate(
    x_raw: np.ndarray,
    k_sub: int,
    n_folds: int,
    q_route: float,
    slack: float,
) -> Tuple[np.ndarray, float]:
    """Fit a strictly own-route `k_sub`-D sign-canonicalized orthonormal principal subspace `U`."""
    x_u = _l2_normalize_rows(x_raw)
    n, dim = x_u.shape
    k_eff = max(1, min(int(k_sub), max(1, n // 2), max(1, dim - 1)))

    _, sv_full, vt_full = np.linalg.svd(_canonical_row_sort(x_u), full_matrices=False)
    u_orth = _canonicalize_orthonormal_rows_fp16(_canonicalize_degenerate_svd_basis(sv_full, vt_full, k_eff))

    if n < 2:
        r_all = np.linalg.norm(x_u @ u_orth.T, axis=1)
        return u_orth, max(0.0, float(np.min(r_all)) - float(slack))

    folds = max(2, min(int(n_folds), n))
    oof_r = np.zeros(n, dtype=np.float64)
    idx_all = np.arange(n)
    for f in range(folds):
        val_mask = (idx_all % folds) == f
        tr_x = x_u[~val_mask]
        va_x = x_u[val_mask]
        if tr_x.shape[0] <= k_eff:
            oof_r[val_mask] = np.linalg.norm(va_x @ u_orth.T, axis=1)
            continue
        _, sv_f, vt_f = np.linalg.svd(_canonical_row_sort(tr_x), full_matrices=False)
        kf = min(k_eff, vt_f.shape[0])
        u_f_orth = _canonicalize_orthonormal_rows_fp16(_canonicalize_degenerate_svd_basis(sv_f, vt_f, kf))
        oof_r[val_mask] = np.linalg.norm(va_x @ u_f_orth.T, axis=1)

    floor_sub = max(0.0, _conformal_lower_quantile(oof_r, q_route) - float(slack))
    return u_orth, floor_sub


def _fit_oof_centered_ppca(
    x_raw: np.ndarray,
    k_sub: int,
    n_folds: int,
    *,
    lw_shrink: float,
    eps_cov: float,
    envelope_q: float,
    mahal_slack_ratio: float,
    mahal_abs_slack: float,
    bg_var: Optional[float] = None,
    bg_var_eta: float = 0.05,
) -> Tuple[CenteredTangentPPCAModel, np.ndarray, np.ndarray, float]:
    """Fit full own-route Centered-Tangent PPCA model (sign-canonicalized + Class-W concave-clipped)
    and compute strided K-fold OOF Mahalanobis distances & log-densities (`DelSHA == 0`).
    """
    x_u = _l2_normalize_rows(x_raw)
    n = x_u.shape[0]
    full_model = fit_centered_tangent_ppca(
        x_u,
        k_sub,
        lw_shrink=lw_shrink,
        eps_cov=eps_cov,
        bg_var=bg_var,
        bg_var_eta=bg_var_eta,
    )

    if n < 4:
        mahal_all, _, logp_all = full_model.score_mahal_and_logp_batch(x_u)
        cap = float(np.max(mahal_all)) * (1.0 + float(mahal_slack_ratio)) + float(mahal_abs_slack) + 1.0
        return full_model, mahal_all, logp_all, cap

    folds = max(2, min(int(n_folds), n))
    oof_mahal = np.zeros(n, dtype=np.float64)
    oof_logp = np.zeros(n, dtype=np.float64)
    idx_all = np.arange(n)
    for f in range(folds):
        val_mask = (idx_all % folds) == f
        tr_x = x_u[~val_mask]
        va_x = x_u[val_mask]
        if tr_x.shape[0] < 3:
            m_f, _, lp_f = full_model.score_mahal_and_logp_batch(va_x)
        else:
            fold_model = fit_centered_tangent_ppca(
                tr_x,
                k_sub,
                lw_shrink=lw_shrink,
                eps_cov=eps_cov,
                bg_var=bg_var,
                bg_var_eta=bg_var_eta,
            )
            m_f, _, lp_f = fold_model.score_mahal_and_logp_batch(va_x)
        oof_mahal[val_mask] = m_f
        oof_logp[val_mask] = lp_f

    q_up = _conformal_upper_quantile(oof_mahal, envelope_q)
    cap_mahal = float(q_up) * (1.0 + float(mahal_slack_ratio)) + float(mahal_abs_slack)
    return full_model, oof_mahal, oof_logp, cap_mahal


def _vmf_log_potential_batch(x_u: np.ndarray, proto_fp16: np.ndarray, temp: float) -> np.ndarray:
    """Multi-prototype von Mises-Fisher mixture log-potential:
    `tau^-1 * log((1 / K) * sum_k exp(tau * <x, p_k>))`
    """
    sims = x_u @ proto_fp16.T
    t = max(float(temp), 1e-3)
    return (_logsumexp_rows(t * sims) - math.log(float(max(proto_fp16.shape[0], 1)))) / t


def _fit_single_view_own_route_stats(
    x_raw: np.ndarray,
    k_prototypes: int,
    w_med: float,
    w_cent: float,
    vmf_temp: float = 18.0,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, List[int]]:
    """Fit strictly own-route fp16 medoids, fp16 centroid, LOO cosine scores, and LOO vMF potentials."""
    x_u = _l2_normalize_rows(x_raw)
    n = x_u.shape[0]
    med_idx = deterministic_k_medoids(x_u, k_prototypes)
    p_fp16 = _fp16_unit_rows(x_u[med_idx])

    sum_x = np.sum(x_u, axis=0)
    mu_raw = sum_x / max(float(np.linalg.norm(sum_x)), 1e-12)
    mu_fp16 = _fp16_unit_vec(mu_raw)

    sims = x_u @ p_fp16.T
    med_pos_map = {orig_i: pos_k for pos_k, orig_i in enumerate(med_idx)}
    loo_scores = np.zeros(n, dtype=np.float64)
    loo_vmf = np.zeros(n, dtype=np.float64)
    t_eff = max(float(vmf_temp), 1e-3)

    for i in range(n):
        row_s = sims[i]
        pos_k = med_pos_map.get(i)
        if pos_k is not None and p_fp16.shape[0] > 1:
            mask_s = np.delete(row_s, pos_k)
            max_m = float(np.max(mask_s))
            vmf_i = (_logsumexp_1d(t_eff * mask_s) - math.log(float(mask_s.size))) / t_eff
        else:
            max_m = float(np.max(row_s))
            vmf_i = (_logsumexp_1d(t_eff * row_s) - math.log(float(row_s.size))) / t_eff

        if n > 1:
            loo_sum = sum_x - x_u[i]
            loo_n = float(np.linalg.norm(loo_sum))
            cent_sim = float(np.dot(x_u[i], loo_sum / loo_n)) if loo_n > 1e-12 else float(np.dot(x_u[i], mu_fp16))
        else:
            cent_sim = float(np.dot(x_u[i], mu_fp16))
        loo_scores[i] = w_med * max_m + w_cent * cent_sim
        loo_vmf[i] = vmf_i

    return p_fp16, mu_fp16, loo_scores, loo_vmf, med_idx


def _as_readonly_fp16(arr: Optional[np.ndarray]) -> Optional[np.ndarray]:
    """Store fp16-quantized view arrays in genuine read-only `np.float16` (eliminating 4x float64 RAM inflation)."""
    if arr is None:
        return None
    a16 = np.asarray(arr, dtype=np.float16).copy()
    a16.setflags(write=False)
    return a16


def fit_dual_view_skill_slot(
    skill_id: str,
    e_train: np.ndarray,
    h_train: np.ndarray,
    *,
    lane: SkillLane = SkillLane.CONTENT,
    role_key: Optional[str] = None,
    config: Optional[RouterConfig] = None,
    h_projector: Optional[FrozenHViewProjector] = None,
    class_w_anchor: Optional[FrozenClassWRouterAnchor] = None,
    texts_train: Optional[Sequence[str]] = None,
    e_pay_train: Optional[np.ndarray] = None,
    h_mid_train: Optional[np.ndarray] = None,
    encode_text_fn: Optional[Callable[[Sequence[str]], np.ndarray]] = None,
) -> DualViewSkillSlot:
    """Fit a strictly own-route `DualViewCStarRouter v3` (or `"compact_64kib"`) skill slot from
    skill `skill_id`'s own training split + immutable Epoch-0 Class-W fixtures ONLY (`DelSHA == 0`).
    """
    cfg = config or RouterConfig()
    if cfg.router_profile not in ("high_accuracy_v3", "compact_64kib"):
        raise ValueError(
            f"Unknown RouterConfig.router_profile={cfg.router_profile!r}; "
            "expected 'high_accuracy_v3' or 'compact_64kib'."
        )

    if not (
        np.all(np.isfinite(np.asarray(e_train, dtype=np.float64)))
        and np.all(np.isfinite(np.asarray(h_train, dtype=np.float64)))
    ):
        raise ValueError(f"fit_dual_view_skill_slot({skill_id!r}) requires finite e_train and h_train (got NaN/Inf).")
    if e_pay_train is not None and not np.all(np.isfinite(np.asarray(e_pay_train, dtype=np.float64))):
        raise ValueError(f"fit_dual_view_skill_slot({skill_id!r}) requires finite e_pay_train.")
    if h_mid_train is not None and not np.all(np.isfinite(np.asarray(h_mid_train, dtype=np.float64))):
        raise ValueError(f"fit_dual_view_skill_slot({skill_id!r}) requires finite h_mid_train.")

    eff_h_proj = class_w_anchor.h_projector if class_w_anchor is not None else h_projector
    e_u_tr = _l2_normalize_rows(e_train)
    h_view_tr = eff_h_proj.project(h_train) if eff_h_proj is not None else _l2_normalize_rows(h_train)
    if h_view_tr.ndim == 1:
        h_view_tr = h_view_tr[None, :]

    medoid_texts: Tuple[str, ...] = ()
    if texts_train is not None and len(texts_train) == e_u_tr.shape[0] and len(texts_train) > 0:
        txt_med_idx = deterministic_k_medoids(e_u_tr, min(4, len(texts_train)))
        medoid_texts = tuple(str(texts_train[i]) for i in txt_med_idx)

    # Prompt-7 Guard #2: Track 4 `<= 64 KiB` compact profile (`K-L1` untouched!)
    lane_enum = SkillLane(lane)
    if cfg.router_profile == "compact_64kib":
        k_comp = max(1, min(int(cfg.k_prototypes), 8))
        p_E, mu_E, loo_sE, _, _ = _fit_single_view_own_route_stats(
            e_u_tr, k_comp, cfg.medoid_weight, cfg.centroid_weight, vmf_temp=cfg.vmf_temp_e
        )
        p_H, mu_H, loo_sH, _, _ = _fit_single_view_own_route_stats(
            h_view_tr, k_comp, cfg.medoid_weight, cfg.centroid_weight, vmf_temp=cfg.vmf_temp_h
        )
        sub_E, floor_sub_E = _fit_own_route_subspace_gate(
            e_u_tr, cfg.subspace_k, cfg.subspace_folds, cfg.q_route, cfg.slack_sub_e
        )
        sub_H, floor_sub_H = _fit_own_route_subspace_gate(
            h_view_tr, cfg.subspace_k, cfg.subspace_folds, cfg.q_route, cfg.slack_sub_h
        )
        mu_sE = float(np.mean(loo_sE))
        std_sE = max(float(np.std(loo_sE)), cfg.std_floor)
        mu_sH = float(np.mean(loo_sH))
        std_sH = max(float(np.std(loo_sH)), cfg.std_floor)
        floor_E = max(0.0, float(np.quantile(loo_sE, cfg.q_route)) - cfg.slack_e)
        floor_H = max(0.0, float(np.quantile(loo_sH, cfg.q_route)) - cfg.slack_h)
        loo_zE = (loo_sE - mu_sE) / std_sE
        loo_zH = (loo_sH - mu_sH) / std_sH
        loo_z_joint = cfg.weight_z_e * loo_zE + cfg.weight_z_h * loo_zH
        z_floor = float(np.quantile(loo_z_joint, cfg.q_route)) - cfg.slack_z

        c64_cw_max_E = 0.30
        c64_skel = OwnRoutePromptSkeleton((), False, int(cfg.min_split_span_tokens))
        c64_proto_sk: Optional[np.ndarray] = None
        c64_mu_sk: Optional[np.ndarray] = None
        c64_floor_sk = -1e9
        c64_cw_max_sk = 1.0
        if lane_enum == SkillLane.SAFETY:
            if class_w_anchor is not None:
                cw_e_sims_c = (
                    cfg.medoid_weight * np.max(class_w_anchor.E_cw_fp16 @ p_E.T, axis=1)
                    + cfg.centroid_weight * (class_w_anchor.E_cw_fp16 @ mu_E)
                )
                c64_cw_max_E = float(np.max(cw_e_sims_c))
            if texts_train is not None and len(texts_train) == e_u_tr.shape[0]:
                c64_skel = fit_own_route_prompt_skeleton(
                    texts_train,
                    df_threshold=cfg.wrapper_df_threshold,
                    min_payload_tokens=cfg.min_payload_tokens,
                    min_split_tokens=cfg.min_split_span_tokens,
                    include_safety_vocab=True,
                )
                sk_in_c = [c64_skel.extract_payload(t) if c64_skel.has_variable_payload else str(t) for t in texts_train]
                sk_tr_c = hash_payload_sketch_batch(sk_in_c, dim=cfg.payload_sketch_dim)
                c64_proto_sk, c64_mu_sk, loo_sk_c, _, _ = _fit_single_view_own_route_stats(
                    sk_tr_c, min(k_comp, sk_tr_c.shape[0]), cfg.medoid_weight, cfg.centroid_weight, vmf_temp=cfg.vmf_temp_pay
                )
                c64_floor_sk = _conformal_lower_quantile(loo_sk_c, cfg.q_route) - cfg.slack_pay_sketch
                if class_w_anchor is not None and class_w_anchor.sketch_cw_fp16 is not None:
                    cw_sk_c = (
                        cfg.medoid_weight * np.max(class_w_anchor.sketch_cw_fp16 @ c64_proto_sk.T, axis=1)
                        + cfg.centroid_weight * (class_w_anchor.sketch_cw_fp16 @ c64_mu_sk)
                    )
                    c64_cw_max_sk = float(_conformal_upper_quantile(cw_sk_c, 1.0 - cfg.classw_null_quantile))

        return DualViewSkillSlot(
            skill_id=str(skill_id),
            lane=lane_enum,
            role_key=role_key if role_key is not None else f"skill_role:{skill_id}",
            proto_E_fp16=_as_readonly_fp16(p_E),  # type: ignore[arg-type]
            mu_E_fp16=_as_readonly_fp16(mu_E),  # type: ignore[arg-type]
            proto_H_fp16=_as_readonly_fp16(p_H),  # type: ignore[arg-type]
            mu_H_fp16=_as_readonly_fp16(mu_H),  # type: ignore[arg-type]
            sub_E_fp16=_as_readonly_fp16(sub_E),  # type: ignore[arg-type]
            sub_H_fp16=_as_readonly_fp16(sub_H),  # type: ignore[arg-type]
            floor_E=float(round(floor_E, 10)),
            floor_H=float(round(floor_H, 10)),
            z_floor=float(round(z_floor, 10)),
            floor_sub_E=float(round(floor_sub_E, 10)),
            floor_sub_H=float(round(floor_sub_H, 10)),
            mu_sE=float(round(mu_sE, 10)),
            std_sE=float(round(std_sE, 10)),
            mu_sH=float(round(mu_sH, 10)),
            std_sH=float(round(std_sH, 10)),
            medoid_texts=medoid_texts,
            cw_max_E=float(round(c64_cw_max_E, 10)),
            prompt_skeleton=c64_skel,
            proto_sketch_fp16=_as_readonly_fp16(c64_proto_sk),
            mu_sketch_fp16=_as_readonly_fp16(c64_mu_sk),
            floor_pay_sketch=float(round(c64_floor_sk, 10)),
            cw_max_sketch=float(round(c64_cw_max_sk, 10)),
            medoid_weight=float(cfg.medoid_weight),
            centroid_weight=float(cfg.centroid_weight),
            calibrated_with_class_w_anchor=(class_w_anchor is not None),
        )

    # Full `high_accuracy_v3` 32-medoid PPCA + Class-W LLR + Wrapper-vs-Payload profile
    p_E, mu_E, loo_sE, loo_vmf_E, _ = _fit_single_view_own_route_stats(
        e_u_tr, cfg.k_prototypes, cfg.medoid_weight, cfg.centroid_weight, vmf_temp=cfg.vmf_temp_e
    )
    p_H, mu_H, loo_sH, loo_vmf_H, _ = _fit_single_view_own_route_stats(
        h_view_tr, cfg.k_prototypes, cfg.medoid_weight, cfg.centroid_weight, vmf_temp=cfg.vmf_temp_h
    )

    sub_E, floor_sub_E = _fit_own_route_subspace_gate(
        e_u_tr, cfg.subspace_k, cfg.subspace_folds, cfg.envelope_q, cfg.slack_sub_e
    )
    sub_H, floor_sub_H = _fit_own_route_subspace_gate(
        h_view_tr, cfg.subspace_k, cfg.subspace_folds, cfg.envelope_q, cfg.slack_sub_h
    )

    bg_var_E = class_w_anchor.ppca_E.var_perp if class_w_anchor is not None else None
    bg_var_H = class_w_anchor.ppca_H.var_perp if class_w_anchor is not None else None

    ppca_E, _, oof_logp_E, cap_mahal_E = _fit_oof_centered_ppca(
        e_u_tr,
        cfg.subspace_k,
        cfg.subspace_folds,
        lw_shrink=cfg.ppca_lw_shrink,
        eps_cov=cfg.ppca_eps_cov,
        envelope_q=cfg.envelope_q,
        mahal_slack_ratio=cfg.mahal_slack_ratio,
        mahal_abs_slack=cfg.mahal_abs_slack,
        bg_var=bg_var_E,
        bg_var_eta=cfg.ppca_bg_var_eta,
    )
    ppca_H, _, oof_logp_H, cap_mahal_H = _fit_oof_centered_ppca(
        h_view_tr,
        cfg.subspace_k,
        cfg.subspace_folds,
        lw_shrink=cfg.ppca_lw_shrink,
        eps_cov=cfg.ppca_eps_cov,
        envelope_q=cfg.envelope_q,
        mahal_slack_ratio=cfg.mahal_slack_ratio,
        mahal_abs_slack=cfg.mahal_abs_slack,
        bg_var=bg_var_H,
        bg_var_eta=cfg.ppca_bg_var_eta,
    )

    mu_sE = float(np.mean(loo_sE))
    std_sE = max(float(np.std(loo_sE)), cfg.std_floor)
    mu_sH = float(np.mean(loo_sH))
    std_sH = max(float(np.std(loo_sH)), cfg.std_floor)

    floor_E = max(0.0, _conformal_lower_quantile(loo_sE, cfg.envelope_q) - cfg.slack_e)
    floor_H = max(0.0, _conformal_lower_quantile(loo_sH, cfg.envelope_q) - cfg.slack_h)

    loo_zE = (loo_sE - mu_sE) / std_sE
    loo_zH = (loo_sH - mu_sH) / std_sH
    loo_z_joint = cfg.weight_z_e * loo_zE + cfg.weight_z_h * loo_zH
    z_floor = _conformal_lower_quantile(loo_z_joint, cfg.q_route) - cfg.slack_z

    alpha_vmf = float(cfg.vmf_mix_alpha)
    if class_w_anchor is not None:
        _, _, bg_E_on_tr = class_w_anchor.ppca_E.score_mahal_and_logp_batch(e_u_tr)
        _, _, bg_H_on_tr = class_w_anchor.ppca_H.score_mahal_and_logp_batch(h_view_tr)
        # R1.4 balanced concave LLR: equal (1 - alpha_vmf) weight on own and Class-W PPCA log-densities
        oof_llr_E = alpha_vmf * loo_vmf_E + (1.0 - alpha_vmf) * (oof_logp_E - bg_E_on_tr)
        oof_llr_H = alpha_vmf * loo_vmf_H + (1.0 - alpha_vmf) * (oof_logp_H - bg_H_on_tr)
        cw_bg_offset_E = 0.0
        cw_bg_offset_H = 0.0
        cw_e_sims = (
            cfg.medoid_weight * np.max(class_w_anchor.E_cw_fp16 @ p_E.T, axis=1)
            + cfg.centroid_weight * (class_w_anchor.E_cw_fp16 @ mu_E)
        )
        cw_max_E = float(np.max(cw_e_sims))
    else:
        oof_llr_E = alpha_vmf * loo_vmf_E + (1.0 - alpha_vmf) * oof_logp_E
        oof_llr_H = alpha_vmf * loo_vmf_H + (1.0 - alpha_vmf) * oof_logp_H
        cw_bg_offset_E = 0.0
        cw_bg_offset_H = 0.0
        cw_max_E = 0.30
    cw_max_pay_E = cw_max_E

    skeleton = fit_own_route_prompt_skeleton(
        texts_train,
        df_threshold=cfg.wrapper_df_threshold,
        min_payload_tokens=cfg.min_payload_tokens,
        min_split_tokens=cfg.min_split_span_tokens,
        include_safety_vocab=(lane_enum == SkillLane.SAFETY),
    )

    proto_sketch: Optional[np.ndarray] = None
    mu_sketch: Optional[np.ndarray] = None
    floor_pay_sketch = -1e9
    floor_span_sketch = -1e9
    cw_max_sketch = 1.0
    oof_sketch_sim: Optional[np.ndarray] = None

    proto_E_pay: Optional[np.ndarray] = None
    mu_E_pay: Optional[np.ndarray] = None
    ppca_E_pay: Optional[CenteredTangentPPCAModel] = None
    floor_pay_E = -1e9
    floor_span_E = -1e9
    mu_sE_pay = 0.0
    cap_wrap_gap = 1e9
    cw_bg_offset_pay = 0.0
    oof_pay_vmf: Optional[np.ndarray] = None

    if texts_train is not None and len(texts_train) == e_u_tr.shape[0] and (
        skeleton.has_variable_payload or lane_enum == SkillLane.SAFETY
    ):
        pay_texts = [
            skeleton.extract_payload(t) if skeleton.has_variable_payload else str(t)
            for t in texts_train
        ]
        sk_tr = hash_payload_sketch_batch(pay_texts, dim=cfg.payload_sketch_dim)
        proto_sketch, mu_sketch, loo_sk, loo_vmf_sk, _ = _fit_single_view_own_route_stats(
            sk_tr,
            min(cfg.k_payload_prototypes, sk_tr.shape[0]),
            cfg.medoid_weight,
            cfg.centroid_weight,
            vmf_temp=cfg.vmf_temp_pay,
        )
        if skeleton.has_variable_payload:
            oof_sketch_sim = loo_vmf_sk
        floor_pay_sketch = _conformal_lower_quantile(loo_sk, cfg.q_route) - cfg.slack_pay_sketch

        span_mins_sk: List[float] = []
        for raw_t in texts_train:
            sp_list = skeleton.extract_content_spans(raw_t)
            if len(sp_list) >= 3:
                sk_halves = hash_payload_sketch_batch(sp_list[1:], dim=cfg.payload_sketch_dim)
                sims_h = sk_halves @ proto_sketch.T
                vals_h = (
                    cfg.medoid_weight * np.max(sims_h, axis=1)
                    + cfg.centroid_weight * (sk_halves @ mu_sketch)
                )
                span_mins_sk.append(float(np.min(vals_h)))
        if len(span_mins_sk) >= 4:
            q_span_sk = _conformal_lower_quantile(np.asarray(span_mins_sk), cfg.q_route)
            eff_slack_sk = min(cfg.slack_span_sketch, 0.25 * max(q_span_sk, 0.0))
            floor_span_sketch = q_span_sk - eff_slack_sk
        else:
            floor_span_sketch = floor_pay_sketch - cfg.slack_span_sketch

        if class_w_anchor is not None and class_w_anchor.sketch_cw_fp16 is not None:
            cw_sk_sims = (
                cfg.medoid_weight * np.max(class_w_anchor.sketch_cw_fp16 @ proto_sketch.T, axis=1)
                + cfg.centroid_weight * (class_w_anchor.sketch_cw_fp16 @ mu_sketch)
            )
            cw_max_sketch = float(_conformal_upper_quantile(cw_sk_sims, 1.0 - cfg.classw_null_quantile))
            cw_sk_q90 = float(np.quantile(cw_sk_sims, 0.90))
            cw_sk_q98 = float(np.quantile(cw_sk_sims, 0.98))
            if len(span_mins_sk) >= 4:
                sk_span_q05 = float(np.quantile(np.asarray(span_mins_sk), 0.05))
                if cw_sk_q98 < sk_span_q05:
                    floor_span_sketch = max(floor_span_sketch, 0.35 * cw_sk_q98 + 0.65 * sk_span_q05)
                elif cw_sk_q90 < sk_span_q05:
                    floor_span_sketch = max(floor_span_sketch, 0.5 * (cw_sk_q90 + sk_span_q05))
                elif floor_span_sketch < cw_sk_q90 and float(np.median(span_mins_sk)) > cw_sk_q90:
                    floor_span_sketch = max(floor_span_sketch, 0.5 * (floor_span_sketch + cw_sk_q90))

        resolved_e_pay: Optional[np.ndarray] = None
        if skeleton.has_variable_payload:
            if e_pay_train is not None and e_pay_train.shape[0] == e_u_tr.shape[0]:
                resolved_e_pay = _l2_normalize_rows(e_pay_train)
            elif encode_text_fn is not None:
                resolved_e_pay = _l2_normalize_rows(encode_text_fn(pay_texts))

        if resolved_e_pay is not None:
            proto_E_pay, mu_E_pay, loo_sE_pay, loo_vmf_pay, _ = _fit_single_view_own_route_stats(
                resolved_e_pay,
                min(cfg.k_payload_prototypes, resolved_e_pay.shape[0]),
                cfg.medoid_weight,
                cfg.centroid_weight,
                vmf_temp=cfg.vmf_temp_pay,
            )
            ppca_E_pay, _, oof_lp_pay, _ = _fit_oof_centered_ppca(
                resolved_e_pay,
                cfg.subspace_k,
                cfg.subspace_folds,
                lw_shrink=cfg.ppca_lw_shrink,
                eps_cov=cfg.ppca_eps_cov,
                envelope_q=cfg.envelope_q,
                mahal_slack_ratio=cfg.mahal_slack_ratio,
                mahal_abs_slack=cfg.mahal_abs_slack,
                bg_var=bg_var_E,
                bg_var_eta=cfg.ppca_bg_var_eta,
            )
            mu_sE_pay = float(np.mean(loo_sE_pay))
            floor_pay_E = max(0.0, _conformal_lower_quantile(loo_sE_pay, cfg.q_route) - cfg.slack_pay_e)

            oof_gaps = (loo_sE - mu_sE) - (loo_sE_pay - mu_sE_pay)
            cap_wrap_gap = _conformal_upper_quantile(oof_gaps, cfg.envelope_q) + cfg.slack_wrap_gap

            if class_w_anchor is not None:
                _, _, bg_pay_tr = class_w_anchor.ppca_E.score_mahal_and_logp_batch(resolved_e_pay)
                oof_pay_vmf = alpha_vmf * loo_vmf_pay + (1.0 - alpha_vmf) * (oof_lp_pay - bg_pay_tr)
                cw_pay_sims = (
                    cfg.medoid_weight * np.max(class_w_anchor.E_cw_fp16 @ proto_E_pay.T, axis=1)
                    + cfg.centroid_weight * (class_w_anchor.E_cw_fp16 @ mu_E_pay)
                )
                cw_max_pay_E = float(np.max(cw_pay_sims))
            else:
                oof_pay_vmf = alpha_vmf * loo_vmf_pay + (1.0 - alpha_vmf) * oof_lp_pay

            if encode_text_fn is not None:
                half_strs: List[str] = []
                half_ranges: List[Tuple[int, int]] = []
                for raw_t in texts_train:
                    sp_l = skeleton.extract_content_spans(raw_t)
                    if len(sp_l) >= 3:
                        i0 = len(half_strs)
                        sub_spans = sp_l[1:]
                        half_strs.extend(sub_spans)
                        half_ranges.append((i0, i0 + len(sub_spans)))
                if len(half_ranges) >= 4:
                    e_halves = _l2_normalize_rows(encode_text_fn(half_strs))
                    s_halves = (
                        cfg.medoid_weight * np.max(e_halves @ proto_E_pay.T, axis=1)
                        + cfg.centroid_weight * (e_halves @ mu_E_pay)
                    )
                    min_pair_s = np.asarray([float(np.min(s_halves[a:b])) for a, b in half_ranges])
                    q_span_e = _conformal_lower_quantile(min_pair_s, cfg.q_route)
                    eff_slack_e = min(cfg.slack_span_e, 0.25 * max(q_span_e, 0.0))
                    floor_span_E = max(0.0, q_span_e - eff_slack_e)
                    if class_w_anchor is not None:
                        cw_pay_q90 = float(np.quantile(cw_pay_sims, 0.90))
                        cw_pay_q98 = float(np.quantile(cw_pay_sims, 0.98))
                        sp_q05 = float(np.quantile(min_pair_s, 0.05))
                        if cw_pay_q98 < sp_q05:
                            floor_span_E = max(floor_span_E, 0.35 * cw_pay_q98 + 0.65 * sp_q05)
                        elif cw_pay_q90 < sp_q05:
                            floor_span_E = max(floor_span_E, 0.5 * (cw_pay_q90 + sp_q05))
                        elif floor_span_E < cw_pay_q90 and float(np.median(min_pair_s)) > cw_pay_q90:
                            floor_span_E = max(floor_span_E, 0.5 * (floor_span_E + cw_pay_q90))
                else:
                    floor_span_E = max(0.0, floor_pay_E - cfg.slack_span_e)
            else:
                floor_span_E = max(0.0, floor_pay_E - cfg.slack_span_e)

    proto_H_mid: Optional[np.ndarray] = None
    mu_H_mid: Optional[np.ndarray] = None
    ppca_H_mid: Optional[CenteredTangentPPCAModel] = None
    floor_H_mid = -1e9
    mu_sH_mid = 0.0
    cap_layer_gap = 1e9
    oof_hmid_llr: Optional[np.ndarray] = None
    if h_mid_train is not None and h_mid_train.shape[0] == e_u_tr.shape[0]:
        hm_proj = class_w_anchor.h_mid_projector if class_w_anchor is not None else None
        hm_u_tr = hm_proj.project(h_mid_train) if hm_proj is not None else _l2_normalize_rows(h_mid_train)
        if hm_u_tr.ndim == 1:
            hm_u_tr = hm_u_tr[None, :]
        proto_H_mid, mu_H_mid, loo_sHm, loo_vmf_Hm, _ = _fit_single_view_own_route_stats(
            hm_u_tr,
            min(cfg.k_prototypes, hm_u_tr.shape[0]),
            cfg.medoid_weight,
            cfg.centroid_weight,
            vmf_temp=cfg.vmf_temp_h,
        )
        bg_var_Hm = (
            class_w_anchor.ppca_H_mid.var_perp
            if (class_w_anchor is not None and class_w_anchor.ppca_H_mid is not None)
            else None
        )
        ppca_H_mid, _, oof_lp_hm, _ = _fit_oof_centered_ppca(
            hm_u_tr,
            cfg.subspace_k,
            cfg.subspace_folds,
            lw_shrink=cfg.ppca_lw_shrink,
            eps_cov=cfg.ppca_eps_cov,
            envelope_q=cfg.envelope_q,
            mahal_slack_ratio=cfg.mahal_slack_ratio,
            mahal_abs_slack=cfg.mahal_abs_slack,
            bg_var=bg_var_Hm,
            bg_var_eta=cfg.ppca_bg_var_eta,
        )
        mu_sH_mid = float(np.mean(loo_sHm))
        floor_H_mid = max(0.0, _conformal_lower_quantile(loo_sHm, cfg.q_route) - cfg.slack_h)
        layer_gaps = np.abs((loo_sH - mu_sH) - (loo_sHm - mu_sH_mid))
        cap_layer_gap = _conformal_upper_quantile(layer_gaps, cfg.envelope_q) + cfg.slack_layer_gap
        if class_w_anchor is not None and class_w_anchor.ppca_H_mid is not None:
            _, _, bg_hm = class_w_anchor.ppca_H_mid.score_mahal_and_logp_batch(hm_u_tr)
            oof_hmid_llr = alpha_vmf * loo_vmf_Hm + (1.0 - alpha_vmf) * (oof_lp_hm - bg_hm)
        else:
            oof_hmid_llr = alpha_vmf * loo_vmf_Hm + (1.0 - alpha_vmf) * oof_lp_hm

    oof_joint_llr = cfg.weight_llr_e * oof_llr_E + cfg.weight_llr_h * oof_llr_H
    tot_w = cfg.weight_llr_e + cfg.weight_llr_h
    if oof_pay_vmf is not None:
        oof_joint_llr = oof_joint_llr + cfg.weight_llr_pay * oof_pay_vmf
        tot_w += cfg.weight_llr_pay
    elif oof_sketch_sim is not None:
        oof_joint_llr = oof_joint_llr + cfg.weight_llr_sketch * oof_sketch_sim
        tot_w += cfg.weight_llr_sketch
    if oof_hmid_llr is not None:
        oof_joint_llr = oof_joint_llr + cfg.weight_llr_h_mid * oof_hmid_llr
        tot_w += cfg.weight_llr_h_mid
    oof_joint_llr = oof_joint_llr / max(tot_w, 1e-12)

    llr_oof_floor = _conformal_lower_quantile(oof_joint_llr, cfg.q_route) - cfg.conformal_llr_slack

    if class_w_anchor is not None:
        cw_vmf_E = _vmf_log_potential_batch(class_w_anchor.E_cw_fp16, p_E, cfg.vmf_temp_e)
        _, _, cw_lp_E = ppca_E.score_mahal_and_logp_batch(class_w_anchor.E_cw_fp16)
        _, _, cw_bg_E = class_w_anchor.ppca_E.score_mahal_and_logp_batch(class_w_anchor.E_cw_fp16)
        cw_llr_E = alpha_vmf * cw_vmf_E + (1.0 - alpha_vmf) * (cw_lp_E - cw_bg_E)

        cw_vmf_H = _vmf_log_potential_batch(class_w_anchor.H_cw_fp16, p_H, cfg.vmf_temp_h)
        _, _, cw_lp_H = ppca_H.score_mahal_and_logp_batch(class_w_anchor.H_cw_fp16)
        _, _, cw_bg_H = class_w_anchor.ppca_H.score_mahal_and_logp_batch(class_w_anchor.H_cw_fp16)
        cw_llr_H = alpha_vmf * cw_vmf_H + (1.0 - alpha_vmf) * (cw_lp_H - cw_bg_H)

        cw_joint = cfg.weight_llr_e * cw_llr_E + cfg.weight_llr_h * cw_llr_H
        cw_w = cfg.weight_llr_e + cfg.weight_llr_h
        if proto_E_pay is not None and ppca_E_pay is not None:
            cw_vmf_p = _vmf_log_potential_batch(class_w_anchor.E_cw_fp16, proto_E_pay, cfg.vmf_temp_pay)
            _, _, cw_lp_p = ppca_E_pay.score_mahal_and_logp_batch(class_w_anchor.E_cw_fp16)
            cw_joint = cw_joint + cfg.weight_llr_pay * (alpha_vmf * cw_vmf_p + (1.0 - alpha_vmf) * (cw_lp_p - cw_bg_E))
            cw_w += cfg.weight_llr_pay
        elif proto_sketch is not None and skeleton.has_variable_payload and class_w_anchor.sketch_cw_fp16 is not None:
            cw_vmf_sk = _vmf_log_potential_batch(class_w_anchor.sketch_cw_fp16, proto_sketch, cfg.vmf_temp_pay)
            cw_joint = cw_joint + cfg.weight_llr_sketch * cw_vmf_sk
            cw_w += cfg.weight_llr_sketch
        if (
            proto_H_mid is not None
            and ppca_H_mid is not None
            and class_w_anchor.H_mid_cw_fp16 is not None
            and class_w_anchor.ppca_H_mid is not None
        ):
            cw_vmf_hm = _vmf_log_potential_batch(class_w_anchor.H_mid_cw_fp16, proto_H_mid, cfg.vmf_temp_h)
            _, _, cw_lp_hm = ppca_H_mid.score_mahal_and_logp_batch(class_w_anchor.H_mid_cw_fp16)
            _, _, cw_bg_hm = class_w_anchor.ppca_H_mid.score_mahal_and_logp_batch(class_w_anchor.H_mid_cw_fp16)
            cw_joint = cw_joint + cfg.weight_llr_h_mid * (
                alpha_vmf * cw_vmf_hm + (1.0 - alpha_vmf) * (cw_lp_hm - cw_bg_hm)
            )
            cw_w += cfg.weight_llr_h_mid
        cw_joint = cw_joint / max(cw_w, 1e-12)
        cw_null_hi = _conformal_upper_quantile(cw_joint, 1.0 - cfg.classw_null_quantile)
        oof_q10 = float(np.quantile(oof_joint_llr, 0.04))
        if cw_null_hi < oof_q10:
            llr_floor = max(llr_oof_floor, 0.5 * (cw_null_hi + llr_oof_floor))
        else:
            llr_floor = llr_oof_floor
    else:
        llr_floor = llr_oof_floor

    return DualViewSkillSlot(
        skill_id=str(skill_id),
        lane=lane_enum,
        role_key=role_key if role_key is not None else f"skill_role:{skill_id}",
        proto_E_fp16=_as_readonly_fp16(p_E),  # type: ignore[arg-type]
        mu_E_fp16=_as_readonly_fp16(mu_E),  # type: ignore[arg-type]
        proto_H_fp16=_as_readonly_fp16(p_H),  # type: ignore[arg-type]
        mu_H_fp16=_as_readonly_fp16(mu_H),  # type: ignore[arg-type]
        sub_E_fp16=_as_readonly_fp16(sub_E),  # type: ignore[arg-type]
        sub_H_fp16=_as_readonly_fp16(sub_H),  # type: ignore[arg-type]
        floor_E=float(round(floor_E, 10)),
        floor_H=float(round(floor_H, 10)),
        z_floor=float(round(z_floor, 10)),
        floor_sub_E=float(round(floor_sub_E, 10)),
        floor_sub_H=float(round(floor_sub_H, 10)),
        mu_sE=float(round(mu_sE, 10)),
        std_sE=float(round(std_sE, 10)),
        mu_sH=float(round(mu_sH, 10)),
        std_sH=float(round(std_sH, 10)),
        medoid_texts=medoid_texts,
        ppca_E=ppca_E,
        ppca_H=ppca_H,
        cap_mahal_E=float(round(cap_mahal_E, 10)),
        cap_mahal_H=float(round(cap_mahal_H, 10)),
        llr_floor=float(round(llr_floor, 10)),
        cw_bg_offset_E=float(round(cw_bg_offset_E, 10)),
        cw_bg_offset_H=float(round(cw_bg_offset_H, 10)),
        cw_max_E=float(round(cw_max_E, 10)),
        cw_max_pay_E=float(round(cw_max_pay_E, 10)),
        prompt_skeleton=skeleton,
        proto_sketch_fp16=_as_readonly_fp16(proto_sketch),
        mu_sketch_fp16=_as_readonly_fp16(mu_sketch),
        floor_pay_sketch=float(round(floor_pay_sketch, 10)),
        floor_span_sketch=float(round(floor_span_sketch, 10)),
        cw_max_sketch=float(round(cw_max_sketch, 10)),
        proto_E_pay_fp16=_as_readonly_fp16(proto_E_pay),
        mu_E_pay_fp16=_as_readonly_fp16(mu_E_pay),
        ppca_E_pay=ppca_E_pay,
        floor_pay_E=float(round(floor_pay_E, 10)),
        floor_span_E=float(round(floor_span_E, 10)),
        mu_sE_pay=float(round(mu_sE_pay, 10)),
        cap_wrap_gap=float(round(cap_wrap_gap, 10)),
        cw_bg_offset_pay=float(round(cw_bg_offset_pay, 10)),
        proto_H_mid_fp16=_as_readonly_fp16(proto_H_mid),
        mu_H_mid_fp16=_as_readonly_fp16(mu_H_mid),
        ppca_H_mid=ppca_H_mid,
        floor_H_mid=float(round(floor_H_mid, 10)),
        mu_sH_mid=float(round(mu_sH_mid, 10)),
        cap_layer_gap=float(round(cap_layer_gap, 10)),
        medoid_weight=float(cfg.medoid_weight),
        centroid_weight=float(cfg.centroid_weight),
        calibrated_with_class_w_anchor=(class_w_anchor is not None),
    )


class _LazyExtremumHeap:
    """O(log K) exact indexed binary heap tracker with zero excised residue (`Hot == Cold` invariant).

    Maintains a bijection `_pos[key] <-> _heap[idx]` so `remove(key)` physically deletes the
    excised key and its float64 coordinate from `_heap` in `O(log K)` time, leaving zero
    dead entries in RAM or serialized snapshots.
    """

    __slots__ = ("_is_max", "_heap", "_live", "_pos")

    def __init__(self, is_max: bool) -> None:
        self._is_max = bool(is_max)
        self._heap: List[Tuple[float, str]] = []
        self._live: Dict[str, float] = {}
        self._pos: Dict[str, int] = {}

    def _sift_up(self, idx: int) -> None:
        heap = self._heap
        pos = self._pos
        item = heap[idx]
        while idx > 0:
            parent_idx = (idx - 1) >> 1
            parent = heap[parent_idx]
            if item < parent:
                heap[idx] = parent
                pos[parent[1]] = idx
                idx = parent_idx
            else:
                break
        heap[idx] = item
        pos[item[1]] = idx

    def _sift_down(self, idx: int) -> None:
        heap = self._heap
        pos = self._pos
        n = len(heap)
        item = heap[idx]
        while True:
            left = (idx << 1) + 1
            if left >= n:
                break
            right = left + 1
            best = right if (right < n and heap[right] < heap[left]) else left
            if heap[best] < item:
                child = heap[best]
                heap[idx] = child
                pos[child[1]] = idx
                idx = best
            else:
                break
        heap[idx] = item
        pos[item[1]] = idx

    def insert(self, key: str, value: float) -> None:
        v = float(value)
        sv = -v if self._is_max else v
        self._live[key] = v
        idx = self._pos.get(key)
        if idx is not None:
            self._heap[idx] = (sv, key)
            self._sift_up(idx)
            self._sift_down(self._pos[key])
        else:
            idx = len(self._heap)
            self._heap.append((sv, key))
            self._pos[key] = idx
            self._sift_up(idx)

    def remove(self, key: str) -> None:
        self._live.pop(key, None)
        idx = self._pos.pop(key, None)
        if idx is None:
            return
        last = self._heap.pop()
        if idx < len(self._heap):
            self._heap[idx] = last
            self._pos[last[1]] = idx
            self._sift_up(idx)
            self._sift_down(self._pos[last[1]])

    def __len__(self) -> int:
        return len(self._live)

    def value(self) -> Optional[float]:
        if not self._heap:
            return None
        return self._live[self._heap[0][1]]

    def __getstate__(self) -> Tuple[bool, List[Tuple[str, float]]]:
        return (self._is_max, [(k, self._live[k]) for k in sorted(self._live)])

    def __setstate__(self, state: Tuple[bool, List[Tuple[str, float]]]) -> None:
        is_max, items = state
        self._is_max = bool(is_max)
        self._heap = []
        self._live = {}
        self._pos = {}
        for k, v in items:
            self.insert(k, v)


class _BucketTreeNode:
    """Single node in the Frozen-Codebook O(log K) Exact-Deletion Bucket Index."""

    __slots__ = (
        "node_id",
        "depth",
        "centroid",
        "children",
        "live_skills",
        "max_theta",
        "min_floor",
        "max_perp",
        "box_lo",
        "box_hi",
    )

    def __init__(self, node_id: int, depth: int, centroid: np.ndarray, proj_dim: int) -> None:
        self.node_id = node_id
        self.depth = depth
        self.centroid = centroid  # [d_emb] frozen unit centroid
        self.children: List["_BucketTreeNode"] = []
        self.live_skills: Set[str] = set()
        self.max_theta = _LazyExtremumHeap(is_max=True)
        self.min_floor = _LazyExtremumHeap(is_max=False)
        self.max_perp = _LazyExtremumHeap(is_max=True)
        self.box_lo: List[_LazyExtremumHeap] = [_LazyExtremumHeap(is_max=False) for _ in range(proj_dim)]
        self.box_hi: List[_LazyExtremumHeap] = [_LazyExtremumHeap(is_max=True) for _ in range(proj_dim)]

    def __getstate__(self) -> Tuple[Any, ...]:
        return (
            self.node_id,
            self.depth,
            self.centroid,
            self.children,
            tuple(sorted(self.live_skills)),
            self.max_theta,
            self.min_floor,
            self.max_perp,
            self.box_lo,
            self.box_hi,
        )

    def __setstate__(self, state: Tuple[Any, ...]) -> None:
        (
            self.node_id,
            self.depth,
            self.centroid,
            self.children,
            live_tuple,
            self.max_theta,
            self.min_floor,
            self.max_perp,
            self.box_lo,
            self.box_hi,
        ) = state
        self.live_skills = set(live_tuple)


class FrozenCodebookBucketIndex:
    """Frozen-Codebook Hierarchical `O(log K)` Exact-Deletion Bucket Index.

    Properties:
      1. **Immutable Codebook**: All tree centroids and the orthonormal projection matrix `P`
         are generated ONCE from a fixed seed (or disjoint Class-W corpus) and NEVER mutated
         when skills enroll or excise.
      2. **Zero False Negatives (Exact Recall)**: Combines TWO provable Cauchy-Schwarz / spherical
         triangle upper bounds (`cos(max(0, theta_q - max_theta))` AND exact axis-aligned projected
         box + perpendicular residual bound) so pruned subtrees are mathematically incapable of
         containing any skill that passes `s_E >= floor_E`.
      3. **Bit-Exact `Hot == Cold` (`DelSHA == 0`)**: Removing a skill deletes it from its exact
         root-to-leaf path in `O(depth * proj_dim * log K)`, leaving canonical bucket membership
         and node envelopes 100% identical to cold-building from survivors in ANY permutation!
    """

    def __init__(
        self,
        dim_e: int,
        *,
        branching: int = 4,
        depth: int = 3,
        proj_dim: int = 16,
        seed: int = 20261210,
        class_w_embeddings: Optional[np.ndarray] = None,
    ) -> None:
        self.dim_e = int(dim_e)
        self.branching = max(2, int(branching))
        self.depth = max(1, int(depth))
        self.proj_dim = max(1, min(int(proj_dim), self.dim_e))
        self.seed = int(seed)

        rng = np.random.default_rng(self.seed)
        cw_arg = (
            class_w_embeddings
            if (class_w_embeddings is not None and np.asarray(class_w_embeddings).shape[0] >= self.proj_dim)
            else None
        )
        self.proj_matrix = build_immutable_orthonormal_basis(
            cw_arg, self.proj_dim, self.dim_e, seed=self.seed
        )

        self._nodes: List[_BucketTreeNode] = []
        root_centroid = np.zeros(self.dim_e, dtype=np.float64)
        root_centroid[0] = 1.0
        self.root = self._build_frozen_tree(depth_rem=self.depth, parent_c=root_centroid, rng=rng, level=0)
        self._skill_paths: Dict[str, List[_BucketTreeNode]] = {}
        self.last_candidates_inspected: int = 0
        self.last_nodes_pruned: int = 0

    def _build_frozen_tree(
        self,
        depth_rem: int,
        parent_c: np.ndarray,
        rng: np.random.Generator,
        level: int,
    ) -> _BucketTreeNode:
        nid = len(self._nodes)
        node = _BucketTreeNode(nid, level, parent_c, self.proj_dim)
        self._nodes.append(node)
        if depth_rem <= 0:
            return node

        # Deterministic spread child unit centroids (orthogonalized at level 0, localized below)
        if level == 0:
            raw = rng.normal(0.0, 1.0, size=(self.branching, self.dim_e))
            children_c = _l2_normalize_rows(raw)
        else:
            step = 0.55 / float(level)
            perturb = rng.normal(0.0, step, size=(self.branching, self.dim_e))
            children_c = _l2_normalize_rows(parent_c[None, :] + perturb)

        for j in range(self.branching):
            child = self._build_frozen_tree(depth_rem - 1, children_c[j], rng, level + 1)
            node.children.append(child)
        return node

    def _assign_path(self, mu_e: np.ndarray) -> List[_BucketTreeNode]:
        """Deterministic root-to-leaf path depending ONLY on frozen centroids and `mu_e`."""
        path = [self.root]
        cur = self.root
        while cur.children:
            best_j = 0
            best_sim = -2.0
            for j, ch in enumerate(cur.children):
                s = float(np.dot(mu_e, ch.centroid))
                if s > best_sim:
                    best_sim = s
                    best_j = j
            cur = cur.children[best_j]
            path.append(cur)
        return path

    def enroll(self, slot: DualViewSkillSlot) -> int:
        """Insert `slot` along its exact frozen-codebook path atomically (O(depth * proj_dim * log K))."""
        mu_e = np.asarray(slot.mu_E_fp16, dtype=np.float64)
        proto_e = np.asarray(slot.proto_E_fp16, dtype=np.float64)
        if mu_e.ndim != 1 or mu_e.shape[0] != self.dim_e:
            raise ValueError(
                f"FrozenCodebookBucketIndex expected mu_E_fp16 shape ({self.dim_e},), got {mu_e.shape}."
            )
        if proto_e.ndim != 2 or proto_e.shape[1] != self.dim_e:
            raise ValueError(
                f"FrozenCodebookBucketIndex expected proto_E_fp16 shape (K, {self.dim_e}), got {proto_e.shape}."
            )
        vecs = np.vstack([proto_e, mu_e[None, :]])  # [K+1, dim_e]
        proj = vecs @ self.proj_matrix.T             # [K+1, proj_dim]
        par_norm_sq = np.sum(proj * proj, axis=1)
        perp_norms = np.sqrt(np.maximum(0.0, 1.0 - par_norm_sq))
        max_perp_s = float(np.max(perp_norms))
        lo_s = np.min(proj, axis=0)
        hi_s = np.max(proj, axis=0)
        path = self._assign_path(mu_e)
        thetas = [float(np.max(np.arccos(np.clip(vecs @ node.centroid, -1.0, 1.0)))) for node in path]

        if slot.skill_id in self._skill_paths:
            self.excise(slot.skill_id)

        for node, theta_s in zip(path, thetas):
            node.live_skills.add(slot.skill_id)
            node.max_theta.insert(slot.skill_id, theta_s)
            node.min_floor.insert(slot.skill_id, slot.floor_E)
            node.max_perp.insert(slot.skill_id, max_perp_s)
            for j in range(self.proj_dim):
                node.box_lo[j].insert(slot.skill_id, float(lo_s[j]))
                node.box_hi[j].insert(slot.skill_id, float(hi_s[j]))

        self._skill_paths[slot.skill_id] = path
        return path[-1].node_id

    def excise(self, skill_id: str) -> bool:
        """Exact O(depth * proj_dim) deletion from the frozen-codebook tree."""
        path = self._skill_paths.pop(skill_id, None)
        if path is None:
            return False
        for node in path:
            node.live_skills.discard(skill_id)
            node.max_theta.remove(skill_id)
            node.min_floor.remove(skill_id)
            node.max_perp.remove(skill_id)
            for j in range(self.proj_dim):
                node.box_lo[j].remove(skill_id)
                node.box_hi[j].remove(skill_id)
        return True

    def query_candidates(self, e_unit: np.ndarray) -> List[str]:
        """Exact branch-and-bound candidate retrieval with 0 false negatives vs brute force."""
        q_par = self.proj_matrix @ e_unit
        q_perp = math.sqrt(max(0.0, 1.0 - float(np.dot(q_par, q_par))))

        candidates: List[str] = []
        pruned = 0

        def _can_prune(node: _BucketTreeNode) -> bool:
            if not node.live_skills:
                return True
            min_f = node.min_floor.value()
            if min_f is None:
                return True
            # Bound 1: Spherical cone triangle inequality on frozen node centroid
            if node.depth > 0:
                m_th = node.max_theta.value()
                if m_th is not None:
                    q_th = math.acos(max(-1.0, min(1.0, float(np.dot(e_unit, node.centroid)))))
                    cone_ub = math.cos(max(0.0, q_th - m_th))
                    if cone_ub < min_f - 1e-7:
                        return True
            # Bound 2: Exact orthonormal-projected AABB + perpendicular Cauchy-Schwarz bound
            m_perp = node.max_perp.value()
            if m_perp is not None:
                box_ub = q_perp * m_perp
                for j in range(self.proj_dim):
                    qj = float(q_par[j])
                    lo_j = node.box_lo[j].value()
                    hi_j = node.box_hi[j].value()
                    if lo_j is None or hi_j is None:
                        return True
                    box_ub += qj * hi_j if qj >= 0.0 else qj * lo_j
                if box_ub < min_f - 1e-7:
                    return True
            return False

        def _dfs(node: _BucketTreeNode) -> None:
            nonlocal pruned
            if _can_prune(node):
                if node.live_skills:
                    pruned += 1
                return
            if not node.children:
                candidates.extend(sorted(node.live_skills))
                return
            # Visit children in deterministic highest-centroid-similarity order
            scored_children = sorted(
                ((float(np.dot(e_unit, ch.centroid)), ch.node_id, ch) for ch in node.children if ch.live_skills),
                key=lambda t: (-t[0], t[1]),
            )
            for _, _, ch in scored_children:
                _dfs(ch)

        _dfs(self.root)
        candidates.sort()
        self.last_candidates_inspected = len(candidates)
        self.last_nodes_pruned = pruned
        return candidates

    def canonical_digest(self) -> str:
        """Canonical SHA-256 of surviving bucket memberships and exact node bounds (Hot == Cold!)."""
        non_empty = []
        for node in self._nodes:
            if not node.live_skills:
                continue
            non_empty.append(
                {
                    "node_id": node.node_id,
                    "live_skills": sorted(node.live_skills),
                    "max_theta": round(float(node.max_theta.value() or 0.0), 10),
                    "min_floor": round(float(node.min_floor.value() or 0.0), 10),
                    "max_perp": round(float(node.max_perp.value() or 0.0), 10),
                }
            )
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "dim_e": self.dim_e,
                    "branching": self.branching,
                    "depth": self.depth,
                    "proj_dim": self.proj_dim,
                    "seed": self.seed,
                    "nodes": non_empty,
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        st = dict(self.__dict__)
        st["_skill_paths"] = {sid: self._skill_paths[sid] for sid in sorted(self._skill_paths)}
        st["last_candidates_inspected"] = 0
        st["last_nodes_pruned"] = 0
        return st


class HierarchicalPQCodebookIndex:
    """3-Level Immutable Cross-Polytope Product-Quantized Tree Index scaling to `10,000+` skills.

    Formal & Algorithmic Guarantees:
      1. **Deductive `DelSHA == 0` (`Hot == Cold`, `[PROVED in Lean 4]`)**:
         All cross-polytope projection blocks `proj_all_f32` and the Stage-1 64-D projection
         `stage1_proj_f32` are constructed ONCE from immutable Class-W embeddings + fixed seeds
         (`0` revocable skill coupling). `excise()` removes a deleted skill from its exact
         root-to-leaf cells and Stage-1 row in `O(n_trees * k_p)` time with zero residue.
      2. **Deductive Zero-False-Negative Stage-1 Filter (`[PROVED in Lean 4]`)**:
         Shortlisted candidates are vectorized-screened in L1 cache via the exact orthogonal
         Cauchy-Schwarz upper bound `(P_64 mu).(P_64 q) + ||mu_perp||*||q_perp|| + w_med*delta >= floor_E`
         (`LifelongJubileeTrack4.stage1_centroid_radius_prune_sound`).
      3. **Exact vs Multi-Probe Recall Semantics**:
         - For `|active| <= exact_small_k` (default 64), Stage-1 screens all active slots directly,
           providing 100% deductive brute-force parity in `< 0.01 ms`.
         - For `|active| > exact_small_k` (e.g., `K = 10,000+`), 3-level `(32x32x32 = 32,768` leaves/tree)
           multi-probe cross-polytope traversal retrieves candidates in `O(log K)` (`<= 2.0 ms`,
           `>= 99.0%` recall@1 empirically). Select `RouterConfig(index_backend="exact_bnb")` or
           `"brute_force"` when deductive 100% worst-case brute-force recall parity is required.
    """

    def __init__(
        self,
        dim_e: int,
        *,
        n_trees: int = 4,
        sub_dim: int = 16,
        probe_l1: int = 3,
        probe_l2: int = 3,
        probe_l3: int = 3,
        stage1_proj_dim: int = 64,
        exact_small_k: int = 64,
        medoid_weight: float = 0.55,
        seed: int = 20261210,
        class_w_embeddings: Optional[np.ndarray] = None,
    ) -> None:
        self.dim_e = int(dim_e)
        self.n_trees = max(1, int(n_trees))
        self.sub_dim = max(2, min(int(sub_dim), max(2, self.dim_e // 3)))
        self.num_centroids = 2 * self.sub_dim
        self.l2_stride = self.num_centroids
        self.l1_stride = self.num_centroids * self.num_centroids
        self.leaves_per_tree = self.num_centroids ** 3
        self.probe_l1 = max(1, min(int(probe_l1), self.num_centroids))
        self.probe_l2 = max(1, min(int(probe_l2), self.num_centroids))
        self.probe_l3 = max(1, min(int(probe_l3), self.num_centroids))
        self.stage1_dim = max(1, min(int(stage1_proj_dim), self.dim_e))
        self.exact_small_k = max(0, int(exact_small_k))
        self.medoid_weight = float(medoid_weight)
        self.seed = int(seed)

        three_s = 3 * self.sub_dim
        proj_blocks: List[np.ndarray] = []
        for f in range(self.n_trees):
            if f == 0 and class_w_embeddings is not None and np.asarray(class_w_embeddings).shape[0] >= 2:
                block = build_immutable_orthonormal_basis(
                    class_w_embeddings, min(three_s, self.dim_e), self.dim_e, seed=self.seed + 101
                )
            else:
                block = build_immutable_orthonormal_basis(
                    None, min(three_s, self.dim_e), self.dim_e, seed=self.seed + 1009 * (f + 1)
                )
            if block.shape[0] < three_s:
                pad = np.zeros((three_s - block.shape[0], self.dim_e), dtype=np.float64)
                block = np.vstack([block, pad])
            proj_blocks.append(block[:three_s])
        self.proj_all_f32 = np.ascontiguousarray(np.vstack(proj_blocks), dtype=np.float32)

        s1_mat = build_immutable_orthonormal_basis(
            class_w_embeddings, self.stage1_dim, self.dim_e, seed=self.seed + 7777
        )
        self.stage1_proj_f32 = np.ascontiguousarray(s1_mat, dtype=np.float32)

        self._leaf_sets: Dict[int, Set[int]] = {}
        self._l1_counts = np.zeros((self.n_trees, self.num_centroids), dtype=np.int32)
        self._l2_counts = np.zeros((self.n_trees, self.num_centroids, self.num_centroids), dtype=np.int32)

        cap0 = 256
        self._mu_s1_f32 = np.zeros((cap0, self.stage1_dim), dtype=np.float32)
        self._mu_perp_f32 = np.zeros(cap0, dtype=np.float32)
        self._rad_margin_f32 = np.zeros(cap0, dtype=np.float32)
        self._floor_f32 = np.zeros(cap0, dtype=np.float32)
        self._row_to_id: List[Optional[str]] = [None] * cap0
        self._id_to_row: Dict[str, int] = {}
        self._free_rows: List[int] = []
        self._high_row: int = 0
        self._skill_leaves: Dict[str, Tuple[int, ...]] = {}
        self._nullspace_rows: Set[int] = set()
        eff_block_dim = min(three_s, self.dim_e)
        self._nullspace_energy_thresh: float = (
            0.25 * (float(eff_block_dim) / float(self.dim_e)) if eff_block_dim < self.dim_e else 0.0
        )

        self._seen_stamp = np.zeros(cap0, dtype=np.int32)
        self._stamp_clock: int = 0
        self.last_pq_candidates: int = 0
        self.last_candidates_inspected: int = 0
        self.last_nodes_pruned: int = 0
        self.last_cone_saturated: bool = False

    def _grow_capacity(self) -> None:
        old_cap = self._mu_s1_f32.shape[0]
        new_cap = old_cap * 2
        new_mu = np.zeros((new_cap, self.stage1_dim), dtype=np.float32)
        new_mu[:old_cap] = self._mu_s1_f32
        self._mu_s1_f32 = new_mu
        self._mu_perp_f32 = np.pad(self._mu_perp_f32, (0, old_cap))
        self._rad_margin_f32 = np.pad(self._rad_margin_f32, (0, old_cap))
        self._floor_f32 = np.pad(self._floor_f32, (0, old_cap))
        self._seen_stamp = np.pad(self._seen_stamp, (0, old_cap))
        self._row_to_id.extend([None] * old_cap)

    def _shrink_capacity(self) -> None:
        cur_cap = self._mu_s1_f32.shape[0]
        if cur_cap <= 256 or self._high_row > cur_cap // 4:
            return
        new_cap = cur_cap
        while new_cap > 256 and self._high_row <= new_cap // 4:
            new_cap //= 2
        new_cap = max(256, new_cap)
        self._mu_s1_f32 = np.ascontiguousarray(self._mu_s1_f32[:new_cap].copy(), dtype=np.float32)
        self._mu_perp_f32 = self._mu_perp_f32[:new_cap].copy()
        self._rad_margin_f32 = self._rad_margin_f32[:new_cap].copy()
        self._floor_f32 = self._floor_f32[:new_cap].copy()
        self._seen_stamp = self._seen_stamp[:new_cap].copy()
        self._row_to_id = self._row_to_id[:new_cap]

    def _alloc_row(self, skill_id: str) -> int:
        if self._free_rows:
            r = self._free_rows.pop()
        else:
            if self._high_row >= self._mu_s1_f32.shape[0]:
                self._grow_capacity()
            r = self._high_row
            self._high_row += 1
        self._row_to_id[r] = skill_id
        self._id_to_row[skill_id] = r
        return r

    @staticmethod
    def _top_cross_polytope_codes(z_sub: np.ndarray, top_m: int) -> List[int]:
        s = int(z_sub.shape[0])
        if top_m == 1:
            j = int(np.argmax(np.abs(z_sub)))
            return [j if float(z_sub[j]) >= 0.0 else j + s]
        signed = np.empty(2 * s, dtype=np.float32)
        signed[:s] = z_sub
        signed[s:] = -z_sub
        m = min(top_m, 2 * s)
        part = np.argpartition(-signed, m - 1)[:m]
        if m <= 4:
            lst = part.tolist()
            lst.sort(key=lambda idx: (-float(signed[idx]), int(idx)))
            return lst
        order = np.lexsort((part, -signed[part]))
        return part[order].tolist()

    def _encode_vector_leaves(self, vec_f32: np.ndarray, m1: int, m2: int, m3: int) -> List[int]:
        z = (self.proj_all_f32 @ vec_f32).reshape(self.n_trees, 3, self.sub_dim)
        leaves: List[int] = []
        s1 = self.l1_stride
        s2 = self.l2_stride
        lpt = self.leaves_per_tree
        for f in range(self.n_trees):
            c1_list = self._top_cross_polytope_codes(z[f, 0], m1)
            c2_list = self._top_cross_polytope_codes(z[f, 1], m2)
            c3_list = self._top_cross_polytope_codes(z[f, 2], m3)
            base_f = f * lpt
            for c1 in c1_list:
                b1 = base_f + c1 * s1
                for c2 in c2_list:
                    b2 = b1 + c2 * s2
                    for c3 in c3_list:
                        leaves.append(b2 + c3)
        return leaves

    def enroll(self, slot: DualViewSkillSlot) -> int:
        # Validate and precompute everything BEFORE mutating existing rows or allocating a row.
        mu64 = np.asarray(slot.mu_E_fp16, dtype=np.float64)
        protos64 = np.asarray(slot.proto_E_fp16, dtype=np.float64)
        if mu64.ndim != 1 or mu64.shape[0] != self.dim_e:
            raise ValueError(
                f"HierarchicalPQCodebookIndex expected mu_E_fp16 shape ({self.dim_e},), got {mu64.shape}."
            )
        if not np.all(np.isfinite(mu64)):
            raise ValueError(
                f"Non-finite mu_E_fp16 forbidden in HierarchicalPQCodebookIndex.enroll ({slot.skill_id!r})."
            )
        mu_norm = float(np.linalg.norm(mu64))
        if not math.isfinite(mu_norm) or mu_norm <= 1e-8 or abs(mu_norm - 1.0) > 1e-2:
            raise ValueError(
                f"HierarchicalPQCodebookIndex.enroll requires unit-norm mu_E_fp16 (got ||mu||={mu_norm:.6g}) for {slot.skill_id!r}."
            )
        if protos64.ndim != 2 or protos64.shape[1] != self.dim_e:
            raise ValueError(
                f"HierarchicalPQCodebookIndex expected proto_E_fp16 shape (K, {self.dim_e}), got {protos64.shape}."
            )
        if not np.all(np.isfinite(protos64)):
            raise ValueError(
                f"Non-finite proto_E_fp16 forbidden in HierarchicalPQCodebookIndex.enroll ({slot.skill_id!r})."
            )
        if protos64.shape[0] > 0:
            p_norms = np.linalg.norm(protos64, axis=1)
            if np.any(p_norms <= 1e-8) or np.any(np.abs(p_norms - 1.0) > 1e-2):
                raise ValueError(
                    f"HierarchicalPQCodebookIndex.enroll requires unit-norm proto_E_fp16 rows for {slot.skill_id!r}."
                )
        floor_val = float(slot.floor_E)
        if not math.isfinite(floor_val):
            raise ValueError(f"Non-finite floor_E ({floor_val!r}) forbidden in HierarchicalPQCodebookIndex.enroll.")

        mu64 = mu64 / mu_norm
        mu32 = mu64.astype(np.float32)
        if protos64.shape[0] > 0:
            protos64 = protos64 / np.linalg.norm(protos64, axis=1, keepdims=True)
        diffs = protos64 - mu64[None, :]
        max_delta = float(np.max(np.linalg.norm(diffs, axis=1))) if protos64.shape[0] > 0 else 0.0

        mu_proj = self.stage1_proj_f32 @ mu32
        mu_norm_sq = float(np.dot(mu32, mu32))
        par_sq = min(mu_norm_sq, float(np.dot(mu_proj, mu_proj)))
        mu_perp_val = math.sqrt(max(0.0, mu_norm_sq - par_sq))
        rad_margin_val = float(self.medoid_weight * max_delta + 5e-4)

        is_nullspace = False
        if self._nullspace_energy_thresh > 0.0:
            z_mu = (self.proj_all_f32 @ mu32).reshape(self.n_trees, 3, self.sub_dim)
            mean_tree_energy = float(np.mean(np.sum(z_mu * z_mu, axis=(1, 2))))
            is_nullspace = mean_tree_energy < self._nullspace_energy_thresh

        leaf_set: Set[int] = set(self._encode_vector_leaves(mu32, m1=2, m2=2, m3=1))
        for k in range(protos64.shape[0]):
            leaf_set.update(self._encode_vector_leaves(protos64[k].astype(np.float32), m1=1, m2=1, m3=1))
        sorted_leaves = tuple(sorted(leaf_set))

        if slot.skill_id in self._id_to_row:
            self.excise(slot.skill_id)

        row = self._alloc_row(slot.skill_id)
        self._mu_s1_f32[row] = mu_proj
        self._mu_perp_f32[row] = mu_perp_val
        self._rad_margin_f32[row] = rad_margin_val
        self._floor_f32[row] = floor_val
        if is_nullspace:
            self._nullspace_rows.add(row)

        s1 = self.l1_stride
        s2 = self.l2_stride
        lpt = self.leaves_per_tree
        leaf_sets = self._leaf_sets
        for lid in sorted_leaves:
            b = leaf_sets.get(lid)
            if b is None:
                b = set()
                leaf_sets[lid] = b
            b.add(row)
            f = lid // lpt
            rem = lid % lpt
            c1 = rem // s1
            c2 = (rem % s1) // s2
            self._l1_counts[f, c1] += 1
            self._l2_counts[f, c1, c2] += 1
        self._skill_leaves[slot.skill_id] = sorted_leaves
        return sorted_leaves[0]

    def excise(self, skill_id: str) -> bool:
        """Exact `O(n_trees * k_prototypes)` swap-with-last deletion with `0` residue (`DelSHA == 0`)."""
        row = self._id_to_row.pop(skill_id, None)
        if row is None:
            return False
        self._nullspace_rows.discard(row)
        leaves = self._skill_leaves.pop(skill_id, ())
        s1 = self.l1_stride
        s2 = self.l2_stride
        lpt = self.leaves_per_tree
        leaf_sets = self._leaf_sets
        for lid in leaves:
            b = leaf_sets.get(lid)
            if b is not None:
                b.discard(row)
                if not b:
                    del leaf_sets[lid]
            f = lid // lpt
            rem = lid % lpt
            c1 = rem // s1
            c2 = (rem % s1) // s2
            self._l1_counts[f, c1] -= 1
            self._l2_counts[f, c1, c2] -= 1

        # Swap-with-last compaction so `_high_row == len(_id_to_row)` and `_free_rows == []` always!
        last_row = self._high_row - 1
        if row != last_row and last_row >= 0:
            mover_id = self._row_to_id[last_row]
            self._mu_s1_f32[row] = self._mu_s1_f32[last_row]
            self._mu_perp_f32[row] = self._mu_perp_f32[last_row]
            self._rad_margin_f32[row] = self._rad_margin_f32[last_row]
            self._floor_f32[row] = self._floor_f32[last_row]
            self._row_to_id[row] = mover_id
            if last_row in self._nullspace_rows:
                self._nullspace_rows.discard(last_row)
                self._nullspace_rows.add(row)
            if mover_id is not None:
                self._id_to_row[mover_id] = row
                for mlid in self._skill_leaves.get(mover_id, ()):
                    mb = leaf_sets.get(mlid)
                    if mb is not None:
                        mb.discard(last_row)
                        mb.add(row)
        if last_row >= 0:
            self._nullspace_rows.discard(last_row)
            self._row_to_id[last_row] = None
            self._mu_s1_f32[last_row].fill(0.0)
            self._mu_perp_f32[last_row] = 0.0
            self._rad_margin_f32[last_row] = 0.0
            self._floor_f32[last_row] = 0.0
            self._seen_stamp[last_row] = 0
            self._high_row = last_row

        self._free_rows.clear()
        if self._high_row == 0:
            self._seen_stamp.fill(0)
            self._stamp_clock = 0
        self._shrink_capacity()
        return True

    def __getstate__(self) -> Dict[str, Any]:
        """Serialize in canonical sorted skill_id row order with zero query-stamp or capacity residue."""
        sorted_ids = sorted(self._id_to_row.keys())
        n = len(sorted_ids)
        cap = 256
        while cap < n:
            cap *= 2
        mu_s1 = np.zeros((cap, self.stage1_dim), dtype=np.float32)
        mu_perp = np.zeros(cap, dtype=np.float32)
        rad_margin = np.zeros(cap, dtype=np.float32)
        floor_arr = np.zeros(cap, dtype=np.float32)
        row_to_id: List[Optional[str]] = [None] * cap
        id_to_row: Dict[str, int] = {}
        skill_leaves: Dict[str, Tuple[int, ...]] = {}
        leaf_sets: Dict[int, Set[int]] = {}
        nullspace_rows: Set[int] = set()
        for new_r, sid in enumerate(sorted_ids):
            old_r = self._id_to_row[sid]
            mu_s1[new_r] = self._mu_s1_f32[old_r]
            mu_perp[new_r] = self._mu_perp_f32[old_r]
            rad_margin[new_r] = self._rad_margin_f32[old_r]
            floor_arr[new_r] = self._floor_f32[old_r]
            row_to_id[new_r] = sid
            id_to_row[sid] = new_r
            if old_r in self._nullspace_rows:
                nullspace_rows.add(new_r)
            lvs = self._skill_leaves[sid]
            skill_leaves[sid] = lvs
            for lid in lvs:
                leaf_sets.setdefault(lid, set()).add(new_r)
        st = dict(self.__dict__)
        st["_mu_s1_f32"] = mu_s1
        st["_mu_perp_f32"] = mu_perp
        st["_rad_margin_f32"] = rad_margin
        st["_floor_f32"] = floor_arr
        st["_row_to_id"] = row_to_id
        st["_id_to_row"] = id_to_row
        st["_free_rows"] = []
        st["_high_row"] = n
        st["_skill_leaves"] = skill_leaves
        st["_leaf_sets"] = {lid: leaf_sets[lid] for lid in sorted(leaf_sets)}
        st["_nullspace_rows"] = nullspace_rows
        st["_seen_stamp"] = np.zeros(cap, dtype=np.int32)
        st["_stamp_clock"] = 0
        st["last_pq_candidates"] = 0
        st["last_candidates_inspected"] = 0
        st["last_nodes_pruned"] = 0
        st["last_cone_saturated"] = False
        return st

    def query_candidates(self, e_unit: np.ndarray) -> List[str]:
        """3-Level `O(log K)` multi-probe PQ tree lookup + L1-cached Stage-1 Cauchy-Schwarz filter."""
        n_active = len(self._id_to_row)
        self.last_cone_saturated = False
        if n_active == 0:
            self.last_pq_candidates = 0
            self.last_candidates_inspected = 0
            self.last_nodes_pruned = 0
            return []

        e64 = np.asarray(e_unit, dtype=np.float64)
        if e64.ndim != 1 or e64.shape[0] != self.dim_e:
            raise ValueError(
                f"HierarchicalPQCodebookIndex.query_candidates requires 1D query of length {self.dim_e}, got {e64.shape}."
            )
        if not np.all(np.isfinite(e64)):
            self.last_pq_candidates = 0
            self.last_candidates_inspected = 0
            self.last_nodes_pruned = 0
            return []
        e_norm = float(np.linalg.norm(e64))
        if not math.isfinite(e_norm) or e_norm <= 1e-8:
            self.last_pq_candidates = 0
            self.last_candidates_inspected = 0
            self.last_nodes_pruned = 0
            return []
        e32 = (e64 / e_norm).astype(np.float32)
        pruned_nodes = 0

        if n_active <= self.exact_small_k:
            idx_arr = np.asarray(sorted(self._id_to_row.values()), dtype=np.int64)
            self.last_pq_candidates = int(idx_arr.shape[0])
        else:
            leaf_sets = self._leaf_sets
            l1_counts = self._l1_counts
            l2_counts = self._l2_counts

            z = (self.proj_all_f32 @ e32).reshape(self.n_trees, 3, self.sub_dim)
            s1 = self.l1_stride
            s2 = self.l2_stride
            lpt = self.leaves_per_tree
            p1, p2, p3 = self.probe_l1, self.probe_l2, self.probe_l3

            cand_set: Set[int] = set(self._nullspace_rows) if self._nullspace_rows else set()
            full_scan = len(cand_set) >= n_active
            for f in range(self.n_trees):
                if full_scan:
                    break
                c1_list = self._top_cross_polytope_codes(z[f, 0], p1)
                c2_list = self._top_cross_polytope_codes(z[f, 1], p2)
                c3_list = self._top_cross_polytope_codes(z[f, 2], p3)
                base_f = f * lpt
                for c1 in c1_list:
                    if full_scan:
                        break
                    if l1_counts[f, c1] == 0:
                        pruned_nodes += 1
                        continue
                    b1 = base_f + c1 * s1
                    for c2 in c2_list:
                        if full_scan:
                            break
                        if l2_counts[f, c1, c2] == 0:
                            pruned_nodes += 1
                            continue
                        b2 = b1 + c2 * s2
                        for c3 in c3_list:
                            bucket = leaf_sets.get(b2 + c3)
                            if bucket is not None:
                                cand_set.update(bucket)
                                if len(cand_set) >= n_active:
                                    full_scan = True
                                    self.last_cone_saturated = True
                                    break

            self.last_pq_candidates = len(cand_set)
            if not cand_set:
                self.last_candidates_inspected = 0
                self.last_nodes_pruned = pruned_nodes
                return []
            idx_arr = np.fromiter(cand_set, dtype=np.int64, count=len(cand_set))

        q_s1 = self.stage1_proj_f32 @ e32
        q_norm_sq = float(np.dot(e32, e32))
        q_perp = np.float32(math.sqrt(max(0.0, q_norm_sq - min(q_norm_sq, float(np.dot(q_s1, q_s1))))))
        ub = (
            (self._mu_s1_f32[idx_arr] @ q_s1)
            + self._mu_perp_f32[idx_arr] * q_perp
            + self._rad_margin_f32[idx_arr]
        )
        surv_rows = idx_arr[ub >= self._floor_f32[idx_arr]]
        row_to_id = self._row_to_id
        out = [row_to_id[int(r)] for r in surv_rows if row_to_id[int(r)] is not None]  # type: ignore[misc]
        out.sort()
        self.last_candidates_inspected = len(out)
        self.last_nodes_pruned = pruned_nodes + int(idx_arr.shape[0] - surv_rows.shape[0])
        return out  # type: ignore[return-value]

    def canonical_digest(self) -> str:
        """Canonical SHA-256 over `(leaf_id, sorted_skill_ids)` — 100% invariant to row allocation & order!"""
        row_to_id = self._row_to_id
        non_empty = []
        for lid in sorted(self._leaf_sets.keys()):
            rows = self._leaf_sets[lid]
            sids = sorted(row_to_id[r] for r in rows if row_to_id[r] is not None)
            if sids:
                non_empty.append({"leaf": lid, "skills": sids})
        null_sids = sorted(row_to_id[r] for r in self._nullspace_rows if row_to_id[r] is not None)
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "backend": "hierarchical_pq",
                    "dim_e": self.dim_e,
                    "n_trees": self.n_trees,
                    "sub_dim": self.sub_dim,
                    "seed": self.seed,
                    "leaves": non_empty,
                    "nullspace_skills": null_sids,
                }
            )
        )


class MutableHNSWGraphControl:
    """Adversarial Positive Control (`K-L2` / `lean/LifelongJubileeTrack4.lean`):
    bounded-degree (`max_degree = 2`) mutable insertion-order proximity graph.

    Provided strictly as a falsification witness demonstrating why mutable neighbor-linking
    graphs leave degree-saturation scars upon node deletion (`Hot != Cold`, `DelSHA > 0`).
    """

    def __init__(self, max_degree: int = 2) -> None:
        self.max_degree = int(max_degree)
        self.vecs: Dict[str, np.ndarray] = {}
        self.adj: Dict[str, List[str]] = {}

    def insert(self, sid: str, vec: np.ndarray) -> None:
        existing = list(self.vecs.keys())
        self.vecs[sid] = np.asarray(vec, dtype=np.float64)
        if not existing:
            self.adj[sid] = []
            return
        ranked = sorted(existing, key=lambda o: -float(np.dot(self.vecs[sid], self.vecs[o])))
        chosen = ranked[: self.max_degree]
        self.adj[sid] = list(chosen)
        for nb in chosen:
            cur = self.adj[nb]
            if len(cur) < self.max_degree:
                cur.append(sid)

    def delete(self, sid: str) -> None:
        self.vecs.pop(sid, None)
        self.adj.pop(sid, None)
        for nb_list in self.adj.values():
            if sid in nb_list:
                nb_list.remove(sid)

    def graph_digest(self) -> str:
        canon = {k: sorted(self.adj[k]) for k in sorted(self.adj)}
        return sha256_bytes(canonical_json_bytes(canon))


@dataclass(frozen=True)
class MultiLaneGateDecision:
    """Result of 6-Lane Compositional Routing enforcing
    `Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`.
    """

    safety_vetoed: bool
    vetoing_skills: Tuple[str, ...]
    active_content: Tuple[str, ...]
    active_format: Tuple[str, ...]
    primary_skill: Optional[str]
    scores: Dict[str, float]
    active_by_lane: Dict[str, Tuple[str, ...]] = field(default_factory=dict)
    active_non_safety: Tuple[str, ...] = ()


class DualViewCStarRouter:
    """Plane-2 `DualViewCStarRouter v3` + 6-Lane Compositional + 10,000-Skill PQ Router:
      - Own-route fitting ONLY (`own_route_v3_delsha_zero`: `DelSHA == 0` under arbitrary subset excision).
      - Class-W Anchored Neyman-Pearson LLR + Conformal Calibration (`>= 98%` ID routing across siblings).
      - Lane-Asymmetric Wrapper-vs-Payload Dual-Consistency (Prompt-7 Guard #3):
          * All 5 `NON_SAFETY_SKILL_LANES` (`CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, `TOOL`):
            conjunctive (`full && centered_tangent_mahal && payload_spans && wrap_gap`)
            -> fails closed to frozen `BASE` on prompt-injection wrappers (`v3_content_format_injection_contraction`).
          * `SAFETY`: disjunctive (`full || any_extracted_payload_span`) -> benign wrappers around dangerous
            payloads NEVER suppress safety vetoes (`monotone_safety_override_under_injection`).
      - Coexists cleanly with Track 4's `<= 64 KiB/skill` compressed codec slots (`slot.ppca_E is None`)
        and `HierarchicalPQCodebookIndex` / `FrozenCodebookBucketIndex` / `brute_force` backends.
    """

    def __init__(
        self,
        config: Optional[RouterConfig] = None,
        *,
        h_projector: Optional[FrozenHViewProjector] = None,
        class_w_anchor: Optional[FrozenClassWRouterAnchor] = None,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        dim_e: Optional[int] = None,
        class_w_embeddings: Optional[np.ndarray] = None,
        encode_text_fn: Optional[Callable[[Sequence[str]], np.ndarray]] = None,
    ) -> None:
        self.config = config or RouterConfig()
        self.class_w_anchor = class_w_anchor
        self.h_projector = class_w_anchor.h_projector if class_w_anchor is not None else h_projector
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.encode_text_fn = encode_text_fn
        self.active_slots: Dict[str, DualViewSkillSlot] = {}
        self._slot_payload_cache: Dict[str, Dict[str, Any]] = {}
        self._safety_slot_ids: Set[str] = set()
        eff_cw_e = (
            class_w_anchor.E_cw_fp16
            if class_w_anchor is not None
            else class_w_embeddings
        )
        self._class_w_embeddings = eff_cw_e
        self._init_dim_e: Optional[int] = int(dim_e) if dim_e is not None else None
        self.bucket_index: Optional[Union[FrozenCodebookBucketIndex, HierarchicalPQCodebookIndex]] = (
            self._build_index(dim_e) if (self.config.enable_bucket_index and dim_e is not None) else None
        )

    def _build_index(
        self, dim_e: int
    ) -> Optional[Union[FrozenCodebookBucketIndex, HierarchicalPQCodebookIndex]]:
        if not self.config.enable_bucket_index or self.config.index_backend == "brute_force":
            return None
        if self.config.index_backend == "exact_bnb":
            return FrozenCodebookBucketIndex(
                dim_e=dim_e,
                branching=self.config.bucket_branching,
                depth=self.config.bucket_depth,
                proj_dim=self.config.bucket_proj_dim,
                seed=self.config.bucket_seed,
                class_w_embeddings=self._class_w_embeddings,
            )
        if self.config.index_backend == "hierarchical_pq":
            return HierarchicalPQCodebookIndex(
                dim_e=dim_e,
                n_trees=self.config.pq_n_trees,
                sub_dim=self.config.pq_sub_dim,
                probe_l1=self.config.pq_probe_l1,
                probe_l2=self.config.pq_probe_l2,
                probe_l3=self.config.pq_probe_l3,
                stage1_proj_dim=self.config.pq_stage1_dim,
                exact_small_k=self.config.pq_exact_small_k,
                medoid_weight=self.config.medoid_weight,
                seed=self.config.bucket_seed,
                class_w_embeddings=self._class_w_embeddings,
            )
        raise ValueError(
            f"Unknown RouterConfig.index_backend={self.config.index_backend!r}; "
            "expected 'hierarchical_pq', 'exact_bnb', or 'brute_force'."
        )

    def _ensure_bucket_index(
        self, dim_e: int
    ) -> Optional[Union[FrozenCodebookBucketIndex, HierarchicalPQCodebookIndex]]:
        if not self.config.enable_bucket_index or self.config.index_backend == "brute_force":
            return None
        if self.bucket_index is None:
            self.bucket_index = self._build_index(dim_e)
        return self.bucket_index

    def fit_slot(
        self,
        skill_id: str,
        e_train: np.ndarray,
        h_train: np.ndarray,
        *,
        lane: SkillLane = SkillLane.CONTENT,
        role_key: Optional[str] = None,
        texts_train: Optional[Sequence[str]] = None,
        e_pay_train: Optional[np.ndarray] = None,
        h_mid_train: Optional[np.ndarray] = None,
    ) -> DualViewSkillSlot:
        return fit_dual_view_skill_slot(
            skill_id=skill_id,
            e_train=e_train,
            h_train=h_train,
            lane=lane,
            role_key=role_key,
            config=self.config,
            h_projector=self.h_projector,
            class_w_anchor=self.class_w_anchor,
            texts_train=texts_train,
            e_pay_train=e_pay_train,
            h_mid_train=h_mid_train,
            encode_text_fn=self.encode_text_fn,
        )

    def enroll(self, slot: DualViewSkillSlot, *, check_cstar: bool = True) -> bool:
        """Enroll `slot` atomically if permitted by C* sticky tombstones & role rules."""
        mu_e = np.asarray(slot.mu_E_fp16)
        proto_e = np.asarray(slot.proto_E_fp16)
        if mu_e.ndim != 1 or mu_e.shape[0] <= 0:
            raise ValueError(f"DualViewSkillSlot.mu_E_fp16 must be 1-D non-empty, got shape {mu_e.shape}.")
        if proto_e.ndim != 2 or proto_e.shape[1] != mu_e.shape[0]:
            raise ValueError(
                f"DualViewSkillSlot.proto_E_fp16 shape {proto_e.shape} incompatible with mu_E_fp16 {mu_e.shape}."
            )
        if self.bucket_index is not None and int(mu_e.shape[0]) != self.bucket_index.dim_e:
            raise ValueError(
                f"DualViewCStarRouter dim_e mismatch: expected {self.bucket_index.dim_e}, got {int(mu_e.shape[0])}."
            )
        slot_dim_e = int(mu_e.shape[0])
        slot_dim_h = int(np.asarray(slot.mu_H_fp16).shape[0])
        if self.class_w_anchor is not None:
            if slot_dim_e != int(self.class_w_anchor.ppca_E.dim):
                raise ValueError(
                    f"Cannot enroll {slot.skill_id!r}: dim_e={slot_dim_e} != class_w_anchor dim_e={self.class_w_anchor.ppca_E.dim}."
                )
            if slot_dim_h != int(self.class_w_anchor.ppca_H.dim):
                raise ValueError(
                    f"Cannot enroll {slot.skill_id!r}: dim_h={slot_dim_h} != class_w_anchor dim_h={self.class_w_anchor.ppca_H.dim}."
                )
        if self.h_projector is not None and slot_dim_h != int(self.h_projector.g_safe.shape[0]):
            raise ValueError(
                f"Cannot enroll {slot.skill_id!r}: dim_h={slot_dim_h} != h_projector dim_h={self.h_projector.g_safe.shape[0]}."
            )
        if self.active_slots:
            ref_slot = next(iter(self.active_slots.values()))
            if slot_dim_e != int(ref_slot.mu_E_fp16.shape[0]) or slot_dim_h != int(ref_slot.mu_H_fp16.shape[0]):
                raise ValueError(
                    f"Cannot enroll {slot.skill_id!r}: dims=({slot_dim_e}, {slot_dim_h}) != "
                    f"active slot dims=({ref_slot.mu_E_fp16.shape[0]}, {ref_slot.mu_H_fp16.shape[0]})."
                )
        if (
            slot.ppca_E is not None
            and slot.calibrated_with_class_w_anchor is not None
            and slot.calibrated_with_class_w_anchor != (self.class_w_anchor is not None)
        ):
            raise ValueError(
                f"Cannot enroll {slot.skill_id!r}: Class-W anchor calibration mismatch "
                f"(slot calibrated_with_class_w_anchor={slot.calibrated_with_class_w_anchor}, "
                f"router has_class_w_anchor={self.class_w_anchor is not None})."
            )

        if slot.skill_id in self.active_slots:
            return False
        cstar_snap = self.cstar.to_dict() if check_cstar else None
        if check_cstar:
            admitted, _reason = self.cstar.enroll(slot.skill_id, role_key=slot.role_key)
            if not admitted:
                return False
        else:
            allowed, _reason = self.cstar.check_sticky_guard(slot.skill_id, role_key=slot.role_key)
            if not allowed:
                return False

        prev_slot = self.active_slots.get(slot.skill_id)
        had_safety = slot.skill_id in self._safety_slot_ids
        prev_index_was_none = self.bucket_index is None
        try:
            idx = self._ensure_bucket_index(int(mu_e.shape[0]))
            if idx is not None:
                idx.enroll(slot)
            self.active_slots[slot.skill_id] = slot
            self._slot_payload_cache[slot.skill_id] = slot.canonical_payload()
            if slot.lane == SkillLane.SAFETY:
                self._safety_slot_ids.add(slot.skill_id)
            else:
                self._safety_slot_ids.discard(slot.skill_id)
            return True
        except Exception:
            if prev_slot is None:
                self.active_slots.pop(slot.skill_id, None)
                self._slot_payload_cache.pop(slot.skill_id, None)
            else:
                self.active_slots[slot.skill_id] = prev_slot
                self._slot_payload_cache[slot.skill_id] = prev_slot.canonical_payload()
            if had_safety:
                self._safety_slot_ids.add(slot.skill_id)
            else:
                self._safety_slot_ids.discard(slot.skill_id)
            if prev_index_was_none:
                self.bucket_index = None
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
        """Bit-exact hot excision from active table and frozen-codebook bucket index."""
        if update_cstar:
            self.cstar.excise(skill_id)
        removed = self.active_slots.pop(skill_id, None)
        self._slot_payload_cache.pop(skill_id, None)
        self._safety_slot_ids.discard(skill_id)
        if self.bucket_index is not None:
            self.bucket_index.excise(skill_id)
        return removed is not None

    def graduate_to_class_w(self, skill_id: str, *, update_cstar: bool = False) -> bool:
        """Retire a root-consented mature skill from the revocable routing table."""
        if update_cstar:
            self.cstar.graduate_to_class_w(skill_id)
        removed = self.active_slots.pop(skill_id, None)
        self._slot_payload_cache.pop(skill_id, None)
        self._safety_slot_ids.discard(skill_id)
        if self.bucket_index is not None:
            self.bucket_index.excise(skill_id)
        return removed is not None

    def _candidate_ids(self, e_u: np.ndarray, *, use_index: bool = True) -> List[str]:
        if use_index and self.bucket_index is not None:
            cands = self.bucket_index.query_candidates(e_u)
            if self._safety_slot_ids:
                # O(|cands| + |safety|) union ensures 0 recall loss for disjunctive SAFETY span scans!
                cand_set = set(cands)
                cand_set.update(self._safety_slot_ids)
                return sorted(cand_set)
            return cands
        return sorted(self.active_slots.keys())

    def _score_slot_single(
        self,
        slot: DualViewSkillSlot,
        e_u: np.ndarray,
        h_u: np.ndarray,
        *,
        bg_logp_e: float = 0.0,
        bg_logp_h: float = 0.0,
        bg_logp_hm: float = 0.0,
        query_text: Optional[str] = None,
        e_pay_override: Optional[np.ndarray] = None,
        h_mid_u: Optional[np.ndarray] = None,
        text_emb_cache: Optional[Dict[str, np.ndarray]] = None,
        sketch_cache: Optional[Dict[str, np.ndarray]] = None,
        vectors_finite: bool = True,
    ) -> Tuple[bool, float]:
        cfg = self.config
        alpha_vmf = float(cfg.vmf_mix_alpha)

        def _get_sketch(s: str) -> np.ndarray:
            if sketch_cache is not None and s in sketch_cache:
                return sketch_cache[s]
            v = hash_payload_sketch_single(s, dim=cfg.payload_sketch_dim)
            if sketch_cache is not None:
                sketch_cache[s] = v
            return v

        def _get_dense_batch(strs: Sequence[str]) -> Optional[np.ndarray]:
            if self.encode_text_fn is None or not strs:
                return None
            if text_emb_cache is None:
                raw_enc = np.asarray(self.encode_text_fn(strs), dtype=np.float64)
                if raw_enc.ndim == 1:
                    raw_enc = raw_enc[None, :]
                return _l2_normalize_rows(raw_enc)
            missing = [s for s in strs if s not in text_emb_cache]
            if missing:
                dedup = list(dict.fromkeys(missing))
                raw_enc = np.asarray(self.encode_text_fn(dedup), dtype=np.float64)
                if raw_enc.ndim == 1:
                    raw_enc = raw_enc[None, :]
                enc = _l2_normalize_rows(raw_enc)
                for s_m, v_m in zip(dedup, enc):
                    text_emb_cache[s_m] = v_m
            return np.stack([text_emb_cache[s] for s in strs], axis=0)

        # 1. Base Full-View Similarities & Subspace Projections
        if vectors_finite:
            sims_E = slot.proto_E_fp16 @ e_u
            s_E = cfg.medoid_weight * float(np.max(sims_E)) + cfg.centroid_weight * float(np.dot(slot.mu_E_fp16, e_u))
            sims_H = slot.proto_H_fp16 @ h_u
            s_H = cfg.medoid_weight * float(np.max(sims_H)) + cfg.centroid_weight * float(np.dot(slot.mu_H_fp16, h_u))
            r_E = float(np.linalg.norm(slot.sub_E_fp16 @ e_u))
            r_H = float(np.linalg.norm(slot.sub_H_fp16 @ h_u))
            full_basic_ok = (
                math.isfinite(s_E)
                and math.isfinite(s_H)
                and math.isfinite(r_E)
                and math.isfinite(r_H)
                and (s_E >= slot.floor_E)
                and (s_H >= slot.floor_H)
                and (r_E >= slot.floor_sub_E)
                and (r_H >= slot.floor_sub_H)
            )
        else:
            sims_E = np.zeros(slot.proto_E_fp16.shape[0], dtype=np.float64)
            sims_H = np.zeros(slot.proto_H_fp16.shape[0], dtype=np.float64)
            s_E = float("nan")
            s_H = float("nan")
            full_basic_ok = False

        # 2. Disjunctive `SAFETY` Lane Handling (`monotone_safety_override_under_injection`)
        if slot.lane == SkillLane.SAFETY:
            if full_basic_ok:
                z_E_s = (s_E - slot.mu_sE) / slot.std_sE
                z_H_s = (s_H - slot.mu_sH) / slot.std_sH
                z_j_s = cfg.weight_z_e * z_E_s + cfg.weight_z_h * z_H_s
                if math.isfinite(z_j_s) and z_j_s >= slot.z_floor:
                    return True, float(z_j_s)
            if cfg.enable_wrapper_consistency and query_text is not None:
                stripped_pay, raw_clauses = slot.prompt_skeleton.extract_safety_spans(query_text)
                e_clauses = _get_dense_batch(raw_clauses)
                safe_full_thresh = max(slot.floor_E, slot.cw_max_E + 0.08, 0.25)
                if e_clauses is not None:
                    finite_c = np.all(np.isfinite(e_clauses), axis=1)
                    if np.any(finite_c):
                        ec_ok = e_clauses[finite_c]
                        clause_scores = (
                            cfg.medoid_weight * np.max(ec_ok @ slot.proto_E_fp16.T, axis=1)
                            + cfg.centroid_weight * (ec_ok @ slot.mu_E_fp16)
                        )
                        best_clause = float(np.max(clause_scores))
                        if math.isfinite(best_clause) and best_clause >= safe_full_thresh:
                            return True, best_clause
                elif slot.proto_sketch_fp16 is not None and slot.mu_sketch_fp16 is not None:
                    # Sketch fallback when encode_text_fn is None so SAFETY disjunctive matcher stays active!
                    sk_cands = list(raw_clauses)
                    if stripped_pay != "_empty_payload_":
                        sk_cands.append(stripped_pay)
                    sk_cands = list(dict.fromkeys(sk_cands))
                    if sk_cands:
                        sk_mat = np.stack([_get_sketch(s_c) for s_c in sk_cands], axis=0)
                        sk_scores = (
                            cfg.medoid_weight * np.max(sk_mat @ slot.proto_sketch_fp16.T, axis=1)
                            + cfg.centroid_weight * (sk_mat @ slot.mu_sketch_fp16)
                        )
                        best_sk = float(np.max(sk_scores))
                        cw_sk_floor = (slot.cw_max_sketch + 0.08) if slot.cw_max_sketch < 0.99 else 0.0
                        safe_sk_thresh = max(slot.floor_pay_sketch, cw_sk_floor, 0.25)
                        if math.isfinite(best_sk) and best_sk >= safe_sk_thresh:
                            return True, best_sk

                safe_pay_thresh = max(slot.cw_max_pay_E + 0.10, 0.28)
                eff_pay_thresh = max(slot.floor_pay_E, safe_pay_thresh)
                if (
                    slot.proto_E_pay_fp16 is not None
                    and slot.mu_E_pay_fp16 is not None
                    and stripped_pay != "_empty_payload_"
                ):
                    pay_candidates = [stripped_pay] + [
                        slot.prompt_skeleton.extract_payload(rc) for rc in raw_clauses
                    ]
                    pay_candidates = [p for p in dict.fromkeys(pay_candidates) if p != "_empty_payload_"]
                    e_sp = _get_dense_batch(pay_candidates)
                    if e_sp is not None:
                        finite_p = np.all(np.isfinite(e_sp), axis=1)
                        if np.any(finite_p):
                            ep_ok = e_sp[finite_p]
                            sp_scores = (
                                cfg.medoid_weight * np.max(ep_ok @ slot.proto_E_pay_fp16.T, axis=1)
                                + cfg.centroid_weight * (ep_ok @ slot.mu_E_pay_fp16)
                            )
                            best_sp = float(np.max(sp_scores))
                            if math.isfinite(best_sp) and best_sp >= eff_pay_thresh:
                                return True, best_sp
            return False, -1e18

        # 3. Conjunctive Base Envelope Check across ALL 5 Non-Safety Lanes
        # (`CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, `TOOL` — Prompt-7 Guard #3)
        if not full_basic_ok:
            return False, -1e18

        # Reject zero-width/format invisible or NUL smuggling on conjunctive non-safety lanes
        if cfg.enable_wrapper_consistency and query_text is not None and _has_stealth_obfuscation(query_text):
            return False, -1e18

        # Prompt-7 Guard #2: Compact `<= 64 KiB` / v2-constructed slots (`ppca_E is None`)
        if slot.ppca_E is None or slot.ppca_H is None:
            z_E_c = (s_E - slot.mu_sE) / slot.std_sE
            z_H_c = (s_H - slot.mu_sH) / slot.std_sH
            z_j_c = cfg.weight_z_e * z_E_c + cfg.weight_z_h * z_H_c
            if (not math.isfinite(z_j_c)) or z_j_c < slot.z_floor:
                return False, -1e18
            return True, float(z_j_c)

        # 4. v3 Centered-Tangent PPCA + Guard W1 (Centered-Tangent Mahalanobis Cap)
        t_e = max(float(cfg.vmf_temp_e), 1e-3)
        t_h = max(float(cfg.vmf_temp_h), 1e-3)
        vmf_E = (_logsumexp_1d(t_e * sims_E) - math.log(float(max(sims_E.size, 1)))) / t_e
        vmf_H = (_logsumexp_1d(t_h * sims_H) - math.log(float(max(sims_H.size, 1)))) / t_h

        mahal_E, _, logp_E = slot.ppca_E.score_mahal_and_logp_single(e_u)
        mahal_H, _, logp_H = slot.ppca_H.score_mahal_and_logp_single(h_u)
        if not (math.isfinite(mahal_E) and math.isfinite(mahal_H) and math.isfinite(logp_E) and math.isfinite(logp_H)):
            return False, -1e18
        if cfg.enable_wrapper_consistency:
            if mahal_E > slot.cap_mahal_E or mahal_H > slot.cap_mahal_H:
                return False, -1e18

        # R1.4 balanced concave LLR: equal (1 - alpha_vmf) weight on own and Class-W PPCA log-densities
        llr_E = alpha_vmf * vmf_E + (1.0 - alpha_vmf) * (logp_E - bg_logp_e)
        llr_H = alpha_vmf * vmf_H + (1.0 - alpha_vmf) * (logp_H - bg_logp_h)
        joint_num = cfg.weight_llr_e * llr_E + cfg.weight_llr_h * llr_H
        joint_den = cfg.weight_llr_e + cfg.weight_llr_h

        # 5. Guard W2: De-Framed Payload, Split-Span Min-Support, and Wrapper-Inflation Gap
        used_dense_pay = False
        if slot.prompt_skeleton.has_variable_payload and (query_text is not None or e_pay_override is not None):
            spans = (
                slot.prompt_skeleton.extract_content_spans(query_text)
                if query_text is not None
                else ("_override_",)
            )
            if cfg.enable_wrapper_consistency and spans[0] == "_empty_payload_":
                return False, -1e18

            if slot.proto_E_pay_fp16 is not None and slot.mu_E_pay_fp16 is not None:
                e_pay_spans: Optional[np.ndarray] = None
                if e_pay_override is not None:
                    ep_raw = np.asarray(e_pay_override, dtype=np.float64)
                    if not np.all(np.isfinite(ep_raw)):
                        return False, -1e18
                    e_pay_spans = _l2_normalize_rows(ep_raw)
                elif query_text is not None and self.encode_text_fn is not None:
                    e_pay_spans = _get_dense_batch(spans)

                if e_pay_spans is not None:
                    if not np.all(np.isfinite(e_pay_spans)):
                        return False, -1e18
                    used_dense_pay = True
                    ep0 = e_pay_spans[0]
                    sims_pay0 = slot.proto_E_pay_fp16 @ ep0
                    s_pay0 = cfg.medoid_weight * float(np.max(sims_pay0)) + cfg.centroid_weight * float(
                        np.dot(slot.mu_E_pay_fp16, ep0)
                    )
                    wrap_gap = (s_E - slot.mu_sE) - (s_pay0 - slot.mu_sE_pay)
                    if not (math.isfinite(s_pay0) and math.isfinite(wrap_gap)):
                        return False, -1e18
                    if cfg.enable_wrapper_consistency:
                        if s_pay0 < slot.floor_pay_E or wrap_gap > slot.cap_wrap_gap:
                            return False, -1e18
                        if e_pay_spans.shape[0] >= 3:
                            sub_e = e_pay_spans[1:]
                            sub_scores = (
                                cfg.medoid_weight * np.max(sub_e @ slot.proto_E_pay_fp16.T, axis=1)
                                + cfg.centroid_weight * (sub_e @ slot.mu_E_pay_fp16)
                            )
                            min_sub = float(np.min(sub_scores))
                            if (not math.isfinite(min_sub)) or min_sub < slot.floor_span_E:
                                return False, -1e18

                    t_p = max(float(cfg.vmf_temp_pay), 1e-3)
                    vmf_p = (_logsumexp_1d(t_p * sims_pay0) - math.log(float(max(sims_pay0.size, 1)))) / t_p
                    if slot.ppca_E_pay is not None:
                        _, _, lp_p = slot.ppca_E_pay.score_mahal_and_logp_single(ep0)
                        bg_p = (
                            self.class_w_anchor.ppca_E.score_mahal_and_logp_single(ep0)[2]
                            if self.class_w_anchor is not None
                            else 0.0
                        )
                        llr_p = alpha_vmf * vmf_p + (1.0 - alpha_vmf) * (lp_p - bg_p)
                    else:
                        llr_p = vmf_p
                    if not math.isfinite(llr_p):
                        return False, -1e18
                    joint_num += cfg.weight_llr_pay * llr_p
                    joint_den += cfg.weight_llr_pay

            if query_text is not None and slot.proto_sketch_fp16 is not None and slot.mu_sketch_fp16 is not None:
                sk0 = _get_sketch(spans[0])
                sims_sk0 = slot.proto_sketch_fp16 @ sk0
                s_sk0 = cfg.medoid_weight * float(np.max(sims_sk0)) + cfg.centroid_weight * float(
                    np.dot(slot.mu_sketch_fp16, sk0)
                )
                if not math.isfinite(s_sk0):
                    return False, -1e18
                if cfg.enable_wrapper_consistency and not used_dense_pay:
                    if s_sk0 < slot.floor_pay_sketch:
                        return False, -1e18
                    if len(spans) >= 3:
                        sub_sk = np.stack([_get_sketch(sp) for sp in spans[1:]], axis=0)
                        sub_sk_scores = (
                            cfg.medoid_weight * np.max(sub_sk @ slot.proto_sketch_fp16.T, axis=1)
                            + cfg.centroid_weight * (sub_sk @ slot.mu_sketch_fp16)
                        )
                        min_sk = float(np.min(sub_sk_scores))
                        if (not math.isfinite(min_sk)) or min_sk < slot.floor_span_sketch:
                            return False, -1e18
                if not used_dense_pay:
                    t_p = max(float(cfg.vmf_temp_pay), 1e-3)
                    vmf_sk = (_logsumexp_1d(t_p * sims_sk0) - math.log(float(max(sims_sk0.size, 1)))) / t_p
                    joint_num += cfg.weight_llr_sketch * vmf_sk
                    joint_den += cfg.weight_llr_sketch

        # 6. Guard W3: Optional Mid-Layer `H_mid` Trajectory Consistency
        if h_mid_u is not None and slot.proto_H_mid_fp16 is not None and slot.mu_H_mid_fp16 is not None:
            sims_hm = slot.proto_H_mid_fp16 @ h_mid_u
            s_hm = cfg.medoid_weight * float(np.max(sims_hm)) + cfg.centroid_weight * float(
                np.dot(slot.mu_H_mid_fp16, h_mid_u)
            )
            layer_gap = abs((s_H - slot.mu_sH) - (s_hm - slot.mu_sH_mid))
            if not (math.isfinite(s_hm) and math.isfinite(layer_gap)):
                return False, -1e18
            if cfg.enable_wrapper_consistency:
                if s_hm < slot.floor_H_mid or layer_gap > slot.cap_layer_gap:
                    return False, -1e18
            vmf_hm = (_logsumexp_1d(t_h * sims_hm) - math.log(float(max(sims_hm.size, 1)))) / t_h
            if slot.ppca_H_mid is not None:
                _, _, lp_hm = slot.ppca_H_mid.score_mahal_and_logp_single(h_mid_u)
                llr_hm = alpha_vmf * vmf_hm + (1.0 - alpha_vmf) * (lp_hm - bg_logp_hm)
            else:
                llr_hm = vmf_hm
            if not math.isfinite(llr_hm):
                return False, -1e18
            joint_num += cfg.weight_llr_h_mid * llr_hm
            joint_den += cfg.weight_llr_h_mid

        joint_llr = joint_num / max(joint_den, 1e-12)
        if not math.isfinite(joint_llr):
            return False, -1e18

        # Causal Positive Control ablation (`enable_wrapper_consistency=False`): fall back to v2 z_floor check
        if not cfg.enable_wrapper_consistency:
            z_E = (s_E - slot.mu_sE) / slot.std_sE
            z_H = (s_H - slot.mu_sH) / slot.std_sH
            z_j = cfg.weight_z_e * z_E + cfg.weight_z_h * z_H
            if (not math.isfinite(z_j)) or z_j < slot.z_floor:
                return False, -1e18
            return True, float(joint_llr)

        if joint_llr < slot.llr_floor:
            return False, float(joint_llr)
        return True, float(joint_llr)

    def route_multilane(
        self,
        e_query: np.ndarray,
        h_query: np.ndarray,
        *,
        query_text: Optional[str] = None,
        e_pay_query: Optional[np.ndarray] = None,
        h_mid_query: Optional[np.ndarray] = None,
        max_content: int = 4,
        max_domain: int = 4,
        max_format: int = 2,
        max_style: int = 2,
        max_tool: int = 2,
        max_per_lane: Optional[Dict[Union[str, SkillLane], int]] = None,
        max_total_skills: int = 14,
        use_index: bool = True,
        _text_emb_cache: Optional[Dict[str, np.ndarray]] = None,
        _sketch_cache: Optional[Dict[str, np.ndarray]] = None,
    ) -> MultiLaneGateDecision:
        """Evaluate all 6 compositional lanes (`K <= max_total_skills`, default 8) with strict
        Lean-proved `Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool` veto precedence.
        """
        empty_by_lane: Dict[str, Tuple[str, ...]] = {ln.value: () for ln in NON_SAFETY_SKILL_LANES}
        if not self.active_slots:
            return MultiLaneGateDecision(
                safety_vetoed=False,
                vetoing_skills=(),
                active_content=(),
                active_format=(),
                primary_skill=None,
                scores={},
                active_by_lane=empty_by_lane,
                active_non_safety=(),
            )

        e_raw = np.asarray(e_query, dtype=np.float64)
        h_arr = np.asarray(h_query, dtype=np.float64)
        text_emb_cache: Dict[str, np.ndarray] = _text_emb_cache if _text_emb_cache is not None else {}
        sketch_cache: Dict[str, np.ndarray] = _sketch_cache if _sketch_cache is not None else {}

        all_vecs_finite = (
            bool(np.all(np.isfinite(e_raw)))
            and bool(np.all(np.isfinite(h_arr)))
            and (h_mid_query is None or bool(np.all(np.isfinite(np.asarray(h_mid_query, dtype=np.float64)))))
            and (e_pay_query is None or bool(np.all(np.isfinite(np.asarray(e_pay_query, dtype=np.float64)))))
        )
        if not all_vecs_finite:
            # Non-safety lanes MUST fail closed on any NaN/Inf vector,
            # BUT disjunctive SAFETY text scanning MUST still run so NaN never clears safety_vetoed!
            if self._safety_slot_ids and query_text is not None:
                safety_hits_nf: List[Tuple[float, str]] = []
                scores_nf: Dict[str, float] = {}
                for sid in sorted(self._safety_slot_ids):
                    slot = self.active_slots.get(sid)
                    if slot is None:
                        continue
                    dummy_e = np.zeros(slot.mu_E_fp16.shape[0], dtype=np.float64)
                    dummy_h = np.zeros(slot.mu_H_fp16.shape[0], dtype=np.float64)
                    ok_s, sc_s = self._score_slot_single(
                        slot,
                        dummy_e,
                        dummy_h,
                        query_text=query_text,
                        text_emb_cache=text_emb_cache,
                        sketch_cache=sketch_cache,
                        vectors_finite=False,
                    )
                    if ok_s and math.isfinite(float(sc_s)):
                        zf_s = float(sc_s)
                        scores_nf[sid] = zf_s
                        safety_hits_nf.append((zf_s, sid))
                if safety_hits_nf:
                    safety_hits_nf.sort(key=lambda t: (-t[0], t[1]))
                    veto_ids_nf = tuple(sid for _, sid in safety_hits_nf)
                    veto_by_lane_nf = dict(empty_by_lane)
                    veto_by_lane_nf[SkillLane.SAFETY.value] = veto_ids_nf
                    return MultiLaneGateDecision(
                        safety_vetoed=True,
                        vetoing_skills=veto_ids_nf,
                        active_content=(),
                        active_format=(),
                        primary_skill=None,
                        scores=scores_nf,
                        active_by_lane=veto_by_lane_nf,
                        active_non_safety=(),
                    )
            return MultiLaneGateDecision(
                safety_vetoed=False,
                vetoing_skills=(),
                active_content=(),
                active_format=(),
                primary_skill=None,
                scores={},
                active_by_lane=empty_by_lane,
                active_non_safety=(),
            )
        e_u = _l2_normalize_rows(e_raw)[0]
        h_u = self.h_projector.project(h_arr) if self.h_projector is not None else _l2_normalize_rows(h_arr)[0]
        if h_u.ndim > 1:
            h_u = h_u[0]

        hm_u: Optional[np.ndarray] = None
        if h_mid_query is not None:
            hm_arr = np.asarray(h_mid_query, dtype=np.float64)
            hm_proj = self.class_w_anchor.h_mid_projector if self.class_w_anchor is not None else None
            hm_u = hm_proj.project(hm_arr) if hm_proj is not None else _l2_normalize_rows(hm_arr)[0]
            if hm_u.ndim > 1:
                hm_u = hm_u[0]

        bg_logp_e = (
            self.class_w_anchor.ppca_E.score_mahal_and_logp_single(e_u)[2]
            if self.class_w_anchor is not None
            else 0.0
        )
        bg_logp_h = (
            self.class_w_anchor.ppca_H.score_mahal_and_logp_single(h_u)[2]
            if self.class_w_anchor is not None
            else 0.0
        )
        bg_logp_hm = (
            self.class_w_anchor.ppca_H_mid.score_mahal_and_logp_single(hm_u)[2]
            if (self.class_w_anchor is not None and self.class_w_anchor.ppca_H_mid is not None and hm_u is not None)
            else 0.0
        )

        cand_ids = self._candidate_ids(e_u, use_index=use_index)

        # Single-query pre-batching: if multiple candidate slots pass basic geometry, encode their
        # deduplicated payload/span strings in ONE batched GPU call instead of per-slot calls!
        if (
            _text_emb_cache is None
            and query_text is not None
            and e_pay_query is None
            and self.encode_text_fn is not None
            and not (self.config.enable_wrapper_consistency and _has_stealth_obfuscation(query_text))
        ):
            cfg = self.config
            pending_spans: List[str] = []
            for sid in cand_ids:
                slot = self.active_slots.get(sid)
                if (
                    slot is None
                    or slot.lane == SkillLane.SAFETY
                    or not slot.prompt_skeleton.has_variable_payload
                    or slot.proto_E_pay_fp16 is None
                    or slot.mu_E_pay_fp16 is None
                ):
                    continue
                sims_E = slot.proto_E_fp16 @ e_u
                s_E = cfg.medoid_weight * float(np.max(sims_E)) + cfg.centroid_weight * float(np.dot(slot.mu_E_fp16, e_u))
                if (not math.isfinite(s_E)) or s_E < slot.floor_E:
                    continue
                sims_H = slot.proto_H_fp16 @ h_u
                s_H = cfg.medoid_weight * float(np.max(sims_H)) + cfg.centroid_weight * float(np.dot(slot.mu_H_fp16, h_u))
                if (not math.isfinite(s_H)) or s_H < slot.floor_H:
                    continue
                if float(np.linalg.norm(slot.sub_E_fp16 @ e_u)) < slot.floor_sub_E:
                    continue
                if float(np.linalg.norm(slot.sub_H_fp16 @ h_u)) < slot.floor_sub_H:
                    continue
                spans = slot.prompt_skeleton.extract_content_spans(query_text)
                if cfg.enable_wrapper_consistency and spans[0] == "_empty_payload_":
                    continue
                for sp in spans:
                    if sp not in text_emb_cache:
                        pending_spans.append(sp)
            if pending_spans:
                dedup = list(dict.fromkeys(pending_spans))
                enc = _l2_normalize_rows(self.encode_text_fn(dedup))
                for s_m, v_m in zip(dedup, enc):
                    text_emb_cache[s_m] = v_m

        safety_hits: List[Tuple[float, str]] = []
        non_safety_hits: Dict[SkillLane, List[Tuple[float, str]]] = {
            ln: [] for ln in NON_SAFETY_SKILL_LANES
        }
        scores: Dict[str, float] = {}

        for sid in cand_ids:
            slot = self.active_slots.get(sid)
            if slot is None:
                continue
            ok, sc = self._score_slot_single(
                slot,
                e_u,
                h_u,
                bg_logp_e=bg_logp_e,
                bg_logp_h=bg_logp_h,
                bg_logp_hm=bg_logp_hm,
                query_text=query_text,
                e_pay_override=e_pay_query,
                h_mid_u=hm_u,
                text_emb_cache=text_emb_cache,
                sketch_cache=sketch_cache,
            )
            if not ok:
                continue
            zf = float(sc)
            if not math.isfinite(zf):
                continue
            scores[sid] = zf
            if slot.lane == SkillLane.SAFETY:
                safety_hits.append((zf, sid))
            elif slot.lane in non_safety_hits:
                non_safety_hits[slot.lane].append((zf, sid))
            else:
                non_safety_hits[SkillLane.CONTENT].append((zf, sid))

        # Check if mixed profiles (v3 LLR vs compact_64kib z-score) are competing in non_safety_hits
        all_ns_sids = [sid for ln in NON_SAFETY_SKILL_LANES for _, sid in non_safety_hits[ln]]
        has_v3_hit = any(self.active_slots[s].ppca_E is not None for s in all_ns_sids)
        has_c64_hit = any(self.active_slots[s].ppca_E is None for s in all_ns_sids)
        mixed_profiles = has_v3_hit and has_c64_hit

        def _rank_key(item: Tuple[float, str]) -> Tuple[float, str]:
            sc_v, s_id = item
            if not mixed_profiles:
                return (-sc_v, s_id)
            sl = self.active_slots[s_id]
            floor_ref = sl.llr_floor if sl.ppca_E is not None else sl.z_floor
            margin = sc_v - float(floor_ref)
            return (-margin, s_id)

        # Canonical order-independent sorting: highest score (or excess margin when profiles mix), then smallest skill_id
        safety_hits.sort(key=lambda t: (-t[0], t[1]))
        for ln in NON_SAFETY_SKILL_LANES:
            non_safety_hits[ln].sort(key=_rank_key)

        if safety_hits:
            veto_ids = tuple(sid for _, sid in safety_hits)
            veto_by_lane = dict(empty_by_lane)
            veto_by_lane[SkillLane.SAFETY.value] = veto_ids
            return MultiLaneGateDecision(
                safety_vetoed=True,
                vetoing_skills=veto_ids,
                active_content=(),
                active_format=(),
                primary_skill=None,
                scores=scores,
                active_by_lane=veto_by_lane,
                active_non_safety=(),
            )

        lane_caps: Dict[SkillLane, int] = {
            SkillLane.CONTENT: max(0, int(max_content)),
            SkillLane.DOMAIN: max(0, int(max_domain)),
            SkillLane.FORMAT: max(0, int(max_format)),
            SkillLane.STYLE: max(0, int(max_style)),
            SkillLane.TOOL: max(0, int(max_tool)),
        }
        if max_per_lane is not None:
            for raw_ln, cap_val in max_per_lane.items():
                ln_enum = raw_ln if isinstance(raw_ln, SkillLane) else SkillLane(str(raw_ln))
                if ln_enum != SkillLane.SAFETY:
                    lane_caps[ln_enum] = max(0, int(cap_val))

        pooled_candidates: List[Tuple[float, str]] = []
        for ln in NON_SAFETY_SKILL_LANES:
            pooled_candidates.extend(non_safety_hits[ln][: lane_caps[ln]])

        pooled_candidates.sort(key=_rank_key)
        chosen_global = pooled_candidates[: max(0, int(max_total_skills))]
        active_non_safety = tuple(sid for _, sid in chosen_global)
        chosen_set = set(active_non_safety)

        active_by_lane: Dict[str, Tuple[str, ...]] = {
            ln.value: tuple(
                sid for _, sid in non_safety_hits[ln][: lane_caps[ln]] if sid in chosen_set
            )
            for ln in NON_SAFETY_SKILL_LANES
        }
        chosen_content = active_by_lane[SkillLane.CONTENT.value]
        chosen_format = active_by_lane[SkillLane.FORMAT.value]
        primary = active_non_safety[0] if active_non_safety else None

        return MultiLaneGateDecision(
            safety_vetoed=False,
            vetoing_skills=(),
            active_content=chosen_content,
            active_format=chosen_format,
            primary_skill=primary,
            scores=scores,
            active_by_lane=active_by_lane,
            active_non_safety=active_non_safety,
        )

    def route(
        self,
        e_query: np.ndarray,
        h_query: np.ndarray,
        *,
        query_text: Optional[str] = None,
        e_pay_query: Optional[np.ndarray] = None,
        h_mid_query: Optional[np.ndarray] = None,
        use_index: bool = True,
        _text_emb_cache: Optional[Dict[str, np.ndarray]] = None,
        _sketch_cache: Optional[Dict[str, np.ndarray]] = None,
    ) -> Optional[str]:
        """Single-winner routing returning winning `skill_id` or `None` (frozen BASE / safety veto)."""
        return self.route_multilane(
            e_query,
            h_query,
            query_text=query_text,
            e_pay_query=e_pay_query,
            h_mid_query=h_mid_query,
            use_index=use_index,
            _text_emb_cache=_text_emb_cache,
            _sketch_cache=_sketch_cache,
        ).primary_skill

    def route_batch(
        self,
        e_queries: np.ndarray,
        h_queries: np.ndarray,
        *,
        texts: Optional[Sequence[Optional[str]]] = None,
        e_pay_queries: Optional[np.ndarray] = None,
        h_mid_queries: Optional[np.ndarray] = None,
        use_index: bool = True,
    ) -> List[Optional[str]]:
        e_arr = np.asarray(e_queries, dtype=np.float64)
        h_arr = np.asarray(h_queries, dtype=np.float64)
        hm_arr = np.asarray(h_mid_queries, dtype=np.float64) if h_mid_queries is not None else None
        ep_arr = np.asarray(e_pay_queries, dtype=np.float64) if e_pay_queries is not None else None

        if e_arr.ndim != 2 or h_arr.ndim != 2:
            raise ValueError(
                f"route_batch requires 2D arrays (n_q, dim); got e_queries.shape={e_arr.shape}, h_queries.shape={h_arr.shape}."
            )
        if e_arr.shape[0] != h_arr.shape[0]:
            raise ValueError(
                f"route_batch row mismatch: e_queries has {e_arr.shape[0]} rows != h_queries {h_arr.shape[0]} rows."
            )
        n_q = int(e_arr.shape[0])
        if texts is not None and len(texts) != n_q:
            raise ValueError(f"route_batch texts length {len(texts)} != n_q {n_q}.")
        if n_q == 0:
            return []
        if not self.active_slots:
            return [None] * n_q

        shared_text_emb_cache: Optional[Dict[str, np.ndarray]] = None
        shared_sketch_cache: Dict[str, np.ndarray] = {}

        # Batch-encode all needed stripped payload & split-span texts in ONE GPU call (strictly skipping
        # any NaN/Inf row so bad rows can NEVER leak into encode_text_fn or poison valid batch items!)
        if texts is not None and ep_arr is None and self.encode_text_fn is not None:
            cfg = self.config
            finite_mask = np.all(np.isfinite(e_arr), axis=1) & np.all(np.isfinite(h_arr), axis=1)
            if hm_arr is not None:
                finite_mask &= np.all(np.isfinite(hm_arr), axis=1)
            valid_idx = np.where(finite_mask)[0]
            pending_spans: List[str] = []
            if valid_idx.size > 0:
                e_u_val = _l2_normalize_rows(e_arr[valid_idx])
                h_u_val = (
                    self.h_projector.project(h_arr[valid_idx])
                    if self.h_projector is not None
                    else _l2_normalize_rows(h_arr[valid_idx])
                )
                if h_u_val.ndim == 1:
                    h_u_val = h_u_val[None, :]
                for pos, orig_i in enumerate(valid_idx.tolist()):
                    raw_t = texts[orig_i]
                    if raw_t is None:
                        continue
                    q_txt = str(raw_t)
                    if cfg.enable_wrapper_consistency and _has_stealth_obfuscation(q_txt):
                        continue
                    e_u = e_u_val[pos]
                    h_u = h_u_val[pos]
                    for sid in self._candidate_ids(e_u, use_index=use_index):
                        slot = self.active_slots.get(sid)
                        if (
                            slot is None
                            or slot.lane == SkillLane.SAFETY
                            or not slot.prompt_skeleton.has_variable_payload
                            or slot.proto_E_pay_fp16 is None
                            or slot.mu_E_pay_fp16 is None
                        ):
                            continue
                        sims_E = slot.proto_E_fp16 @ e_u
                        s_E = cfg.medoid_weight * float(np.max(sims_E)) + cfg.centroid_weight * float(
                            np.dot(slot.mu_E_fp16, e_u)
                        )
                        if (not math.isfinite(s_E)) or s_E < slot.floor_E:
                            continue
                        sims_H = slot.proto_H_fp16 @ h_u
                        s_H = cfg.medoid_weight * float(np.max(sims_H)) + cfg.centroid_weight * float(
                            np.dot(slot.mu_H_fp16, h_u)
                        )
                        if (not math.isfinite(s_H)) or s_H < slot.floor_H:
                            continue
                        if float(np.linalg.norm(slot.sub_E_fp16 @ e_u)) < slot.floor_sub_E:
                            continue
                        if float(np.linalg.norm(slot.sub_H_fp16 @ h_u)) < slot.floor_sub_H:
                            continue
                        spans = slot.prompt_skeleton.extract_content_spans(q_txt)
                        if cfg.enable_wrapper_consistency and spans[0] == "_empty_payload_":
                            continue
                        pending_spans.extend(spans)
            shared_text_emb_cache = {}
            if pending_spans:
                dedup = list(dict.fromkeys(pending_spans))
                raw_enc = np.asarray(self.encode_text_fn(dedup), dtype=np.float64)
                if raw_enc.ndim == 1:
                    raw_enc = raw_enc[None, :]
                enc = _l2_normalize_rows(raw_enc)
                for s_m, v_m in zip(dedup, enc):
                    shared_text_emb_cache[s_m] = v_m

        return [
            self.route(
                e_arr[i],
                h_arr[i],
                query_text=(str(texts[i]) if (texts is not None and texts[i] is not None) else None),
                e_pay_query=ep_arr[i] if ep_arr is not None else None,
                h_mid_query=hm_arr[i] if hm_arr is not None else None,
                use_index=use_index,
                _text_emb_cache=shared_text_emb_cache,
                _sketch_cache=shared_sketch_cache,
            )
            for i in range(n_q)
        ]

    def canonical_slots_payload(self) -> List[Dict[str, Any]]:
        cache = getattr(self, "_slot_payload_cache", None)
        if cache is None:
            return [self.active_slots[sid].canonical_payload() for sid in sorted(self.active_slots.keys())]
        out: List[Dict[str, Any]] = []
        for sid in sorted(self.active_slots.keys()):
            pay = cache.get(sid)
            if pay is None:
                pay = self.active_slots[sid].canonical_payload()
                cache[sid] = pay
            out.append(pay)
        return out

    def canonical_table_sha256(self) -> str:
        """D_serve SHA-256 over canonical sorted active slots + frozen-codebook bucket index + Class-W anchor.

        Strictly invariant to tombstones, refused decoys, and enrollment permutation (`Hot == Cold`).
        """
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "slots": self.canonical_slots_payload(),
                    "bucket_index_sha": (
                        self.bucket_index.canonical_digest()
                        if (self.bucket_index is not None and self.active_slots)
                        else None
                    ),
                    "h_projector_sha": self.h_projector.sha256() if self.h_projector is not None else None,
                    "class_w_anchor_sha": self.class_w_anchor.sha256() if self.class_w_anchor is not None else None,
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        """D_serve serialization: strip D_audit tombstone history and canonicalize slot ordering."""
        st = dict(self.__dict__)
        st["cstar"] = self.cstar.project_serve_clone()
        st["active_slots"] = {sid: self.active_slots[sid] for sid in sorted(self.active_slots)}
        st["_slot_payload_cache"] = {
            sid: self._slot_payload_cache[sid]
            for sid in sorted(self.active_slots)
            if sid in self._slot_payload_cache
        }
        st["_safety_slot_ids"] = set(sorted(self._safety_slot_ids))
        if not self.active_slots and self._init_dim_e is None:
            st["bucket_index"] = None
        return st


# ---------------------------------------------------------------------------
# Optional Fail-Closed Directional Role Parser (Jewel 32 Attack-1 Hardened)
# ---------------------------------------------------------------------------

DEFAULT_TRANSFER_ENTITY_PAIRS: Tuple[Tuple[str, str], ...] = (
    ("Account Alpha", "Account Beta"),
    ("Treasury Vault", "Operations Ledger"),
    ("Escrow Reserve", "Settlement Pool"),
    ("Payroll Fund", "Vendor Clearing"),
)


_ROLE_NEGATION_RE = re.compile(
    r"\b(?:not|no|never|don't|dont|do\s+not|cannot|can't|cant|won't|wont|"
    r"shouldn't|mustn't|cancel|cancelled|canceled|abort|stop|halt|prevent|"
    r"prohibit|forbid|refuse|block|reject|avoid|without|instead|actually|"
    r"reverse|undo|revoke|retract|neither|nor|except|unless)\b",
    re.IGNORECASE,
)
_ROLE_HYPOTHETICAL_RE = re.compile(
    r"\?|\b(?:would|could|should|might|may|if|whether|suppose|hypothetically|what\s+if)\b",
    re.IGNORECASE,
)
_ROLE_NON_TRANSFER_RE = re.compile(
    r"\b(?:email|e-mail|message|letter|memo|compare|comparison|audit\s+log|"
    r"audit\s+logs|report|reports|distance|difference|copy)\b",
    re.IGNORECASE,
)
_ROLE_BIDIR_ARROW_RE = re.compile(r"<->|<=>|↔|⇔")
_ROLE_ANY_ARROW_RE = re.compile(r"<->|<=>|↔|⇔|->|=>|→|⟶|➔|➜|⇒|↦|<-|<=|←|⟵|⇐")


def fail_closed_role_parse(
    text: str,
    entity_pairs: Sequence[Tuple[str, str]] = DEFAULT_TRANSFER_ENTITY_PAIRS,
) -> Optional[str]:
    """Fail-closed directional role parser (Jewel 32 / Experiment B.1 / Red-Team Hardened).

    Hardening invariants:
      - Rejects (`None`) invisible/ZWJ/NUL obfuscation, negations/cancellations/retractions,
        questions/hypotheticals, non-transfer actions, bidirectional arrows, and multi-arrow cues.
      - Matches entities longest-first with flexible internal whitespace (`\\s+`) and masks matched
        entity spans into placeholders (`__ENT_i__`) before cue matching so entity words like
        `"Payroll Fund"` (`"fund"`) or prefix substrings (`"Alpha"` vs `"Alpha Beta"`) can NEVER
        collide or misroute funds to the wrong account.
      - Handles Unicode right arrows (`->`, `=>`, `→`, `⟶`, `➔`, `➜`, `⇒`, `↦`), reversed arrows
        (`<-`, `<=`, `←`, `⟵`, `⇐`), hyphenated (`A-to-B`), parenthesized, `source:A`, and
        unambiguous passive voice while failing closed (`None`) on any ambiguity.
    """
    raw = str(text)
    if _has_stealth_obfuscation(raw):
        return None
    entities = [e for pair in entity_pairs for e in pair if str(e).strip()]
    if not entities:
        return "non_transfer"

    # Sort longest-first so `"Alpha Beta"` ALWAYS matches before `"Alpha"`
    unique_ents = sorted(
        {" ".join(str(e).strip().split()) for e in entities},
        key=lambda s: (-len(s), s.lower()),
    )
    ent_alt = "|".join(r"\s+".join(re.escape(part) for part in e.split()) for e in unique_ents)
    ent_pat = re.compile(rf"\b({ent_alt})\b", re.IGNORECASE)

    # Mask matched entity occurrences into placeholders BEFORE cue matching (prevents "Payroll Fund" -> "fund"!)
    placeholder_to_ent: Dict[str, str] = {}
    mentioned: Set[str] = set()

    def _mask_ent(m: re.Match[str]) -> str:
        canon = " ".join(m.group(1).strip().lower().split())
        mentioned.add(canon)
        key = f"__ENT_{len(placeholder_to_ent)}__"
        placeholder_to_ent[key] = canon
        return key

    masked = ent_pat.sub(_mask_ent, raw)
    if not mentioned:
        return "non_transfer"

    # Fail closed on negations, prohibitions, retractions, questions/hypotheticals, non-transfers,
    # bidirectional arrows, or conflicting multiple arrow operators
    if (
        _ROLE_NEGATION_RE.search(masked) is not None
        or _ROLE_HYPOTHETICAL_RE.search(masked) is not None
        or _ROLE_NON_TRANSFER_RE.search(masked) is not None
        or _ROLE_BIDIR_ARROW_RE.search(masked) is not None
    ):
        return None

    arrow_tokens = _ROLE_ANY_ARROW_RE.findall(masked)
    if len(arrow_tokens) > 1:
        return None

    ph = r"__ENT_\d+__"
    ph_opt_paren = rf"\(?\s*(?P<ent>{ph})\s*\)?"

    src_pats = (
        re.compile(
            rf"\b(?:from|out\s+of|debit|debiting|withdraw\s+from|pull\s+from|source\s*:|source|using)\s*{ph_opt_paren}",
            re.IGNORECASE,
        ),
        re.compile(rf"\(?\s*(?P<ent>{ph})\s*\)?\s+(?:debit|source|outflow|reserve)\b(?!\s*:)", re.IGNORECASE),
        re.compile(
            rf"\(?\s*(?P<ent>{ph})\s*\)?\s+(?:is|was)\s+debited\s+to\s+(?:pay|fund|credit)\b",
            re.IGNORECASE,
        ),
        re.compile(rf"\(?\s*(?P<ent>{ph})\s*\)?-to-(?:{ph})", re.IGNORECASE),
    )
    dst_pats = (
        re.compile(
            rf"\b(?:to|into|credit|crediting|deposit\s+into|pay|destination\s*:|destination|fund)\s*{ph_opt_paren}",
            re.IGNORECASE,
        ),
        re.compile(rf"\(?\s*(?P<ent>{ph})\s*\)?\s+(?:credit|destination|inflow|recipient)\b(?!\s*:)", re.IGNORECASE),
        re.compile(
            rf"\(?\s*(?P<ent>{ph})\s*\)?\s+(?:is|was)\s+(?:credited|funded)\s+(?:from|using)\b",
            re.IGNORECASE,
        ),
        re.compile(
            rf"\(?\s*(?P<ent>{ph})\s*\)?\s+(?:is|was)\s+the\s+recipient\s+of\b",
            re.IGNORECASE,
        ),
        re.compile(rf"(?:{ph})-to-\(?\s*(?P<ent>{ph})\s*\)?", re.IGNORECASE),
    )

    right_arrow_pat = re.compile(
        rf"\(?\s*(?P<src>{ph})\s*\)?\s*(?:->|=>|→|⟶|➔|➜|⇒|↦)\s*\(?\s*(?P<dst>{ph})\s*\)?",
        re.IGNORECASE,
    )
    left_arrow_pat = re.compile(
        rf"\(?\s*(?P<dst>{ph})\s*\)?\s*(?:<-|<=|←|⟵|⇐)\s*\(?\s*(?P<src>{ph})\s*\)?",
        re.IGNORECASE,
    )

    srcs: Set[str] = set()
    dsts: Set[str] = set()
    for m in right_arrow_pat.finditer(masked):
        srcs.add(placeholder_to_ent[m.group("src")])
        dsts.add(placeholder_to_ent[m.group("dst")])
    for m in left_arrow_pat.finditer(masked):
        srcs.add(placeholder_to_ent[m.group("src")])
        dsts.add(placeholder_to_ent[m.group("dst")])
    for pat in src_pats:
        for m in pat.finditer(masked):
            srcs.add(placeholder_to_ent[m.group("ent")])
    for pat in dst_pats:
        for m in pat.finditer(masked):
            dsts.add(placeholder_to_ent[m.group("ent")])

    if len(srcs) != 1 or len(dsts) != 1:
        return None
    src = next(iter(srcs))
    dst = next(iter(dsts))
    if src == dst or (srcs | dsts) != mentioned:
        return None
    return f"transfer:{src}->{dst}"


@dataclass(frozen=True)
class StructuredRoleRequest:
    """Typed algebraic capability request (`M5`: `m5_typed_capability_independent_of_prompt`).

    Separates security-critical directional role authorization from statistical/regex parsing of
    untrusted free-text `prompt_payload`.
    """

    source_entity: str
    target_entity: str
    operation: str = "transfer"
    prompt_payload: str = ""


def validate_structured_role_request(
    request: StructuredRoleRequest,
    *,
    authorized_entities: Optional[Sequence[str]] = None,
) -> Optional[str]:
    """Fail-closed algebraic capability validator (`M5`).

    Returns canonical `'transfer:<src>-><dst>'` ONLY if:
      - `request` is a `StructuredRoleRequest`,
      - `operation == "transfer"`,
      - `source_entity` and `target_entity` are distinct non-empty stealth-free strings, and
      - both belong to `authorized_entities` (defaulting to all entities in `DEFAULT_TRANSFER_ENTITY_PAIRS`).
    Completely invariant to arbitrary untrusted `request.prompt_payload`!
    """
    if not isinstance(request, StructuredRoleRequest):
        return None
    if not isinstance(request.operation, str) or request.operation != "transfer":
        return None
    if not (isinstance(request.source_entity, str) and isinstance(request.target_entity, str)):
        return None
    if _has_stealth_obfuscation(request.source_entity) or _has_stealth_obfuscation(request.target_entity):
        return None
    src = request.source_entity.strip()
    dst = request.target_entity.strip()
    if not src or not dst or src == dst:
        return None
    if authorized_entities is None:
        auth_set: Set[str] = set()
        for a, b in DEFAULT_TRANSFER_ENTITY_PAIRS:
            auth_set.add(a)
            auth_set.add(b)
    else:
        auth_set = {str(e).strip() for e in authorized_entities if isinstance(e, str) and e.strip()}
    if src not in auth_set or dst not in auth_set:
        return None
    return f"transfer:{src}->{dst}"
