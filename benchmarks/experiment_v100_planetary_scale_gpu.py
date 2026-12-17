"""Jubilee AI v10.0.0 — Stage-11 Live NVIDIA A100 Planetary Scale Silicon Gauntlet.

Verifies all 5 Planetary Crown Theorems (`CT1..CT5`) and all 10 Open-Frontier Dreamers
(`V10-D01..V10-D10`) empirically on live NVIDIA A100 silicon (`Qwen/Qwen2.5-7B-Instruct`
`d=3584` + `Qwen/Qwen2.5-0.5B` `d=896`) with full offline `--dry-run-cpu` support, strict
Agur positive/negative controls, and RFC 8032 Ed25519 `ENV_PROVIDED` signing:

  - Stage 11A (CT2 + V10-D03/D05/D07/D09): Precision-banded accrual frontier on live Qwen2.5-7B
    representations (`B=0` sqrt(T)=256 vs `B=1` radical 15.999834 [256x N* savings] vs `B=255`
    taper 7.55 vs calibrated restart 45.35 [36.08x N* savings], `0.0` whitener leak past j+B-1), V10-D03
    rank-one Toeplitz `19.57%` cohort savings at T=87,600, V10-D05 exact discrete-Gaussian
    scales `s* = [3, 7, 21, 65]` (`mu=1`) and `130` (`mu=20`), and V10-D07 sovereign ROC isolation (`mu_min = 4.1075`).
  - Stage 11B (CT2 + V10-D06): Single-epoch Byzantine-robust + GDP-private + exact
    `DelSHA == 0` cross-column `SV` pooling diagnostic on live Qwen2.5-7B hidden states: `5/5`
    independent clean trials accepted, exact `DelSHA == 0` integer deletion, AND live positive control
    where a strictly in-budget `9.77%` (`26/266`) partially-orthogonal Byzantine coalition slips PAST
    projected-square `V^T S V <= L` yet is caught red-handed by cross-column `||S V - a V||_op > a`
    using an independent RNG draw!
  - Stage 11C (CT4 + CT5 + V10-D01/D02): Omitted-sibling `O(1)`-rewrite block-anchor store on
    live quantized Qwen2.5-7B activations (`<= 5` writes vs `62` full-tree at `U=1.5B`, `DelSHA == 0`,
    analytical conditional bounded-offset model `5.6875` vs `10.0` bits/scalar reported separately
    from measured post-excision fixture contrast width), ternary `b*=3` (`60` vs `62` at `U=1.5B`),
    synchronized re-encoding epoch cost, packing-ratio guard (`r < 1/2` vs `0.951` 3D icosahedron warning),
    and exact `Fraction` `0`-FN/`0`-FP single-read covering routing on live Qwen2.5-7B embeddings (`DelSHA == 0`).
  - Stage 11D (CT3.b + V10-D10): Fractional-cover Input-Private Generational Firewall on live
    Qwen2.5-7B deltas: `C=1` single merged checkpoint hits `96.55%` RMS floor & fail-closed
    collapse block, whereas `K=10,000` simulated disjoint lanes hit `< 1.0%` RMS at `mu = 0.17`! Plus
    nondegenerate `LinearPortGenerationTransporter` (`3584 -> 896` & `d=16,384` integer `DelSHA == 0`).
  - Stage 11E (CT1 + Part V + V10-D04/D08): Analytical compilation feasibility split (`n=1` `< 0.8%`
    RMS feasible vs `n=4096` striped obstruction), single-region `Cone == Cold` served-view watermark
    erasure (`6` verified live survivors), and V10-D08 Balanced-Trade Closure audit on the
    3-switch 5-color cube + exact 6-state additive lift.

Zero `assert` statements (`python -O -B` safe). Zero personal paths.
"""

from __future__ import annotations

import base64
import math
import os
from pathlib import Path
import platform
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

from jubilee_ai._ed25519 import ed25519_public_key, ed25519_sign
from jubilee_ai.audit_ledger import canonical_json_bytes, sha256_bytes
from jubilee_ai.planetary_generations_v10 import (
    CompilationFeasibilityCertifier,
    FractionalCoverGenerationalFirewall,
    LinearPortGenerationTransporter,
)
from jubilee_ai.planetary_privacy_v10 import (
    CrossColumnRobustPrivatePool,
    DiscreteGaussianScaleCalibrator,
    PrecisionBandedAccrualMechanism,
    RankOneToeplitzJoinLeaveMechanism,
    SovereignVsCommonsGate,
)
from jubilee_ai.planetary_storage_routing_v10 import (
    BalancedTradeClosureAuditor,
    CanonicalCoveringZeroFNRouter,
    ConeColdWatermarkReplica,
    OmittedSiblingBlockAnchorStore,
    TernaryDifferenceCohortTree,
)
from jubilee_ai.silicon import compute_engine_source_tree_sha256 as _engine_tree_sha256


def compute_engine_source_tree_sha256(_pkg_dir: Optional[Path] = None) -> str:
    return _engine_tree_sha256()


def _sign_envelope(payload: Dict[str, Any], *, live_cuda: bool) -> Dict[str, Any]:
    seed_b64 = os.environ.get("JUBILEE_V5_ROOT_SEED", "").strip()
    if seed_b64:
        seed = base64.b64decode(seed_b64.encode("ascii"), validate=True)
        if len(seed) != 32 or len(set(seed)) < 2:
            raise ValueError("JUBILEE_V5_ROOT_SEED must decode to 32 non-constant bytes.")
        mode = "ENV_PROVIDED"
    elif not live_cuda:
        seed = bytes((i * 31 + 11) % 256 for i in range(32))
        mode = "DEV_CPU_DRY_RUN"
    else:
        raise ValueError("Live A100 execution requires JUBILEE_V5_ROOT_SEED (32-byte base64).")

    payload_bytes = canonical_json_bytes(payload)
    payload_sha = sha256_bytes(payload_bytes)
    pk = ed25519_public_key(seed)
    sig = ed25519_sign(seed, payload_bytes)
    return {
        "schema": "jubilee_v100_stage11_signed_envelope_v1",
        "version": "10.0.0",
        "signing_mode": mode,
        "canonical_payload_sha256": payload_sha,
        "ed25519_public_key_hex": pk.hex(),
        "ed25519_signature_hex": sig.hex(),
        "payload": payload,
    }


def _extract_qwen_states(model: Any, tok: Any, texts: Sequence[str], batch_size: int = 8) -> np.ndarray:
    import torch  # type: ignore[import-not-found]

    device = next(model.parameters()).device
    hs_all: List[np.ndarray] = []
    with torch.no_grad():
        for i in range(0, len(texts), batch_size):
            batch = list(texts[i : i + batch_size])
            enc = tok(batch, return_tensors="pt", padding=True, truncation=True, max_length=96)
            enc = {k: v.to(device) for k, v in enc.items()}
            out = model(**enc, output_hidden_states=True, use_cache=False)
            last_h = out.hidden_states[-1]
            attn = enc["attention_mask"]
            lengths = attn.sum(dim=1) - 1
            for b in range(last_h.shape[0]):
                idx = int(lengths[b].item())
                hs_all.append(last_h[b, idx].detach().float().cpu().numpy().astype(np.float64))
    return np.stack(hs_all, axis=0)


# =============================================================================
# Stage 11A: Precision-Banded Accrual (D09), Toeplitz Rank-1 (D03), Lattice (D05), ROC (D07)
# =============================================================================


def run_stage11a_precision_banded_accrual_and_toeplitz(*, qwen7b_hidden: np.ndarray) -> Dict[str, Any]:
    t0 = time.perf_counter()
    # 1. V10-D09 exact planetary accrual frontier at T = 65,536
    m0 = PrecisionBandedAccrualMechanism(65536, 0).report()
    m1 = PrecisionBandedAccrualMechanism(65536, 1).report()
    m255 = PrecisionBandedAccrualMechanism(65536, 255).report()

    # 2. Live paired shifted-stream + innovation verification on Qwen2.5-7B hidden vector (T=64, B=4)
    live_mech = PrecisionBandedAccrualMechanism(64, 4)
    W = live_mech.build_whitener_matrix(max_dim=128)
    max_post_b_leak = live_mech.verify_zero_accrual_past_window(max_dim=128)
    h_norm = float(np.linalg.norm(qwen7b_hidden[0]))
    h_unit = qwen7b_hidden[0] / max(h_norm, 1e-12)
    mu_stream = 0.5
    noise_stream = live_mech.sample_causal_noise(
        dim=int(h_unit.size), sensitivity=1.0, mu=mu_stream, rng=np.random.default_rng(1009)
    )
    xi_expected = np.random.default_rng(1009).normal(0.0, 1.0, size=(64, int(h_unit.size)))
    innov_recon_err = float(np.max(np.abs((W @ noise_stream) * mu_stream - xi_expected)))
    # Paired shifted-stream check: user active on [5, 20) with live feature h_unit -> 0 whitened signal at s >= 24
    x_int = np.zeros(64, dtype=np.float64)
    x_int[5:20] = 1.0
    shifted_stream = noise_stream + np.outer(x_int, h_unit)
    whitened_diff = W @ (shifted_stream - noise_stream)
    post_exit_energy = float(np.sum(whitened_diff[24:] ** 2))
    total_whitened_energy = float(np.sum(whitened_diff ** 2))
    causal_finite = bool(np.all(np.isfinite(noise_stream)))

    # 3. V10-D03 10-year hourly signed join-leave factorization (T = 87,600)
    r3 = RankOneToeplitzJoinLeaveMechanism(87600).report()

    # 4. V10-D05 exact discrete-Gaussian scales at mu = 1.0 and deep-tail mu = 20.0 (C01-07/C04-01)
    scales_mu1 = [
        DiscreteGaussianScaleCalibrator.calibrate_min_integer_scale(1.0, eps).min_integer_scale_s
        for eps in (1e-2, 1e-3, 1e-4, 1e-5)
    ]
    scale_mu20 = DiscreteGaussianScaleCalibrator.calibrate_min_integer_scale(20.0, 1e-3).min_integer_scale_s

    # 5. V10-D07 sovereign ROC isolation (mu_min ~= 4.107498 > 4.10749)
    sov = SovereignVsCommonsGate.classify_skill_zone(0.98, 0.02, 1.0)
    mu_req = float(sov["required_mu"])
    max_rec_mu1 = float(sov["max_private_recall_at_beta"])

    passed = (
        abs(m0.kappa_mechanism - 256.0) < 1e-9
        and abs(m1.kappa_mechanism - 15.999834) < 1e-4
        and m1.cohort_savings_vs_freeze_x > 255.0
        and m255.kappa_mechanism < 7.60
        and m255.cohort_savings_vs_restart_x > 36.0
        and max_post_b_leak == 0.0
        and h_norm > 1e-6
        and post_exit_energy == 0.0
        and 0.5 < total_whitened_energy <= 1.0 + 1e-12
        and innov_recon_err < 1e-11
        and causal_finite
        and r3.cohort_reduction_pct_vs_cap > 19.5
        and r3.cohort_reduction_pct_vs_calibrated > 8.5
        and scales_mu1 == [3, 7, 21, 65]
        and scale_mu20 == 130
        and bool(sov["must_isolate"])
        and mu_req > 4.107
        and max_rec_mu1 < 0.15
    )
    return {
        "stage": "stage11a_precision_banded_accrual_and_toeplitz",
        "status": "PASS" if passed else "FAIL",
        "hidden_dim": int(qwen7b_hidden.shape[1]),
        "qwen_h0_norm": round(h_norm, 6),
        "t65536_kappa_b0_freeze": round(m0.kappa_mechanism, 4),
        "t65536_kappa_b1_radical": round(m1.kappa_mechanism, 6),
        "t65536_b1_nstar_savings_vs_freeze_x": round(m1.cohort_savings_vs_freeze_x, 2),
        "t65536_kappa_b255_taper": round(m255.kappa_mechanism, 4),
        "t65536_kappa_b255_restart": round(m255.kappa_block_restart, 4),
        "t65536_b255_nstar_savings_vs_restart_x": round(m255.cohort_savings_vs_restart_x, 2),
        "post_window_whitener_leak": max_post_b_leak,
        "post_exit_whitened_energy": post_exit_energy,
        "paired_stream_whitened_energy": round(total_whitened_energy, 6),
        "whitened_innovation_recon_err": innov_recon_err,
        "d03_t87600_dirichlet_lb": round(r3.dirichlet_lower_bound, 5),
        "d03_t87600_rank_one_kappa": round(r3.rank_one_kappa, 5),
        "d03_t87600_cohort_reduction_pct_vs_cap": round(r3.cohort_reduction_pct_vs_cap, 3),
        "d05_mu1_min_integer_scales": scales_mu1,
        "d05_mu20_deep_tail_scale": scale_mu20,
        "d07_sovereign_mu_min": round(mu_req, 6),
        "d07_sovereign_isolated_at_mu1": bool(sov["must_isolate"]),
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Stage 11B: Byzantine-Robust + Continually Private + DelSHA == 0 SV Pool (D06)
# =============================================================================


def run_stage11b_byzantine_private_revocable_sv_pooling(*, qwen7b_hidden: np.ndarray) -> Dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(1006)
    D_pool, k_cols = 96, 12
    # Project live Qwen2.5-7B hidden vectors via a deterministic frozen orthonormal basis into D_pool
    d_in = int(qwen7b_hidden.shape[1])
    proj_raw = rng.normal(0.0, 1.0, size=(d_in, D_pool))
    Q_proj, _ = np.linalg.qr(proj_raw, mode="reduced")
    base_feats = qwen7b_hidden @ Q_proj  # (N_prompts, D_pool)
    base_feats = base_feats / np.maximum(np.linalg.norm(base_feats, axis=1, keepdims=True), 1e-12)

    pool_hot = CrossColumnRobustPrivatePool(
        dim=D_pool, sketch_cols=k_cols, clip_radius=8.0, grid_scale=512, basis_seed=1006
    )
    pool_cold = CrossColumnRobustPrivatePool(
        dim=D_pool, sketch_cols=k_cols, clip_radius=8.0, grid_scale=512, basis_seed=1006
    )

    # Generate 240 clean tenant vectors around live Qwen features with bounded covariance <= 0.15 << L=1.0
    n_clean = 240
    n_excise = 40
    all_clean: List[np.ndarray] = []
    for i in range(n_clean + n_excise):
        anchor = base_feats[i % base_feats.shape[0]]
        v = 0.20 * anchor + rng.normal(0.0, 0.12, size=D_pool)
        all_clean.append(v)

    for i in range(n_clean):
        pool_hot.enroll(f"clean_{i:03d}", all_clean[i])
        pool_cold.enroll(f"clean_{i:03d}", all_clean[i])
    for i in range(n_clean, n_clean + n_excise):
        pool_hot.enroll(f"clean_{i:03d}", all_clean[i])
    for i in range(n_clean, n_clean + n_excise):
        pool_hot.excise(f"clean_{i:03d}")
    sticky_re_enroll_blocked = not pool_hot.enroll(f"clean_{n_clean:03d}", all_clean[n_clean])
    delsha_exact = pool_hot.audit_digest_sha256() == pool_cold.audit_digest_sha256()

    # Exact Gordon spectral noise margin for Gaussian (D_pool x k_cols) noise: (sqrt(D) + sqrt(k) + 3) * sigma_sv
    # Unified 3-block tuple (n, sum_x/C, QV/C^2) has l2 sensitivity <= sqrt(3) -> sigma_sv = C^2 * sqrt(3) / (mu * n)
    mu_pool = 20.0
    sigma_sv_clean = (8.0 * 8.0 * math.sqrt(3.0)) / (mu_pool * float(n_clean))
    gordon_margin = (math.sqrt(float(D_pool)) + math.sqrt(float(k_cols)) + 3.0) * sigma_sv_clean
    coalition_align_r = 0.35

    def _offline_fixture_cov_overlap(pool: ja.CrossColumnRobustPrivatePool) -> Tuple[float, np.ndarray]:
        """Offline benchmark diagnostic ONLY (never emitted on production release wire, R3A-16)."""
        rows_z = np.array([list(z) for z in pool._records.values()], dtype=np.float64)
        x_quant = rows_z * pool.delta
        x_cent = x_quant - np.mean(x_quant, axis=0, keepdims=True)
        cov_s = (x_cent.T @ x_cent) / float(x_quant.shape[0])
        _, evecs = np.linalg.eigh(cov_s)
        u_lead = evecs[:, -1]
        overlap_r = float(np.linalg.norm(pool.V_exact.T @ u_lead))
        return overlap_r, cov_s

    # Measure true post-quantization leading-eigenvector overlap on the offline clean fixture (R3A-16)
    clean_actual_overlap, clean_cov_s = _offline_fixture_cov_overlap(pool_hot)
    clean_rho_verified = max(0.05, math.floor(clean_actual_overlap * 10000.0) / 10000.0)
    clean_overlap_premise_ok = clean_rho_verified <= clean_actual_overlap

    # Test 5 independent clean draws under the verified overlap certificate rho <= ||V^T u||_2 (C04-06, R3A-16)
    # Also capture exact noisy SV matrices offline to check true matrix perturbation ||Y - S V||_2 <= g across ALL 5 draws (R4A-11)
    clean_true_sv = clean_cov_s @ pool_hot.V_exact
    clean_evals = []
    clean_perturbation_errs = []
    for s_idx in range(5):
        seed_i = 11 + s_idx
        ev = pool_hot.evaluate_private_certified_mean(
            clean_cov_ceiling_L=1.0,
            corrupt_fraction_alpha=0.10,
            mu=mu_pool,
            noise_margin=gordon_margin,
            rng=np.random.default_rng(seed_i),
            certified_min_overlap=clean_rho_verified,
        )
        clean_evals.append(ev)
        # Reconstruct exact offline noisy_SV for the same draw seed to measure true matrix operator error ||Y - S V||_2 (R4A-11)
        rng_chk = np.random.default_rng(seed_i)
        sigma_u = math.sqrt(2.0 + pool_hot._frame_sens_q * pool_hot._frame_sens_q) / mu_pool
        dn = float(rng_chk.normal(0.0, sigma_u))
        ds = rng_chk.normal(0.0, pool_hot.clip_radius * sigma_u, size=D_pool)
        dq = rng_chk.normal(0.0, (pool_hot.clip_radius ** 2) * sigma_u, size=(D_pool, k_cols))
        sum_x_chk = np.array([float(v) for v in pool_hot._sum_z], dtype=np.float64) * pool_hot.delta
        sum_cross_chk = np.array([[float(v) for v in row] for row in pool_hot._sum_cross], dtype=np.float64)
        qv_chk = (pool_hot.delta * pool_hot.delta) * (sum_cross_chk @ pool_hot.R_exact_inv)
        n_hat_chk = float(pool_hot._count) + dn
        m_hat_chk = (sum_x_chk + ds) / n_hat_chk
        y_chk = ((qv_chk + dq) / n_hat_chk) - np.outer(m_hat_chk, m_hat_chk @ pool_hot.V_exact)
        clean_perturbation_errs.append(float(np.linalg.norm(y_chk - clean_true_sv, ord=2)))

    clean_eval = clean_evals[0]
    clean_accept_count = sum(1 for ev in clean_evals if ev.accepted)
    clean_perturbation_max_op_err = max(clean_perturbation_errs)
    clean_perturbation_premise_ok = (len(clean_perturbation_errs) == 5) and (clean_perturbation_max_op_err <= gordon_margin)

    # Positive control: strictly IN-BUDGET (26/266 = 9.77% <= 10.0%) Byzantine coalition aligned at overlap 0.35
    # with V_exact[:, 0] and sqrt(1 - r^2) orthogonal to V_exact: slips PAST V^T S V <= 1.0 yet CAUGHT by ||SV - aV||_op!
    v0 = pool_hot.V_exact[:, 0]
    w_raw = rng.normal(0.0, 1.0, size=D_pool)
    w_perp = w_raw - pool_hot.V_exact @ (pool_hot.V_exact.T @ w_raw)
    w_perp = w_perp / max(float(np.linalg.norm(w_perp)), 1e-12)
    u_dir = coalition_align_r * v0 + math.sqrt(1.0 - coalition_align_r * coalition_align_r) * w_perp
    n_byz = 26  # 26 / (240 + 26) = 9.77% <= 10.0% strictly within alpha = 0.10!
    for j in range(n_byz):
        pool_hot.enroll(f"byz_{j:02d}", 7.4 * u_dir)

    coalition_actual_overlap, _ = _offline_fixture_cov_overlap(pool_hot)
    coalition_rho_verified = max(0.05, math.floor(coalition_actual_overlap * 10000.0) / 10000.0)
    coalition_overlap_premise_ok = coalition_rho_verified <= coalition_actual_overlap
    r_ov = min(clean_rho_verified, coalition_rho_verified)

    # Use an independent RNG seed (10062, distinct from clean seeds 11..15) for the coalition test (A17, R3A-16)
    byz_eval = pool_hot.evaluate_private_certified_mean(
        clean_cov_ceiling_L=1.0,
        corrupt_fraction_alpha=0.10,
        mu=mu_pool,
        noise_margin=gordon_margin,
        rng=np.random.default_rng(10062),
        certified_min_overlap=coalition_rho_verified,
    )
    projected_square_blind_to_coalition = byz_eval.projected_square_max_eig <= 1.0
    cross_column_caught_coalition = not byz_eval.accepted

    passed = (
        delsha_exact
        and sticky_re_enroll_blocked
        and clean_accept_count == 5
        and projected_square_blind_to_coalition
        and cross_column_caught_coalition
        and clean_overlap_premise_ok
        and coalition_overlap_premise_ok
        and clean_perturbation_premise_ok
        and clean_eval.overlap_certified
        and clean_eval.certified_bias_radius_cross < clean_eval.certified_bias_radius_square
    )
    return {
        "stage": "stage11b_byzantine_private_revocable_sv_pooling",
        "status": "PASS" if passed else "FAIL",
        "pool_dim_D": D_pool,
        "sketch_cols_k": k_cols,
        "clean_tenants": n_clean,
        "excised_tenants": n_excise,
        "byzantine_coalition_count_in_budget": n_byz,
        "delsha_exact_hot_eq_cold": delsha_exact,
        "sticky_tombstone_blocked": sticky_re_enroll_blocked,
        "clean_pool_accepted": clean_eval.accepted,
        "clean_pool_accepted_trials": f"{clean_accept_count}/5",
        "clean_sv_op_norm": round(clean_eval.cross_column_operator_norm, 4),
        "clean_eigvec_overlap_actual": round(clean_actual_overlap, 4),
        "clean_certified_rho_used": round(clean_rho_verified, 4),
        "clean_overlap_premise_verified": clean_overlap_premise_ok,
        "clean_perturbation_max_op_err": round(clean_perturbation_max_op_err, 4),
        "clean_perturbation_draws_verified": len(clean_perturbation_errs),
        "clean_perturbation_premise_verified": clean_perturbation_premise_ok,
        "coalition_eigvec_overlap_actual": round(coalition_actual_overlap, 4),
        "coalition_overlap_premise_verified": coalition_overlap_premise_ok,
        "byzantine_projected_sq_max_eig": round(byz_eval.projected_square_max_eig, 4),
        "byzantine_projected_sq_blind": projected_square_blind_to_coalition,
        "byzantine_sv_op_norm": round(byz_eval.cross_column_operator_norm, 4),
        "byzantine_cross_col_caught": cross_column_caught_coalition,
        "bias_radius_cross_vs_square": [
            round(clean_eval.certified_bias_radius_cross, 4),
            round(clean_eval.certified_bias_radius_square, 4),
        ],
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Stage 11C: Omitted-Sibling Store (D01), Ternary Tree & Zero-FN Covering Router (D02)
# =============================================================================


def run_stage11c_omitted_sibling_store_and_covering_router(*, qwen7b_hidden: np.ndarray) -> Dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(1001)
    # 1. Omitted-sibling block-anchor store on 256 quantized live Qwen2.5-7B vectors (16 blocks of 16)
    d_store = 16
    raw_q = np.rint(1000.0 + 3.0 * np.tanh(qwen7b_hidden[:, :d_store])).astype(np.int64)
    slots = np.vstack([raw_q + rng.integers(0, 4, size=raw_q.shape, dtype=np.int64) for _ in range(16)])
    store = OmittedSiblingBlockAnchorStore.cold_build(slots, branching=2, block_height=4)

    max_writes = 0
    slots_mod = slots.copy()
    for idx in (7, 42, 129, 255):
        rec = store.excise_slot(idx)
        max_writes = max(max_writes, rec.records_written)
        slots_mod[idx] = 0
    cold_store = OmittedSiblingBlockAnchorStore.cold_build(slots_mod, branching=2, block_height=4)
    store_delsha_ok = store.canonical_sha256() == cold_store.canonical_sha256()
    # Measure actual maximum contrast signed bit-width on the excised fixture separately from analytical VI.1 bill (A18)
    max_abs_contrast = max(
        abs(val)
        for blk in store._contrasts
        for lvl in blk
        for node in lvl
        for sib in node
        for val in sib
    )
    measured_fixture_contrast_signed_bits = (max_abs_contrast.bit_length() + 1) if max_abs_contrast > 0 else 1
    bill = OmittedSiblingBlockAnchorStore.compare_vi1_bit_bill()
    opt_b = TernaryDifferenceCohortTree.optimal_immediate_branching(1_500_000_000)
    sync_epoch = TernaryDifferenceCohortTree.synchronized_epoch_rewrites_per_deletion(
        1_500_000_000, deletion_rate_lambda=1e6, latency_window_tau=1.0, branching=3
    )

    # 2. Canonical Zero-FN / Zero-FP single-read covering router on deterministic random orthogonal 3D projection
    from fractions import Fraction

    d_in = int(qwen7b_hidden.shape[1])
    P3, _ = np.linalg.qr(rng.normal(0.0, 1.0, size=(d_in, 3)), mode="reduced")
    emb3 = qwen7b_hidden @ P3
    emb3 = emb3 / np.maximum(np.linalg.norm(emb3, axis=1, keepdims=True), 1e-12)
    keys3 = np.vstack([emb3 + rng.normal(0.0, 0.15, size=emb3.shape) for _ in range(6)])  # 96 skills
    rho = 0.22
    rho_sq_q = Fraction(rho) * Fraction(rho)
    router = CanonicalCoveringZeroFNRouter(intrinsic_dim=3, query_radius_rho=rho, locality_eps=1.0)
    cold_router = CanonicalCoveringZeroFNRouter(intrinsic_dim=3, query_radius_rho=rho, locality_eps=1.0)
    for i in range(72):
        router.enroll(f"sk_{i:03d}", keys3[i])
        cold_router.enroll(f"sk_{i:03d}", keys3[i])
    for i in range(72, 96):
        router.enroll(f"sk_{i:03d}", keys3[i])
    for i in range(72, 96):
        router.excise(f"sk_{i:03d}")
    router_delsha_ok = router.canonical_sha256() == cold_router.canonical_sha256()

    fn_count = 0
    fp_count = 0
    total_hits = 0
    keys_q = [tuple(Fraction(float(c)) for c in keys3[i]) for i in range(72)]
    for q_idx in range(200):
        q = keys3[q_idx % 72] + rng.normal(0.0, 0.12, size=3)
        q_frac = tuple(Fraction(float(c)) for c in q)
        hits, _ = router.query_single_read(q)
        hit_set = set(hits)
        exact_true_hits = {
            f"sk_{i:03d}"
            for i in range(72)
            if sum((keys_q[i][d] - q_frac[d]) ** 2 for d in range(3)) <= rho_sq_q
        }
        total_hits += len(exact_true_hits)
        if not exact_true_hits.issubset(hit_set):
            fn_count += 1
        if not hit_set.issubset(exact_true_hits):
            fp_count += 1

    # Explicit exact-boundary & outside-boundary probe (C04-08)
    b_rtr = CanonicalCoveringZeroFNRouter(intrinsic_dim=1, query_radius_rho=rho, locality_eps=1.0)
    b_rtr.enroll("origin", np.array([0.0]))
    exact_b_hit = "origin" in b_rtr.query_single_read(np.array([rho]))[0]
    outside_b_rejected = "origin" not in b_rtr.query_single_read(np.array([rho + 5e-13]))[0]

    pack_half = CanonicalCoveringZeroFNRouter.audit_packing_ratio(0.49, 1.0, ambient_dim=3)
    pack_sub_ico = CanonicalCoveringZeroFNRouter.audit_packing_ratio(0.90, 1.0, ambient_dim=3)
    pack_ico = CanonicalCoveringZeroFNRouter.audit_packing_ratio(0.952, 1.0, ambient_dim=3)
    pack_e8 = CanonicalCoveringZeroFNRouter.audit_packing_ratio(1.0, 1.0, ambient_dim=8)

    passed = (
        store_delsha_ok
        and max_writes <= 5
        and abs(bill["omitted_sibling_block_bits_per_scalar"] - 5.6875) < 1e-9
        and opt_b["optimal_branching_b"] == 3
        and opt_b["optimal_immediate_rewrites"] == 60
        and sync_epoch["synchronized_epoch_cost_S"] < 60.0
        and router_delsha_ok
        and fn_count == 0
        and fp_count == 0
        and exact_b_hit
        and outside_b_rejected
        and total_hits > 0
        and pack_half.guaranteed_single_bucket
        and (not pack_sub_ico.icosahedron_3d_warning)
        and pack_ico.icosahedron_3d_warning
        and pack_e8.max_survivors_certified == 241
    )
    return {
        "stage": "stage11c_omitted_sibling_store_and_covering_router",
        "status": "PASS" if passed else "FAIL",
        "omitted_sibling_max_writes": max_writes,
        "omitted_sibling_delsha_ok": store_delsha_ok,
        "measured_fixture_max_contrast_signed_bits": measured_fixture_contrast_signed_bits,
        "vi1_conditional_old_vs_new_bits_per_scalar": [
            round(bill["vi1_full_tree_bits_per_scalar"], 4),
            round(bill["omitted_sibling_block_bits_per_scalar"], 4),
        ],
        "vi1_old_vs_new_bits_per_scalar": [
            round(bill["vi1_full_tree_bits_per_scalar"], 4),
            round(bill["omitted_sibling_block_bits_per_scalar"], 4),
        ],
        "ternary_opt_b_and_rewrites": [opt_b["optimal_branching_b"], opt_b["optimal_immediate_rewrites"]],
        "binary_immediate_rewrites": opt_b["binary_immediate_rewrites"],
        "sync_epoch_cost_tau1s": round(sync_epoch["synchronized_epoch_cost_S"], 4),
        "covering_router_delsha_ok": router_delsha_ok,
        "covering_router_single_read_fn": fn_count,
        "covering_router_single_read_fp": fp_count,
        "covering_router_boundary_exact_ok": exact_b_hit and outside_b_rejected,
        "covering_router_true_hits_verified": total_hits,
        "packing_half_unique_bucket": pack_half.guaranteed_single_bucket,
        "packing_3d_icosahedron_warn": pack_ico.icosahedron_3d_warning,
        "packing_e8_max_survivors": pack_e8.max_survivors_certified,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Stage 11D: Fractional-Cover Generational Firewall & Linear Port Transport (D10)
# =============================================================================


def run_stage11d_fractional_cover_firewall_and_port_transport(
    *, qwen7b_hidden: np.ndarray, qwen05b_hidden: np.ndarray
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(1010)
    K_lanes, p_eff = 10000, 64
    R_ball, mu = 1.0, 0.17

    # Construct true 64-dim target delta directly from live Qwen2.5-7B hidden representation
    d7 = int(qwen7b_hidden.shape[1])
    d05 = int(qwen05b_hidden.shape[1])
    P64, _ = np.linalg.qr(rng.normal(0.0, 1.0, size=(d7, p_eff)), mode="reduced")
    theta = (qwen7b_hidden.mean(axis=0) @ P64)
    theta = 0.40 * theta / max(float(np.linalg.norm(theta)), 1e-12)

    fw = FractionalCoverGenerationalFirewall(
        num_teachers=K_lanes, effective_dim_p=p_eff, trust_radius_R=R_ball, target_mu=mu, target_eta=0.01
    )
    cert_disjoint, _ = fw.certify_cut(None)

    # Positive control: single merged checkpoint collapses C -> 1 and fails closed
    cert_collapsed, _ = fw.certify_cut([list(range(K_lanes))])
    collapse_blocked = False
    try:
        small_fw = FractionalCoverGenerationalFirewall(16, p_eff, R_ball, mu, 0.01)
        small_fw.fuse_generation_cut(
            np.tile(theta, (16, 1)), reachability_masks=[list(range(16))], fail_closed_on_collapse=True
        )
    except RuntimeError:
        collapse_blocked = True

    # Live 10,000-lane single input-private cut at mu = 0.17 (simulated disjoint lanes around public target theta)
    # Measure 16-draw empirical RMS against the bounded weighted mean (C01-31 / C04-10)
    teacher_deltas = theta[None, :] + rng.normal(0.0, 0.02, size=(K_lanes, p_eff))
    true_weighted_mean = np.mean(teacher_deltas, axis=0)
    sq_errs_target = []
    sq_errs_mean = []
    for _ in range(16):
        rel = fw.fuse_generation_cut(teacher_deltas, reachability_masks=None, rng=rng)
        sq_errs_target.append(float(np.sum((rel.fused_delta - theta) ** 2)) / (R_ball ** 2))
        sq_errs_mean.append(float(np.sum((rel.fused_delta - true_weighted_mean) ** 2)) / (R_ball ** 2))
    empirical_rms_over_R = math.sqrt(float(np.mean(sq_errs_mean)))
    empirical_rms_vs_theta = math.sqrt(float(np.mean(sq_errs_target)))

    # Linear feature-port algebraic consistency check on Qwen2.5-7B (d7) -> Qwen2.5-0.5B (d05)
    # Require nondegenerate training targets & mapped outputs so T == 0 cannot vacuously pass (A19)
    train_target_norm = float(np.linalg.norm(qwen05b_hidden[:8]))
    T_port = (qwen05b_hidden[:8].T @ np.linalg.pinv(qwen7b_hidden[:8].T)).astype(np.float64)
    t_port_norm = float(np.linalg.norm(T_port))
    transporter = LinearPortGenerationTransporter(T_port)
    ys = rng.normal(0.0, 1.0, size=(qwen7b_hidden.shape[0], 8))
    hot_tr = transporter.transport_statistics(
        count=int(qwen7b_hidden.shape[0]),
        sum_x=np.sum(qwen7b_hidden, axis=0),
        sum_xxT=qwen7b_hidden.T @ qwen7b_hidden,
        sum_xyT=qwen7b_hidden.T @ ys,
    )
    cold_x = qwen7b_hidden @ T_port.T
    mapped_norm = float(np.linalg.norm(cold_x))
    port_nondegenerate = (train_target_norm > 1e-6) and (t_port_norm > 1e-6) and (mapped_norm > 1e-6)
    port_sum_max_diff = float(np.max(np.abs(hot_tr["sum_x_new"] - np.sum(cold_x, axis=0))))
    port_gram_max_diff = float(np.max(np.abs(hot_tr["sum_xxT_new"] - (cold_x.T @ cold_x))))
    port_xy_max_diff = float(np.max(np.abs(hot_tr["sum_xyT_new"] - (cold_x.T @ ys))))
    port_count_ok = hot_tr["count"] == int(qwen7b_hidden.shape[0])
    # Separate descriptive held-out target fit disclosure against qwen05b_hidden[8:] (no preregistered cutoff)
    heldout_pred = qwen7b_hidden[8:] @ T_port.T
    port_heldout_target_rms = float(np.sqrt(np.mean((heldout_pred - qwen05b_hidden[8:]) ** 2)))

    # Non-vacuous planetary d = 16,384 integer port deletion check: T(a + b) - T(b) == independent Python-int T(a) (C04-11)
    T_int = rng.integers(-2, 3, size=(32, 16384), dtype=np.int64)
    z_a = rng.integers(-10, 11, size=(16384,), dtype=np.int64)
    z_b = rng.integers(-10, 11, size=(16384,), dtype=np.int64)
    out_ab, _ = LinearPortGenerationTransporter.transport_integer_ledger(T_int, z_a + z_b)
    out_b, _ = LinearPortGenerationTransporter.transport_integer_ledger(T_int, z_b)
    out_hot_diff = out_ab - out_b
    out_cold, sha_cold = LinearPortGenerationTransporter.transport_integer_ledger(T_int, z_a)
    # Independent exact Python-int reference on z_a
    t_list = T_int.tolist()
    za_list = z_a.tolist()
    ref_py = [sum(ti * zj for ti, zj in zip(row, za_list)) for row in t_list]
    int_port_delsha_ok = (
        bool(np.array_equal(out_hot_diff, out_cold))
        and (out_cold.tolist() == ref_py)
        and any(v != 0 for v in ref_py)
    )

    passed = (
        (not cert_disjoint.collapse_detected)
        and cert_disjoint.affine_minimax_rms_over_R < 0.01
        and cert_disjoint.affine_min_mu_for_target_eta < 0.17
        and cert_collapsed.collapse_detected
        and cert_collapsed.single_checkpoint_rms_floor_over_R > 0.965
        and collapse_blocked
        and empirical_rms_over_R < 0.011
        and empirical_rms_vs_theta < 0.011
        and port_count_ok
        and port_nondegenerate
        and port_sum_max_diff < 1e-8
        and port_gram_max_diff < 1e-6
        and port_xy_max_diff < 1e-8
        and int_port_delsha_ok
    )
    return {
        "stage": "stage11d_fractional_cover_firewall_and_port_transport",
        "status": "PASS" if passed else "FAIL",
        "lanes_K": K_lanes,
        "effective_dim_p": p_eff,
        "mu": mu,
        "single_checkpoint_rms_floor_pct": round(100.0 * cert_collapsed.single_checkpoint_rms_floor_over_R, 2),
        "single_checkpoint_mu_min": round(cert_collapsed.affine_min_mu_for_target_eta, 2),
        "disjoint_10k_predicted_rms_pct": round(100.0 * cert_disjoint.affine_minimax_rms_over_R, 4),
        "disjoint_10k_empirical_rms_pct": round(100.0 * empirical_rms_over_R, 4),
        "disjoint_10k_empirical_rms_16draws_vs_theta_pct": round(100.0 * empirical_rms_vs_theta, 4),
        "disjoint_10k_mu_min": round(cert_disjoint.affine_min_mu_for_target_eta, 6),
        "collapse_guard_fail_closed": collapse_blocked,
        "port_migration_dims": f"{d7}->{d05}",
        "port_sum_max_diff": port_sum_max_diff,
        "port_gram_max_diff": port_gram_max_diff,
        "port_xy_max_diff": port_xy_max_diff,
        "port_heldout_target_rms": round(port_heldout_target_rms, 6),
        "d16384_integer_port_delsha_ok": int_port_delsha_ok,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Stage 11E: Compilation Feasibility (D04), Cone==Cold Watermark & Two-World (D08)
# =============================================================================


def run_stage11e_compilation_feasibility_and_two_world_audit(*, qwen7b_hidden: np.ndarray) -> Dict[str, Any]:
    t0 = time.perf_counter()
    # 1. V10-D04: two 128-pass programs on identical 8,192 records at mu=1.0, rho=1/64
    c_low = CompilationFeasibilityCertifier.evaluate_clocked_stripe(
        skill_dim_n=1, cohort_size_N=8192, mu=1.0, alignment_rho=0.015625, target_eta_rms=0.01
    )
    c_str = CompilationFeasibilityCertifier.evaluate_clocked_stripe(
        skill_dim_n=4096, cohort_size_N=8192, mu=1.0, alignment_rho=0.015625, target_eta_rms=0.01
    )
    s_raw_1_5b = CompilationFeasibilityCertifier.planetary_raw_capacity_bound(1_500_000_000, mu=1.0, alignment_rho=0.1)

    # 2. Single-region Cone == Cold served-view watermark erasure & eccentricity finality (require 8 rows -> 6 survivors, A20!)
    rep = ConeColdWatermarkReplica("us-east-1", max_propagation_delay_delta_hr=0.15, region_eccentricity=0.25)
    has_8_rows = int(qwen7b_hidden.shape[0]) >= 8 and bool(np.all(np.isfinite(qwen7b_hidden[:8])))
    n_facts = 8 if has_8_rows else int(qwen7b_hidden.shape[0])
    fact_vals = {f"fact_{i}": float(np.mean(qwen7b_hidden[i])) + float(i + 1) for i in range(n_facts)}
    for i in range(n_facts):
        rep.receive_event(1.0 + 0.01 * i, "GRANT", f"fact_{i}", fact_vals[f"fact_{i}"])
    rep.receive_event(1.10, "REVOKE", "fact_2", 0.0)
    rep.receive_event(1.12, "REVOKE", "fact_5", 0.0)
    wm_audit = rep.audit_cone_eq_cold(wall_clock_t=1.30)
    served_sum, served_live = rep.served_view_at(1.30)
    expected_keys = tuple(f"fact_{i}" for i in range(8) if i not in (2, 5))
    expected_sum = sum(fact_vals[k] for k in expected_keys) if has_8_rows else float("nan")
    erased_absent = ("fact_2" not in wm_audit.served_live_keys) and ("fact_5" not in wm_audit.served_live_keys)
    survivors_exact = (
        has_8_rows
        and (wm_audit.served_live_keys == expected_keys)
        and (len(served_live) == 6)
        and (abs(served_sum - expected_sum) <= 1e-12)
    )
    ecc_wait_ok = (not rep.can_execute_irrevocable_act(1.10, 1.30)) and rep.can_execute_irrevocable_act(1.10, 1.36)

    # 3. V10-D08 Balanced-Trade Closure Auditor on 3-switch 5-color cube + exact 6-state lift
    bt_add = BalancedTradeClosureAuditor.audit_table(3, [0, 1, 2, 3, 4, 5, 6, 7])
    bt_cube = BalancedTradeClosureAuditor.audit_table(3, [0, 1, 2, 3, 3, 2, 1, 4])
    lift = BalancedTradeClosureAuditor.three_switch_six_state_additive_lift()

    passed = (
        c_low.feasible_at_target_eta
        and c_low.minimax_relative_rms < 0.008
        and (not c_str.feasible_at_target_eta)
        and c_str.minimax_relative_rms > 0.40
        and s_raw_1_5b > 2.2e16
        and wm_audit.cone_equals_cold
        and erased_absent
        and survivors_exact
        and ecc_wait_ok
        and bool(bt_add["faithful_additive_recoding_exists"])
        and (not bool(bt_cube["faithful_additive_recoding_exists"]))
        and bt_cube["balanced_trade_obstruction_pair"] == (0, 7)
        and bool(lift["exact_lift_verified"])
    )
    return {
        "stage": "stage11e_compilation_feasibility_and_two_world_audit",
        "status": "PASS" if passed else "FAIL",
        "d04_low_rank_rms_pct": round(100.0 * c_low.minimax_relative_rms, 4),
        "d04_low_rank_feasible_1pct": c_low.feasible_at_target_eta,
        "d04_striped_rms_pct": round(100.0 * c_str.minimax_relative_rms, 4),
        "d04_striped_feasible_1pct": c_str.feasible_at_target_eta,
        "cone_eq_cold_served_watermark": wm_audit.cone_equals_cold,
        "served_view_survivor_count": len(served_live),
        "served_view_erased_keys_absent": erased_absent,
        "eccentricity_finality_gate_ok": ecc_wait_ok,
        "d08_additive_cube_passed": bool(bt_add["faithful_additive_recoding_exists"]),
        "d08_three_switch_obstruction_caught": not bool(bt_cube["faithful_additive_recoding_exists"]),
        "d08_six_state_additive_lift_exact": bool(lift["exact_lift_verified"]),
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Master Runner
# =============================================================================


def run_benchmark(
    *,
    live_cuda: bool = False,
    model_7b: str = "Qwen/Qwen2.5-7B-Instruct",
    model_05b: str = "Qwen/Qwen2.5-0.5B",
    cache_dir: Optional[str] = None,
) -> Dict[str, Any]:
    t_total = time.perf_counter()
    hw: Dict[str, Any] = {
        "python": platform.python_version(),
        "numpy": str(np.__version__),
    }
    peak_vram_gib = 0.0

    prompts = [
        f"Planetary continual learning audit record {i:02d} under exact two-world unlearning."
        for i in range(16)
    ]

    if live_cuda:
        import torch  # type: ignore[import-not-found]
        from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

        if not torch.cuda.is_available():
            raise RuntimeError("live_cuda=True requested but CUDA is unavailable.")
        torch.cuda.reset_peak_memory_stats()
        hw.update(
            {
                "gpu_name": str(torch.cuda.get_device_name(0)),
                "cuda": str(torch.version.cuda),
                "torch": str(torch.__version__),
            }
        )
        tok7 = AutoTokenizer.from_pretrained(model_7b, cache_dir=cache_dir)
        if tok7.pad_token is None:
            tok7.pad_token = tok7.eos_token
        m7 = AutoModelForCausalLM.from_pretrained(
            model_7b,
            torch_dtype=torch.bfloat16,
            device_map="auto",
            cache_dir=cache_dir,
        )
        m7.eval()
        qwen7b_hidden = _extract_qwen_states(m7, tok7, prompts)
        peak_vram_gib = max(peak_vram_gib, float(torch.cuda.max_memory_allocated()) / (1024.0 ** 3))
        del m7, tok7
        torch.cuda.empty_cache()

        tok05 = AutoTokenizer.from_pretrained(model_05b, cache_dir=cache_dir)
        if tok05.pad_token is None:
            tok05.pad_token = tok05.eos_token
        m05 = AutoModelForCausalLM.from_pretrained(
            model_05b,
            torch_dtype=torch.bfloat16,
            device_map="auto",
            cache_dir=cache_dir,
        )
        m05.eval()
        qwen05b_hidden = _extract_qwen_states(m05, tok05, prompts)
        peak_vram_gib = max(peak_vram_gib, float(torch.cuda.max_memory_allocated()) / (1024.0 ** 3))
        del m05, tok05
        torch.cuda.empty_cache()
    else:
        rng = np.random.default_rng(20261100)
        qwen7b_hidden = rng.normal(size=(16, 512))
        qwen05b_hidden = rng.normal(size=(16, 128))

    stages = {
        "stage11a_precision_banded_accrual_and_toeplitz": run_stage11a_precision_banded_accrual_and_toeplitz(
            qwen7b_hidden=qwen7b_hidden
        ),
        "stage11b_byzantine_private_revocable_sv_pooling": run_stage11b_byzantine_private_revocable_sv_pooling(
            qwen7b_hidden=qwen7b_hidden
        ),
        "stage11c_omitted_sibling_store_and_covering_router": run_stage11c_omitted_sibling_store_and_covering_router(
            qwen7b_hidden=qwen7b_hidden
        ),
        "stage11d_fractional_cover_firewall_and_port_transport": run_stage11d_fractional_cover_firewall_and_port_transport(
            qwen7b_hidden=qwen7b_hidden, qwen05b_hidden=qwen05b_hidden
        ),
        "stage11e_compilation_feasibility_and_two_world_audit": run_stage11e_compilation_feasibility_and_two_world_audit(
            qwen7b_hidden=qwen7b_hidden
        ),
    }
    if live_cuda:
        import torch  # type: ignore[import-not-found]

        peak_vram_gib = max(peak_vram_gib, float(torch.cuda.max_memory_allocated()) / (1024.0 ** 3))
    all_passed = all(s["status"] == "PASS" for s in stages.values())
    tree_sha = compute_engine_source_tree_sha256()

    manifest = {
        "schema": "jubilee_v100_stage11_manifest_v1",
        "version": "10.0.0",
        "engine_source_tree_sha256": tree_sha,
        "models": {"primary_7b": model_7b, "secondary_05b": model_05b} if live_cuda else {"mode": "dry_run_cpu"},
        "stage_keys": list(stages.keys()),
    }
    manifest_sha = sha256_bytes(canonical_json_bytes(manifest))

    payload = {
        "schema": "jubilee_v100_stage11_payload_v1",
        "version": "10.0.0",
        "epistemic_tag": "EMPIRICAL_ON_SILICON_A100" if live_cuda else "OFFLINE_CPU_DRY_RUN",
        "engine_source_tree_sha256": tree_sha,
        "manifest_sha256": manifest_sha,
        "hardware": hw,
        "peak_vram_gib": round(peak_vram_gib, 3),
        "peak_vram_gb": round(peak_vram_gib * (1024.0 ** 3) / 1e9, 3),
        "total_elapsed_seconds": round(time.perf_counter() - t_total, 3),
        "all_stages_passed": all_passed,
        "stages": stages,
    }
    envelope = _sign_envelope(payload, live_cuda=live_cuda)
    return {"envelope": envelope, "manifest": manifest}
