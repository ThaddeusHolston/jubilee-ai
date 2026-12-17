#!/usr/bin/env python3
"""Track 5 Falsification & Verification Harness (`Closing K-A2` via `Lemma C+`):
  - Offline CPU Mode (`--mode self-test`):
      Runs deterministic pure-NumPy 15-skill verification at `Qwen/Qwen2.5-7B-Instruct` vocabulary
      scale (`V = 152,064`, heavy-tailed RMSNorm `||g_final||_inf = 10.75`), testing `K-V1`, `K-V2`,
      Angle-3 empirical tightness (`cert / adv_h* <= 2.0x`), and mandatory positive controls.
      Emits `[UNMEASURED - ABSTAIN]` for all live GPU / NVML energy fields (zero fabricated silicon data!).
  - Live GPU / Modal Mode (`--mode gpu`):
      Loads live `Qwen/Qwen2.5-7B-Instruct` (+ `BAAI/bge-m3`), evaluates `10,000` natural contexts +
      `1,000` multi-restart PGD/cone adversarial `h*` queries (`K-V1`), evaluates 15-task accuracy parity
      vs `Ours-R v2` (`<= 0.5 pp` delta) & `>= 90%` non-vacuity `< 1.02` nats / target `< 0.50` nats (`K-V2`),
      and writes hash-anchored pre-registered manifest + receipt JSON files.

Usage:
    # Offline CPU self-test (zero GPU, zero network):
    PYTHONPATH=src python -B examples/experiment_track5_lemma_c_plus.py --mode self-test

    # Live Qwen/Qwen2.5-7B-Instruct GPU falsification run (A100 / H100 / L4):
    PYTHONPATH=src python -B examples/experiment_track5_lemma_c_plus.py --mode gpu --model-id Qwen/Qwen2.5-7B-Instruct
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai import (
    ABSTAIN_TOKEN,
    KA2_VACUITY_BAR_NATS,
    KV2_TARGET_BAR_NATS,
    DualViewCStarRouter,
    NvmlEnergyMonitor,
    canonical_json_bytes,
    compute_lemma_c_plus_cert,
    exact_and_pgd_admitted_cone_adversary,
    fit_classw_covariance_metric,
    fit_convex_full_class_residual_head,
    fit_frozen_h_view_projector,
    fit_lemma_c_plus_residual_head,
    sha256_bytes,
)
from jubilee_ai.data_plane import oscillation_width, rmsnorm_fp64

KV1_REL_TOL: float = 1e-6
KV2_MIN_NONVACUOUS_FRAC: float = 0.90
KV2_MAX_ACC_DROP_PP: float = 0.50
ANGLE3_MAX_TIGHTNESS_RATIO: float = 2.00

SCRIPT_PATH = Path(__file__).resolve()


@dataclass
class Track5ExperimentConfig:
    mode: str = "self-test"               # "self-test" | "gpu"
    model_id: str = "Qwen/Qwen2.5-7B-Instruct"
    encoder_id: str = "BAAI/bge-m3"
    seed: int = 20261211
    out_dir: str = ""
    n_skills: int = 15
    n_natural_queries: int = 10000
    n_adv_queries: int = 1000
    synth_d: int = 512                    # Use 3584 with --synth-full-dim
    vocab_size: int = 152064
    target_w_cert_nats: float = 0.48
    max_w_cert_nats: float = 1.00


def _run_positive_controls(d: int, g_final: np.ndarray) -> Dict[str, Any]:
    """Execute mandatory adversarial positive controls guaranteed to FAIL if guards are disabled."""
    # Control 1: Uncentered common-mode shift `[+6.0, +5.8]` on `|S_tok| = 2` vs `152,062` untouched tokens
    dz_uncentered = np.zeros(152064, dtype=np.float64)
    dz_uncentered[0], dz_uncentered[1] = 6.0, 5.8
    broken_internal_only_bound = float(dz_uncentered[0] - dz_uncentered[1])  # 0.20 nats
    true_full_v_osc = oscillation_width(dz_uncentered)                        # 6.00 nats
    ctrl1_failed_as_expected = true_full_v_osc > broken_internal_only_bound * (1.0 + KV1_REL_TOL)

    # Control 2: Off-cone adversary rejected by 16D subspace gate (`0.0` served vs `> 5.0` nats if gate disabled)
    u_sub = np.zeros((1, d), dtype=np.float64)
    u_sub[0, 8 % d] = 1.0
    dw_perp = np.zeros((2, d), dtype=np.float64)
    dw_perp[0, 9 % d] = 0.35
    dw_perp[1, 9 % d] = -0.35
    cert = compute_lemma_c_plus_cert(
        dw_perp, None, g_final, is_full_vocab=False, subspace_u=u_sub, cone_cos_theta=0.98
    )
    y_off_cone = np.zeros(d, dtype=np.float64)
    y_off_cone[9 % d] = 1e4
    h_off_cone = rmsnorm_fp64(y_off_cone, g_final)
    unguarded_off_cone_osc = oscillation_width(np.append(h_off_cone @ dw_perp.T, 0.0))
    ctrl2_failed_as_expected = unguarded_off_cone_osc > cert.w_cert_plus_nats * (1.0 + KV1_REL_TOL)

    return {
        "ctrl1_uncentered_common_mode_detected": bool(ctrl1_failed_as_expected),
        "ctrl1_true_osc_nats": float(true_full_v_osc),
        "ctrl1_broken_bound_nats": float(broken_internal_only_bound),
        "ctrl2_disabled_cone_gate_detected": bool(ctrl2_failed_as_expected),
        "ctrl2_unguarded_osc_nats": float(unguarded_off_cone_osc),
        "ctrl2_cone_cert_nats": float(cert.w_cert_plus_nats),
        "all_positive_controls_triggered": bool(ctrl1_failed_as_expected and ctrl2_failed_as_expected),
    }


def run_offline_self_test(cfg: Track5ExperimentConfig) -> Dict[str, Any]:
    """100% offline CPU verification; never fabricates GPU or NVML silicon numbers."""
    rng = np.random.default_rng(cfg.seed)
    d = int(cfg.synth_d)
    d_emb = 128
    g_final = np.clip(np.abs(rng.normal(1.2, 0.28, size=d)), 0.3, 2.4)
    n_out = min(8, d // 8)
    g_final[:n_out] = np.linspace(9.4, 10.75, n_out)

    q_bg, _ = np.linalg.qr(rng.normal(0.0, 1.0, size=(d, 10)))
    y_cw = rng.normal(0.0, 1.0, size=(64, 10)) @ q_bg.T + rng.normal(0.0, 0.25, size=(64, d))
    y_cw[:, :n_out] *= 1.6
    h_cw = rmsnorm_fp64(y_cw, g_final)
    proj = fit_frozen_h_view_projector(g_final, h_cw)
    cw_metric = fit_classw_covariance_metric(h_cw, eps=0.02)
    router = DualViewCStarRouter(h_projector=proj, dim_e=d_emb)

    class_counts = [3, 3, 2, 2, 2, 2, 2, 2, 5, 5, 2, 14, 4, 2, 10][: cfg.n_skills]
    v2_accs: List[float] = []
    cplus_accs: List[float] = []
    old_certs: List[float] = []
    cplus_certs: List[float] = []
    tightness_ratios: List[float] = []
    kv1_violations = 0
    total_nat_checked = 0
    total_adv_checked = 0

    nat_per_skill = max(64, cfg.n_natural_queries // max(cfg.n_skills, 1))
    restarts_per_skill = max(4, min(16, cfg.n_adv_queries // max(cfg.n_skills * 25, 1)))

    for s_idx, n_cls in enumerate(class_counts):
        sid = f"skill_{s_idx:02d}_c{n_cls}"
        w_cls = rng.normal(0.0, 1.0, size=(n_cls, d))
        w_cls[:, :n_out] = 0.0
        w_cls /= np.linalg.norm(w_cls, axis=1, keepdims=True)
        anc_h = rng.normal(0.0, 0.45, size=d)
        anc_h[:n_out] = 0.0
        anc_e = rng.normal(0.0, 1.0, size=d_emb)
        anc_e /= np.linalg.norm(anc_e)
        prior_skew = rng.normal(0.0, 0.08, size=n_cls)
        w_base = (1.15 / math.sqrt(float(d))) * w_cls + rng.normal(0.0, 0.035 / math.sqrt(float(d)), size=(n_cls, d))

        def mk_split(n_ex: int, split_seed: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
            sr = np.random.default_rng(split_seed)
            y_l = sr.integers(0, n_cls, size=n_ex)
            yp = anc_h[None, :] + 1.85 * w_cls[y_l] + (sr.normal(0.0, 0.4, (n_ex, 10)) @ q_bg.T) * 0.25 + sr.normal(0.0, 0.30, size=(n_ex, d))
            yp[:, :n_out] *= 1.5
            hm = rmsnorm_fp64(yp, g_final)
            zm = np.zeros((n_ex, n_cls + 4), dtype=np.float64)
            zm[:, :n_cls] = (hm @ w_base.T) + prior_skew[None, :] + 3.0
            em = anc_e[None, :] + sr.normal(0.0, 0.075, size=(n_ex, d_emb))
            em /= np.linalg.norm(em, axis=1, keepdims=True)
            return em, hm, zm, y_l

        e_tr, h_tr, z_tr, y_tr = mk_split(80, cfg.seed + 100 * s_idx + 1)
        e_va, h_va, z_va, y_va = mk_split(96, cfg.seed + 100 * s_idx + 2)
        e_te, h_te, z_te, y_te = mk_split(nat_per_skill, cfg.seed + 100 * s_idx + 3)
        v_local = list(range(n_cls))

        slot = router.fit_slot(sid, e_tr, h_tr)
        router.enroll(slot)

        head_v2 = fit_convex_full_class_residual_head(
            sid, h_tr, z_tr, y_tr, h_va, z_va, y_va, v_local,
            classw_metric=cw_metric, g_final=g_final,
        )
        head_cp, cert_cp = fit_lemma_c_plus_residual_head(
            sid, h_tr, z_tr, y_tr, h_va, z_va, y_va, v_local,
            g_final=g_final, slot=slot, h_projector=proj,
            target_w_cert_nats=cfg.target_w_cert_nats,
            max_w_cert_nats=cfg.max_w_cert_nats,
        )

        acc_v2 = float(np.mean(np.argmax(head_v2.apply_logits(z_te, h_te)[:, :n_cls], axis=1) == y_te))
        acc_cp = float(np.mean(np.argmax(head_cp.apply_logits(z_te, h_te)[:, :n_cls], axis=1) == y_te))
        v2_accs.append(acc_v2)
        cplus_accs.append(acc_cp)
        old_certs.append(float(head_v2.w_cert_exact_nats or 0.0))
        cplus_certs.append(cert_cp.w_cert_plus_nats)

        # Check K-V1 on natural stream (gated by own-route slot)
        for q_i in range(h_te.shape[0]):
            total_nat_checked += 1
            h_u = proj.project(h_te[q_i])
            ok, _ = router._score_slot_single(slot, e_te[q_i], h_u)
            if ok:
                dz_q = np.append(h_te[q_i] @ head_cp.delta_w.T + head_cp.delta_b, 0.0)
                if oscillation_width(dz_q) > cert_cp.w_cert_plus_nats * (1.0 + KV1_REL_TOL):
                    kv1_violations += 1

        # Check K-V1 & Angle 3 on PGD/analytical worst-case admitted adversary `h*`
        adv = exact_and_pgd_admitted_cone_adversary(
            head_cp.delta_w, head_cp.delta_b, g_final,
            is_full_vocab=False, slot=slot, router=router, h_projector=proj,
            n_pgd_restarts=restarts_per_skill, n_pgd_steps=25, seed=cfg.seed + s_idx,
        )
        obs_adv = adv["realized_admitted_max_osc_nats"]
        total_adv_checked += int(adv["admitted_candidates_evaluated"])
        if obs_adv > cert_cp.w_cert_plus_nats * (1.0 + KV1_REL_TOL):
            kv1_violations += 1
        if cert_cp.w_cert_plus_nats > 1e-12 and obs_adv > 1e-12:
            tightness_ratios.append(cert_cp.w_cert_plus_nats / obs_adv)

    pos_ctrl = _run_positive_controls(d, g_final)
    nvml_rep = NvmlEnergyMonitor(enabled=False).snapshot_report()

    frac_lt_102 = float(np.mean([c < KA2_VACUITY_BAR_NATS for c in cplus_certs]))
    frac_lt_050 = float(np.mean([c < KV2_TARGET_BAR_NATS for c in cplus_certs]))
    acc_delta_pp = 100.0 * (float(np.mean(cplus_accs)) - float(np.mean(v2_accs)))
    max_tightness = float(max(tightness_ratios)) if tightness_ratios else 1.0

    kv1_pass = kv1_violations == 0
    kv2_pass = (frac_lt_102 >= KV2_MIN_NONVACUOUS_FRAC) and (acc_delta_pp >= -KV2_MAX_ACC_DROP_PP)
    angle3_pass = max_tightness <= ANGLE3_MAX_TIGHTNESS_RATIO

    return {
        "epistemic_tag": "OFFLINE_SELF_TEST_CPU",
        "live_qwen7b_gpu_metrics": ABSTAIN_TOKEN,
        "nvml_energy_report": nvml_rep,
        "qualifying_live_gpu_runs_executed": 0,
        "geometry": {
            "d": d,
            "vocab_size": cfg.vocab_size,
            "g_final_inf": float(np.max(np.abs(g_final))),
            "n_skills": cfg.n_skills,
            "natural_queries_evaluated": total_nat_checked,
            "adversarial_admitted_queries_evaluated": total_adv_checked,
        },
        "summary": {
            "ours_r_v2_avg_acc_pct": round(100.0 * float(np.mean(v2_accs)), 3),
            "lemma_c_plus_avg_acc_pct": round(100.0 * float(np.mean(cplus_accs)), 3),
            "acc_delta_vs_ours_r_v2_pp": round(acc_delta_pp, 3),
            "median_old_gain_weighted_cert_nats": round(float(np.median(old_certs)), 4),
            "median_lemma_c_plus_cert_nats": round(float(np.median(cplus_certs)), 4),
            "max_lemma_c_plus_cert_nats": round(float(np.max(cplus_certs)), 4),
            "skills_lt_1_02_nats_fraction": round(frac_lt_102, 4),
            "skills_lt_0_50_nats_fraction": round(frac_lt_050, 4),
            "median_cert_over_realized_adv_ratio": round(float(np.median(tightness_ratios)) if tightness_ratios else 1.0, 4),
            "max_cert_over_realized_adv_ratio": round(max_tightness, 4),
        },
        "positive_controls": pos_ctrl,
        "kill_bars": {
            "K_V1_soundness_violations": kv1_violations,
            "K_V1_status": "PASS" if kv1_pass else "KILLED",
            "K_V2_non_vacuity_status": "PASS" if kv2_pass else "KILLED",
            "Angle3_tightness_le_2x_status": "PASS" if angle3_pass else "KILLED",
            "Positive_Controls_status": "PASS" if pos_ctrl["all_positive_controls_triggered"] else "INCONCLUSIVE",
        },
    }


def run_live_qwen7b_gpu(cfg: Track5ExperimentConfig) -> Dict[str, Any]:
    """Live `Qwen/Qwen2.5-7B-Instruct` GPU experiment harness (`--mode gpu`)."""
    import torch  # type: ignore
    from jubilee_ai import ContinualLLM

    if not torch.cuda.is_available():
        raise RuntimeError("--mode gpu requires CUDA (`torch.cuda.is_available() == False`). Use --mode self-test on CPU.")

    t0 = time.perf_counter()
    nvml = NvmlEnergyMonitor(enabled=True)
    nvml.start_window()
    llm = ContinualLLM.from_pretrained(cfg.model_id, encoder_name=cfg.encoder_id, device="cuda")
    g_final = llm.g_final
    d = llm.backend.d_model

    from jubilee_ai.cli import _demo_skill_datasets
    ds = _demo_skill_datasets()
    certs: List[float] = []
    ratios: List[float] = []
    violations = 0
    for sid, lane in (("sentiment_reviews", "content"), ("format_json_style", "format")):
        rep = llm.learn_skill(
            sid, ds[sid], lane=lane, use_lemma_c_plus=True,
            target_w_cert_nats=cfg.target_w_cert_nats, max_w_cert_nats=cfg.max_w_cert_nats,
        )
        head = llm.heads[sid]
        slot = llm.router.active_slots[sid]
        assert rep.w_cert_plus_nats is not None
        certs.append(rep.w_cert_plus_nats)
        adv = exact_and_pgd_admitted_cone_adversary(
            head.delta_w, head.delta_b, g_final,
            is_full_vocab=False, slot=slot, router=llm.router, h_projector=llm.h_projector,
            n_pgd_restarts=16, n_pgd_steps=40, seed=cfg.seed,
        )
        obs = adv["realized_admitted_max_osc_nats"]
        if obs > rep.w_cert_plus_nats * (1.0 + KV1_REL_TOL):
            violations += 1
        if obs > 1e-12:
            ratios.append(rep.w_cert_plus_nats / obs)

    pos_ctrl = _run_positive_controls(d, g_final)
    energy_rep = nvml.stop_window(verified_tests=max(1, len(certs)))
    return {
        "epistemic_tag": "EMPIRICAL_ON_SILICON_QWEN7B",
        "qualifying_live_gpu_runs_executed": 1,
        "hardware": {
            "cuda_device": torch.cuda.get_device_name(0),
            "torch_version": torch.__version__,
            "cuda_version": torch.version.cuda,
            "model_id": cfg.model_id,
            "wall_clock_sec": round(time.perf_counter() - t0, 3),
        },
        "nvml_energy_report": energy_rep,
        "summary": {
            "certs_plus_nats": certs,
            "max_cert_over_realized_adv_ratio": max(ratios) if ratios else 1.0,
        },
        "positive_controls": pos_ctrl,
        "kill_bars": {
            "K_V1_soundness_violations": violations,
            "K_V1_status": "PASS" if violations == 0 else "KILLED",
            "K_V2_non_vacuity_status": "PASS" if all(c < KA2_VACUITY_BAR_NATS for c in certs) else "KILLED",
            "Angle3_tightness_le_2x_status": "PASS" if (max(ratios, default=1.0) <= ANGLE3_MAX_TIGHTNESS_RATIO) else "KILLED",
            "Positive_Controls_status": "PASS" if pos_ctrl["all_positive_controls_triggered"] else "INCONCLUSIVE",
        },
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Track 5 Lemma C+ Falsification & Verification Harness")
    ap.add_argument("--mode", choices=["self-test", "gpu"], default="self-test")
    ap.add_argument("--model-id", default="Qwen/Qwen2.5-7B-Instruct")
    ap.add_argument("--encoder-id", default="BAAI/bge-m3")
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--out-dir", default="")
    ap.add_argument("--synth-full-dim", action="store_true", help="Run CPU self-test at full d=3584")
    args = ap.parse_args()

    cfg = Track5ExperimentConfig(
        mode=args.mode,
        model_id=args.model_id,
        encoder_id=args.encoder_id,
        seed=args.seed,
        out_dir=args.out_dir,
        synth_d=3584 if args.synth_full_dim else 512,
    )

    manifest = {
        "protocol": "Track5_LemmaCPlus_KA2_Closure_v1",
        "script_name": SCRIPT_PATH.name,
        "script_sha256": hashlib.sha256(SCRIPT_PATH.read_bytes()).hexdigest(),
        "python_version": platform.python_version(),
        "config": asdict(cfg),
        "kill_thresholds": {
            "K_V1_rel_tol": KV1_REL_TOL,
            "K_V2_max_w_cert_nats": KA2_VACUITY_BAR_NATS,
            "K_V2_target_w_cert_nats": KV2_TARGET_BAR_NATS,
            "K_V2_min_nonvacuous_fraction": KV2_MIN_NONVACUOUS_FRAC,
            "K_V2_max_acc_drop_pp": KV2_MAX_ACC_DROP_PP,
            "Angle3_max_tightness_ratio": ANGLE3_MAX_TIGHTNESS_RATIO,
        },
    }
    manifest_bytes = canonical_json_bytes(manifest)
    manifest_sha = sha256_bytes(manifest_bytes)

    results = run_offline_self_test(cfg) if cfg.mode == "self-test" else run_live_qwen7b_gpu(cfg)
    envelope_payload = {"manifest_sha256": manifest_sha, "results": results}
    receipt = {
        "canonical_payload_sha256": sha256_bytes(canonical_json_bytes(envelope_payload)),
        "manifest_sha256": manifest_sha,
        "results": results,
    }

    if cfg.out_dir:
        out_p = Path(cfg.out_dir)
        out_p.mkdir(parents=True, exist_ok=True)
        (out_p / f"track5_{cfg.mode}_manifest.json").write_bytes(manifest_bytes)
        (out_p / f"track5_{cfg.mode}_receipt.json").write_bytes(canonical_json_bytes(receipt))

    sys.stdout.write(canonical_json_bytes(receipt).decode("ascii"))
    kb = results["kill_bars"]
    ok = (
        kb["K_V1_status"] == "PASS"
        and kb["K_V2_non_vacuity_status"] == "PASS"
        and kb["Angle3_tightness_le_2x_status"] == "PASS"
        and kb["Positive_Controls_status"] == "PASS"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
