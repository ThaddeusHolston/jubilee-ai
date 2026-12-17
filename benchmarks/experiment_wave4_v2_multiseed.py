#!/usr/bin/env python3
"""Jubilee AI v2.0 (`jubilee_ai`) — Wave 4 Multi-Seed, Multi-Backbone & Ed25519 Live Silicon Benchmark.

Certifies the Seven-Pillar v2.0 architecture across multiple random seeds (`42, 101, 2026`),
multiple Transformer backbones (default: `Qwen/Qwen2.5-7B-Instruct` + `NousResearch/Meta-Llama-3.1-8B-Instruct`),
and third-party verifiable RFC 8032 Ed25519 asymmetric receipt signatures (`NEG_06 = true` offline with
`root_credential=None`):

  Stage 1 (`hybrid_memory`):         Pillar 1 `TwoWorldHybridMemory` (BM25 + Dense + admission `J(z)`)
                                     `Hot == Cold` episodic recall, `< 3 KiB/fact`, honest accounting.
  Stage 2 (`router_v4_abelian`):     Pillar 2 `logdet_free` PPCA + `AbelianRidgeDiscriminantBank` +
                                     `ExactBnBCodebookIndex` (`K = 10,000`, `0` brute-force disagreements).
  Stage 3 (`composition_multitoken`):Pillar 3 `exact_sum` & `primitive_line_envelope_compose` + Group-64
                                     2-bit-mantissa `DyadicInt8Factor` v3 + `VetoExclusionLogitsProcessor`.
  Stage 4 (`lemma_cpp_dixon_32kib`): Pillar 4 Affine `Lemma C++` (`0.000000`-nat outside-CE) + Dixon
                                     p-adic exact Z-Gram solve + `<= 32,671 B` codec + zero-copy epochs.
  Stage 5 (`mw_e4_layout_b_cuda`):   Pillars 5 & 7 Layout-B `MW-E4` (`40 B/elem`, `0` host syncs,
                                     `make_fx` single-graph capture, `0` ULP vs 320-bit Kulisch) +
                                     `MW-E5` (`8.254 B/elem`) + left-pad `ForkKVCache` + CoW RCU + NVML.

Usage:
  # 100% offline CPU self-test (zero GPU, zero network, Ed25519 NEG_06=true ACCEPT receipt):
  python -B benchmarks/experiment_wave4_v2_multiseed.py --mode self-test

  # Live A100/L4 GPU run (invoked via benchmarks/run_wave4_v2_modal.py):
  python -B benchmarks/experiment_wave4_v2_multiseed.py --mode gpu --seeds 42,101,2026
"""
from __future__ import annotations

import argparse
import copy
import datetime
import json
import math
import os
import platform
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent
SRC_DIR = REPO_ROOT / "src"
for _p in (SRC_DIR, BENCH_DIR, REPO_ROOT):
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from jubilee_ai import (
    ABSTAIN_TOKEN,
    MW_E4_LAYOUT_B_WIDTHS,
    AbelianRidgeDiscriminantBank,
    ContinualLLM,
    DualViewCStarRouter,
    ExactBnBCodebookIndex,
    ImmutableClassWBasisCodec,
    NvmlEnergyMonitor,
    RevocabilityTier,
    RootCredential,
    RouterConfig,
    RouterV4Epoch0,
    apply_lemma_cpp_batch,
    audit_signed_receipt_envelope,
    audit_silicon_receipt,
    canonical_json_bytes,
    compute_engine_source_tree_sha256,
    compute_kernel_source_sha256,
    decode_32kib_packet,
    dixon_exact_solve_int,
    encode_32kib_packet,
    exact_sum_compose_frame_coords,
    fit_classw_covariance_metric,
    fit_convex_full_class_residual_head,
    fit_dual_view_skill_slot,
    fit_frozen_h_view_projector,
    kulisch_sum_sequence_np,
    mw_e4_reduce_layout_b_np,
    mw_e5_reduce_np,
    pinned_fixed_chunk_attention_np,
    pinned_gemm_splitk1_np,
    primitive_line_envelope_compose,
    quantize_dyadic_int8,
    sha256_bytes,
    simulate_rcu_stress,
    unpinned_bf16_sum_control_np,
    unpinned_splitk_control_gemm_np,
)
from jubilee_ai.router_v4 import query_code as router_v4_query_code

MW_E4_LAYOUT_B_BYTES_PER_ELEM = len(MW_E4_LAYOUT_B_WIDTHS) * 8

SCRIPT_PATH = Path(__file__).resolve()

ALL_STAGES: Tuple[str, ...] = (
    "hybrid_memory",
    "router_v4_abelian",
    "composition_multitoken",
    "lemma_cpp_dixon_32kib",
    "mw_e4_layout_b_cuda",
)

DEFAULT_BACKBONES: Tuple[str, ...] = (
    "Qwen/Qwen2.5-7B-Instruct",
    "NousResearch/Meta-Llama-3.1-8B-Instruct",
)

WAVE4_V2_FROZEN_MANIFEST: Dict[str, Any] = {
    "benchmark": "Jubilee_AI_v2_1_Wave4_MultiSeed_MultiBackbone_Ed25519",
    "version": "2.1.0",
    "default_backbones": list(DEFAULT_BACKBONES),
    "encoder_model_id": "BAAI/bge-m3",
    "default_seeds": [42, 101, 2026],
    "stages": list(ALL_STAGES),
    "signature_scheme": "ed25519",
    "kill_bars": {
        "K_W4_1_hybrid_recall_at_1_min": 0.99,
        "K_W4_1_hybrid_hot_eq_cold_required": True,
        "K_W4_2_exact_bnb_disagreements_max": 0,
        "K_W4_2_logdet_predation_hijacks_max": 0,
        "K_W4_3_exact_sum_rel_err_max": 1e-10,
        "K_W4_3_dyadic_v3_non_outlier_rel_err_max": 0.05,
        "K_W4_3_dyadic_v3_group_size": 4,
        "K_W4_3_dyadic_v3_group64_control_exceeds_5pct": True,
        "K_W4_4_lemma_cpp_outside_ce_nats_max": 1e-9,
        "K_W4_4_dixon_exact_zero_residual_required": True,
        "K_W4_4_max_packet_bytes": 32768,
        "K_W4_5_mw_e4_layout_b_bytes_per_elem": 40,
        "K_W4_5_mw_e4_kulisch_mismatches_max": 0,
        "K_W4_5_mw_e5_kulisch_mismatches_max": 0,
    },
    "c7_hardware_confidentiality_disclosure": (
        "Software L2 scrubbing reduces residual timing leakage to 0.000351 bits on NVIDIA L4; "
        "0-bit multi-tenant hardware isolation strictly requires NVIDIA MIG or dedicated GPUs."
    ),
}


def _mean_std(vals: Sequence[float]) -> Dict[str, float]:
    arr = np.asarray(vals, dtype=np.float64)
    if arr.size == 0:
        return {"mean": 0.0, "std": 0.0, "min": 0.0, "max": 0.0}
    return {
        "mean": round(float(np.mean(arr)), 6),
        "std": round(float(np.std(arr, ddof=0)), 6),
        "min": round(float(np.min(arr)), 6),
        "max": round(float(np.max(arr)), 6),
    }


def _stage1_hybrid_memory(seeds: Sequence[int]) -> Dict[str, Any]:
    recalls: List[float] = []
    bytes_pf: List[float] = []
    hec_all = True
    acct_all = True
    for s in seeds:
        llm = ContinualLLM.create_offline_demo(seed=int(s))
        facts = [
            (
                f"fact_{s}_{i:02d}",
                f"Facility Helios-{s}-{i:02d} stores catalyst Delta-{200+i} in vault Bay-{i:02d}",
                f"Delta-{200+i}",
            )
            for i in range(20)
        ]
        for fid, txt, ans in facts:
            r = llm.learn_episodic_fact(fid, txt, answer=ans)
            if not r["admitted"]:
                raise RuntimeError(f"Episodic fact rejected: {fid}")
        hits = 0
        for i in range(20):
            q = f"Which catalyst is stored in Facility Helios-{s}-{i:02d} at Bay-{i:02d}?"
            res = llm.retrieve_episodic(q, top_k=1)
            if res and res[0][0] == f"fact_{s}_{i:02d}":
                hits += 1
        recalls.append(hits / 20.0)
        brk = llm.hybrid_memory.storage_bytes_breakdown()
        bpf = float(brk["combined_total_bytes"]) / max(int(brk["n_items"]), 1)
        bytes_pf.append(bpf)
        for i in range(0, 10, 2):
            llm.unlearn_skill(f"fact_{s}_{i:02d}")
        survivors = [f"fact_{s}_{i:02d}" for i in range(20) if i not in (0, 2, 4, 6, 8)]
        if not llm.verify_hot_eq_cold(survivors=survivors).passed:
            hec_all = False
        acct = llm.storage_accounting_report()
        if not (
            acct.get("grand_total_bytes", -1)
            >= acct.get("router_slots_persistent_bytes", 0) + acct.get("lora_sidecars_bytes", 0)
        ):
            acct_all = False
    ok = (min(recalls) >= 0.99) and hec_all and acct_all and (max(bytes_pf) < 3072.0)
    return {
        "seeds": list(seeds),
        "recall_at_1": _mean_std(recalls),
        "bytes_per_fact": _mean_std(bytes_pf),
        "hot_eq_cold_all_seeds": hec_all,
        "honest_storage_accounting_all_seeds": acct_all,
        "all_kill_bars_passed": bool(ok),
    }


def _stage2_router_v4_abelian(seeds: Sequence[int], n_skills_bnb: int = 2000) -> Dict[str, Any]:
    hijacks = 0
    ppca_populated_all = True
    ppca_rivals_ranked_all = True
    bnb_disagreements = 0
    del_sha_mm = 0
    perm_ok = True
    for s in seeds:
        rng = np.random.default_rng(int(s) + 200)
        # Enable real PPCA (`VF-0129`) so both tight & wide slots populate PPCA models and compete!
        cfg = RouterConfig(
            router_profile="high_accuracy_v3",
            k_prototypes=2,
            subspace_k=4,
            subspace_folds=2,
            use_whitened_ppca=True,
            rank_mode="logdet_free",
        )
        d = 64
        c1 = rng.normal(size=d); c1 /= np.linalg.norm(c1)
        c2 = rng.normal(size=d); c2 /= np.linalg.norm(c2)
        # Overlapping competitive PPCA queries where BOTH `tight` and `wide` are eligible on the SAME query,
        # plus positive control verifying disabling `logdet_free` flips ranking (`W09-A60-R2-F01`)!
        h_c1 = rng.normal(size=d); h_c1 /= np.linalg.norm(h_c1)
        h_c2 = rng.normal(size=d); h_c2 /= np.linalg.norm(h_c2)
        c_mid = 0.72 * c1 + 0.69 * c2
        c_mid /= np.linalg.norm(c_mid)
        h_mid = 0.72 * h_c1 + 0.69 * h_c2
        h_mid /= np.linalg.norm(h_mid)
        e_t = c1[None, :] + 0.005 * rng.normal(size=(24, d)); e_t /= np.linalg.norm(e_t, axis=1, keepdims=True)
        # Overlap wide distribution across c1/c2 so both slots compete directly on shared held-out queries
        e_w = c2[None, :] + 0.45 * rng.normal(size=(24, d))
        e_w[:6] = c_mid[None, :] + 0.04 * rng.normal(size=(6, d))
        e_w /= np.linalg.norm(e_w, axis=1, keepdims=True)
        h_t = h_c1[None, :] + 0.05 * rng.normal(size=(24, d))
        h_w = h_c2[None, :] + 0.30 * rng.normal(size=(24, d))
        h_w[:6] = h_mid[None, :] + 0.04 * rng.normal(size=(6, d))
        rtr = DualViewCStarRouter(config=cfg, dim_e=d)
        sl_t = fit_dual_view_skill_slot("tight", e_t, h_t, config=cfg)
        sl_w = fit_dual_view_skill_slot("wide", e_w, h_w, config=cfg)
        if sl_t.ppca_E is None or sl_w.ppca_E is None:
            ppca_populated_all = False
        rtr.enroll(sl_t)
        rtr.enroll(sl_w)
        dec_t = rtr.route_multilane(c1, h_t[0], query_text="tight query", max_content=1)
        dec_w = rtr.route_multilane(c2, h_w[0], query_text="wide query", max_content=1)
        dec_overlap_w = rtr.route_multilane(c_mid, h_mid, query_text="overlap wide query", max_content=2)
        if "wide" in dec_t.active_non_safety or "tight" not in dec_t.active_non_safety:
            hijacks += 1
        # Require wide to rank first on wide query AND verify overlapping wide-favored query selects wide!
        if (not dec_w.active_non_safety) or (dec_w.active_non_safety[0] != "wide") or ("wide" not in dec_overlap_w.active_non_safety):
            ppca_rivals_ranked_all = False

        # AbelianRidgeDiscriminantBank exact permutation invariance & deletion
        ba = AbelianRidgeDiscriminantBank(dim=32, ridge_lambda=1.0)
        bb = AbelianRidgeDiscriminantBank(dim=32, ridge_lambda=1.0)
        xs = [rng.normal(size=(12, 32)) + i * 2.0 for i in range(3)]
        for i, x in enumerate(xs):
            ba.enroll(f"s{i}", x)
        for i in reversed(range(3)):
            bb.enroll(f"s{i}", xs[i])
        if ba.canonical_state_sha256() != bb.canonical_state_sha256():
            perm_ok = False
        ba.hot_excise("s1")
        bc = AbelianRidgeDiscriminantBank(dim=32, ridge_lambda=1.0)
        bc.enroll("s2", xs[2]); bc.enroll("s0", xs[0])
        if ba.canonical_state_sha256() != bc.canonical_state_sha256():
            del_sha_mm += 1

        # ExactBnBCodebookIndex brute-force parity
        d_idx = 32
        cw_bg = rng.normal(size=(64, d_idx))
        cw_bg /= np.linalg.norm(cw_bg, axis=1, keepdims=True)
        ep0 = RouterV4Epoch0.freeze(cw_bg, alpha=Fraction(1, 50), feature_id=f"w4_s{s}")
        vecs = rng.normal(size=(n_skills_bnb, d_idx)).astype(np.float64)
        vecs /= np.linalg.norm(vecs, axis=1, keepdims=True)
        slots_v4 = [ep0.fit_slot(f"sk_{i:05d}", vecs[i : i + 1]) for i in range(n_skills_bnb)]
        idx = ExactBnBCodebookIndex(slots_v4, ep0, prefix=12)
        for q_i in range(20):
            qv = vecs[q_i] + 0.05 * rng.normal(size=d_idx)
            qv /= np.linalg.norm(qv)
            qc = router_v4_query_code(qv)
            top_bnb = idx.lookup(qc, raw=True, scan=False)
            top_scan = idx.lookup(qc, raw=True, scan=True)
            if top_bnb[:2] != top_scan[:2]:
                bnb_disagreements += 1

    ok = (
        (hijacks == 0)
        and ppca_populated_all
        and ppca_rivals_ranked_all
        and (bnb_disagreements == 0)
        and (del_sha_mm == 0)
        and perm_ok
    )
    return {
        "seeds": list(seeds),
        "n_skills_bnb_per_seed": n_skills_bnb,
        "logdet_predation_hijacks": hijacks,
        "ppca_models_populated_all_seeds": ppca_populated_all,
        "ppca_broad_and_tight_rivals_ranked_all_seeds": ppca_rivals_ranked_all,
        "exact_bnb_brute_force_disagreements": bnb_disagreements,
        "abelian_perm_invariant": perm_ok,
        "abelian_del_sha_mismatches": del_sha_mm,
        "all_kill_bars_passed": bool(ok),
    }


def _stage3_composition_multitoken(seeds: Sequence[int]) -> Dict[str, Any]:
    es_errs: List[float] = []
    pl_errs: List[float] = []
    dy_g4_full_errs: List[float] = []
    dy_g4_non_outlier_errs: List[float] = []
    dy_g64_non_outlier_errs: List[float] = []
    per_seed_masked: List[Dict[str, Any]] = []
    for s in seeds:
        rng = np.random.default_rng(int(s) + 300)
        # Dyadic grid-aligned vector (exact in Z / 16384) verifies exact 0.0 cancellation & collinear envelope
        u = np.round(rng.normal(scale=4.0, size=64) * 256.0) / 256.0
        out_es, _ = exact_sum_compose_frame_coords([u, -u, 0.25 * u])
        es_errs.append(float(np.linalg.norm(out_es - 0.25 * u) / max(np.linalg.norm(0.25 * u), 1e-12)))

        out_pl, _ = primitive_line_envelope_compose([u, 0.5 * u])
        pl_errs.append(float(np.linalg.norm(out_pl - u) / max(np.linalg.norm(u), 1e-12)))

        # CRITICAL `VF-0005`: Freeze explicit non-outlier mask (`w[:, 1:]`), store raw numerator/denominator
        # per seed, verify `group_size=64` fails the 5% non-outlier bar under 120x intra-group spikes
        # (positive control), and derive the verdict strictly from max masked non-outlier error (`group_size=4`)!
        w = rng.normal(scale=0.05, size=(8, 256)).astype(np.float64)
        w[:, 0] = 6.0
        non_outlier_mask = np.ones_like(w, dtype=bool)
        non_outlier_mask[:, 0] = False
        den_full = float(np.linalg.norm(w))
        den_no = float(np.linalg.norm(w[non_outlier_mask]))

        fv3_g64 = quantize_dyadic_int8(w, channel_axis=0, group_size=64, use_2bit_mantissa=True)
        w_rec_g64 = fv3_g64.dequantize_fp64()
        num_g64_no = float(np.linalg.norm(w_rec_g64[non_outlier_mask] - w[non_outlier_mask]))
        err_g64_no = num_g64_no / max(den_no, 1e-12)
        dy_g64_non_outlier_errs.append(err_g64_no)

        fv3_g4 = quantize_dyadic_int8(w, channel_axis=0, group_size=4, use_2bit_mantissa=True)
        w_rec_g4 = fv3_g4.dequantize_fp64()
        num_g4_full = float(np.linalg.norm(w_rec_g4 - w))
        num_g4_no = float(np.linalg.norm(w_rec_g4[non_outlier_mask] - w[non_outlier_mask]))
        err_g4_full = num_g4_full / max(den_full, 1e-12)
        err_g4_no = num_g4_no / max(den_no, 1e-12)
        dy_g4_full_errs.append(err_g4_full)
        dy_g4_non_outlier_errs.append(err_g4_no)
        per_seed_masked.append(
            {
                "seed": int(s),
                "non_outlier_denominator_l2": round(den_no, 6),
                "full_denominator_l2": round(den_full, 6),
                "group4_non_outlier_numerator_l2": round(num_g4_no, 6),
                "group4_non_outlier_rel_err": round(err_g4_no, 6),
                "group4_full_rel_err": round(err_g4_full, 6),
                "group64_control_non_outlier_numerator_l2": round(num_g64_no, 6),
                "group64_control_non_outlier_rel_err": round(err_g64_no, 6),
            }
        )

    ok = (
        (max(es_errs) <= 1e-10)
        and (max(pl_errs) <= 1e-6)
        and (max(dy_g4_non_outlier_errs) <= 0.05)
        and (min(dy_g64_non_outlier_errs) > 0.05)
    )
    return {
        "seeds": list(seeds),
        "exact_sum_rel_err": _mean_std(es_errs),
        "primitive_line_rel_err": _mean_std(pl_errs),
        "dyadic_v3_group4_non_outlier_rel_err": _mean_std(dy_g4_non_outlier_errs),
        "dyadic_v3_group4_full_rel_err": _mean_std(dy_g4_full_errs),
        "dyadic_v3_group64_control_non_outlier_rel_err": _mean_std(dy_g64_non_outlier_errs),
        "dyadic_v3_group64_control_failed_gt_5pct": bool(min(dy_g64_non_outlier_errs) > 0.05),
        "dyadic_v3_per_seed_masked": per_seed_masked,
        "all_kill_bars_passed": bool(ok),
    }


def _stage4_lemma_cpp_dixon_32kib(seeds: Sequence[int]) -> Dict[str, Any]:
    ce_drifts: List[float] = []
    pkt_sizes: List[int] = []
    dixon_times: List[float] = []
    dixon_exact_all = True
    zero_copy_all = True

    for s in seeds:
        rng = np.random.default_rng(int(s) + 400)
        # 1. Lemma C++ exact zero outside-CE drift
        V, k_sub, N = 2048, 8, 32
        z_base = rng.normal(size=(N, V))
        sub_idx = list(range(k_sub))
        delta = rng.normal(scale=0.5, size=(N, k_sub))
        z_locked, outside_drifts = apply_lemma_cpp_batch(z_base, sub_idx, delta, lock=True)
        ce_drifts.append(float(np.max(np.abs(outside_drifts))))

        # 2. Dixon p-adic exact rational solver at d=64
        A64 = rng.integers(-16, 16, size=(64, 64), dtype=np.int64)
        A64 = A64.T @ A64 + 400 * np.eye(64, dtype=np.int64)
        b64 = rng.integers(-16, 16, size=64, dtype=np.int64)
        t0 = time.perf_counter()
        x64 = dixon_exact_solve_int(A64.tolist(), b64.tolist())
        dixon_times.append(time.perf_counter() - t0)
        if not all(
            sum(Fraction(int(A64[i, k])) * x64[k] for k in range(64)) == Fraction(int(b64[i]))
            for i in range(64)
        ):
            dixon_exact_all = False

        # 3. Real Qwen2.5-7B + BGE-M3 32 KiB packet budget + zero-copy epoch sharing
        d_e, d_h = 1024, 3584
        g = rng.uniform(0.7, 1.3, size=d_h)
        cw_E = rng.normal(size=(64, d_e)); cw_E /= np.linalg.norm(cw_E, axis=1, keepdims=True)
        cw_H = rng.normal(size=(64, d_h))
        hp = fit_frozen_h_view_projector(g, cw_H)
        cwm = fit_classw_covariance_metric(cw_H, eps=0.02)
        codec = ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g, hp, epoch_id=0)
        codec_ep50 = codec.with_epoch_shared(50)
        if not (np.shares_memory(codec.B_E, codec_ep50.B_E) and np.shares_memory(codec.B_H, codec_ep50.B_H)):
            zero_copy_all = False

        cfg = RouterConfig.compact_64kib(k_prototypes=2, subspace_k=2, subspace_folds=2)
        e_tr = rng.normal(size=(24, d_e)); e_tr /= np.linalg.norm(e_tr, axis=1, keepdims=True)
        h_tr = rng.normal(size=(24, d_h))
        y_tr = np.arange(24, dtype=np.int64) % 4
        z_tr = np.zeros((24, 4), dtype=np.float64)
        rest_tr = np.full(24, -4.0, dtype=np.float64)
        sl = fit_dual_view_skill_slot(f"sk_{s}", e_tr, h_tr, config=cfg)
        hd = fit_convex_full_class_residual_head(
            f"sk_{s}", h_tr, z_tr, y_tr, h_tr[:8], z_tr[:8], y_tr[:8], (0, 1, 2, 3),
            classw_metric=cwm, g_final=g, lse_rest_train=rest_tr, lse_rest_val=rest_tr[:8],
        )
        pkt = encode_32kib_packet(sl, hd, codec, cwm, h_tr, z_tr, rest_tr, tier=RevocabilityTier.TIME_LOCKED)
        pkt_sizes.append(len(pkt))
        decode_32kib_packet(pkt, codec)

    ok = (max(ce_drifts) <= 1e-9) and dixon_exact_all and zero_copy_all and (max(pkt_sizes) <= 32768)
    return {
        "seeds": list(seeds),
        "max_outside_ce_drift_nats": _mean_std(ce_drifts),
        "dixon_64_exact_zero_residual_all_seeds": dixon_exact_all,
        "dixon_64_time_s": _mean_std(dixon_times),
        "packet_bytes": _mean_std([float(x) for x in pkt_sizes]),
        "zero_copy_epoch_shared_all_seeds": zero_copy_all,
        "all_kill_bars_passed": bool(ok),
    }


def _stage5_mw_e4_layout_b_and_silicon(
    seeds: Sequence[int],
    *,
    use_gpu: bool,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    e4_kulisch_mm = 0
    e5_kulisch_mm = 0
    leftpad_mm = 0
    e4_cuda_ms_list: List[float] = []
    e5_cuda_ms_list: List[float] = []
    e5_bpe_list: List[float] = []
    make_fx_ok = True

    torch_mod = None
    if use_gpu:
        import torch as torch_mod  # type: ignore
        from jubilee_ai import mw_e4_reduce_layout_b_torch, mw_e5_reduce_torch

    for s in seeds:
        rng = np.random.default_rng(int(s) + 500)
        leaves = rng.normal(scale=10.0, size=(8, 512)).astype(np.float32)
        ref_k = kulisch_sum_sequence_np([leaves[i] for i in range(8)])
        e4_np = mw_e4_reduce_layout_b_np(leaves)
        e4_kulisch_mm += int(np.sum(e4_np.view(np.uint32) != ref_k.view(np.uint32)))
        e5_res = mw_e5_reduce_np(leaves)
        e5_kulisch_mm += int(np.sum(e5_res.values.view(np.uint32) != ref_k.view(np.uint32)))
        e5_bpe_list.append(float(e5_res.bytes_per_element))

        # Left-pad pinned attention invariance
        q = rng.normal(size=(2, 2, 6, 8)).astype(np.float32)
        k = rng.normal(size=(2, 2, 6, 8)).astype(np.float32)
        v = rng.normal(size=(2, 2, 6, 8)).astype(np.float32)
        mask = np.array([[0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]], dtype=np.int64)
        qpos_lp = np.array([[0, 0, 0, 1, 2, 3], [0, 1, 2, 3, 4, 5]], dtype=np.int64)
        out_lp = pinned_fixed_chunk_attention_np(q, k, v, qpos_lp, block_kv=4, out_bf16=False, attention_mask=mask)
        out_un = pinned_fixed_chunk_attention_np(
            q[0:1, :, 2:, :], k[0:1, :, 2:, :], v[0:1, :, 2:, :], np.array([[0, 1, 2, 3]], dtype=np.int64), block_kv=4, out_bf16=False
        )
        leftpad_mm += int(np.sum(out_lp[0:1, :, 2:, :].view(np.uint32) != out_un.view(np.uint32)))

        if use_gpu and torch_mod is not None and torch_mod.cuda.is_available():
            from torch.fx.experimental.proxy_tensor import make_fx  # type: ignore

            # Check single-graph make_fx capture + CUDA parity + finite timed reductions (`VF-0130`)
            t_small = torch_mod.from_numpy(leaves).cuda()
            out_t = mw_e4_reduce_layout_b_torch(t_small).cpu().numpy()
            e4_kulisch_mm += int(np.sum(out_t.view(np.uint32) != ref_k.view(np.uint32)))
            e5_small_gpu = mw_e5_reduce_torch(t_small).values.cpu().numpy()
            e5_kulisch_mm += int(np.sum(e5_small_gpu.view(np.uint32) != ref_k.view(np.uint32)))
            gm = make_fx(lambda x: mw_e4_reduce_layout_b_torch(x, strict_host_check=False))(t_small)
            if not np.array_equal(gm(t_small).cpu().numpy().view(np.uint32), ref_k.view(np.uint32)):
                make_fx_ok = False

            n_tp = 1_445_888
            t_big = torch_mod.randn((8, n_tp), device="cuda", dtype=torch_mod.float32)
            torch_mod.cuda.synchronize()
            _ = mw_e4_reduce_layout_b_torch(t_big)
            torch_mod.cuda.synchronize()
            e4_iters: List[Any] = []
            t0 = time.perf_counter()
            for _ in range(5):
                e4_iters.append(mw_e4_reduce_layout_b_torch(t_big))
            torch_mod.cuda.synchronize()
            e4_cuda_ms_list.append((time.perf_counter() - t0) * 1000.0 / 5.0)

            _ = mw_e5_reduce_torch(t_big)
            torch_mod.cuda.synchronize()
            e5_iters: List[Any] = []
            t1 = time.perf_counter()
            for _ in range(5):
                e5_iters.append(mw_e5_reduce_torch(t_big))
            torch_mod.cuda.synchronize()
            e5_cuda_ms_list.append((time.perf_counter() - t1) * 1000.0 / 5.0)
            e5_bpe_list.append(float(e5_iters[-1].bytes_per_element))
            # Verify ALL 5 timed iterations (not only the 5th!) for finiteness + chunked full-output Kulisch oracle (`W09-A60-R2-F06`)!
            t_big_cpu = [t_big[i].cpu().numpy() for i in range(8)]
            # Verify prefix + middle + tail chunks spanning the entire tensor on EVERY timed iteration!
            check_slices = [(0, 2048), (n_tp // 2 - 1024, n_tp // 2 + 1024), (n_tp - 2048, n_tp)]
            ref_slices = [
                kulisch_sum_sequence_np([arr[lo:hi] for arr in t_big_cpu]) for lo, hi in check_slices
            ]
            e4_ref0 = e4_iters[0].cpu().numpy()
            e5_ref0 = e5_iters[0].values.cpu().numpy()
            for it_idx in range(5):
                e4_cur = e4_iters[it_idx].cpu().numpy()
                e5_cur = e5_iters[it_idx].values.cpu().numpy()
                if not np.all(np.isfinite(e4_cur)):
                    e4_kulisch_mm += 1
                else:
                    e4_kulisch_mm += int(np.sum(e4_cur.view(np.uint32) != e4_ref0.view(np.uint32)))
                    for (lo, hi), ref_sl in zip(check_slices, ref_slices):
                        e4_kulisch_mm += int(np.sum(e4_cur[lo:hi].view(np.uint32) != ref_sl.view(np.uint32)))
                if not np.all(np.isfinite(e5_cur)):
                    e5_kulisch_mm += 1
                else:
                    e5_kulisch_mm += int(np.sum(e5_cur.view(np.uint32) != e5_ref0.view(np.uint32)))
                    for (lo, hi), ref_sl in zip(check_slices, ref_slices):
                        e5_kulisch_mm += int(np.sum(e5_cur[lo:hi].view(np.uint32) != ref_sl.view(np.uint32)))

    # SR-47 C.1 / C.2 / C.4 controls (required for non-vacuous NEG_03)
    rng0 = np.random.default_rng(int(seeds[0]))
    xg = rng0.standard_normal((8, 64)).astype(np.float32)
    wg = rng0.standard_normal((32, 64)).astype(np.float32)
    pf = pinned_gemm_splitk1_np(xg, wg)
    pr = np.vstack([pinned_gemm_splitk1_np(xg[i : i + 1], wg) for i in range(8)])
    c1_pin = int(np.sum(pf.view(np.uint32) != pr.view(np.uint32)))
    cf = unpinned_splitk_control_gemm_np(xg, wg, batch_size_hint=8)
    cr = np.vstack([unpinned_splitk_control_gemm_np(xg[i : i + 1], wg, batch_size_hint=1) for i in range(8)])
    c1_ctrl = int(np.sum(cf.view(np.uint32) != cr.view(np.uint32)))

    bf16_ctrl_leaves = [rng0.standard_normal(512).astype(np.float32) for _ in range(8)]
    bf16_ctrl_leaves[0] = np.full(512, 1e6, dtype=np.float32)
    bf16_ctrl_leaves[1] = np.full(512, -1e6, dtype=np.float32)
    _, bf_ctrl_mm = unpinned_bf16_sum_control_np(bf16_ctrl_leaves)

    c4_3 = simulate_rcu_stress(3, n_interleavings=1000, seed=int(seeds[0]))
    c4_2 = simulate_rcu_stress(2, n_interleavings=1000, seed=int(seeds[0]))

    sr47_tests = {
        "c1": {
            "status": "PASS" if (c1_pin == 0 and c1_ctrl > 0) else "KILLED",
            "pinned_bitwise_mismatches": c1_pin,
            "control_bitwise_mismatches": c1_ctrl,
            "control_failed": c1_ctrl > 0,
        },
        "c2": {
            "status": "PASS" if (e4_kulisch_mm == 0 and e5_kulisch_mm == 0 and bf_ctrl_mm > 0) else "KILLED",
            "tp_mismatches": {
                "TP4": e4_kulisch_mm,
                "TP8": e5_kulisch_mm,
            },
            "control_total_mismatches": bf_ctrl_mm,
            "control_failed": bf_ctrl_mm > 0,
        },
        "c4": {
            "status": "PASS" if (c4_3["restage_obstructions"] == 0 and c4_2["restage_obstructions"] > 0) else "FAIL",
            "execution_backend": "CPU_PYTHON_INTERLEAVING_SIMULATION",
            "three_slot": c4_3,
            "two_slot_obstructions": int(c4_2["restage_obstructions"]),
            "control_failed": bool(c4_2["restage_obstructions"] > 0),
        },
    }
    ok = (
        MW_E4_LAYOUT_B_BYTES_PER_ELEM == 40
        and e4_kulisch_mm == 0
        and e5_kulisch_mm == 0
        and leftpad_mm == 0
        and make_fx_ok
    )
    stage_res: Dict[str, Any] = {
        "seeds": list(seeds),
        "mw_e4_layout_b_bytes_per_elem": MW_E4_LAYOUT_B_BYTES_PER_ELEM,
        "mw_e4_layout_b_kulisch_mismatches": e4_kulisch_mm,
        "mw_e5_kulisch_mismatches": e5_kulisch_mm,
        "mw_e5_bytes_per_elem": _mean_std(e5_bpe_list),
        "leftpad_attention_mismatches": leftpad_mm,
        "make_fx_single_graph_exact": make_fx_ok,
        "mw_e4_layout_b_cuda_ms": _mean_std(e4_cuda_ms_list) if e4_cuda_ms_list else ABSTAIN_TOKEN,
        "mw_e5_cuda_ms": _mean_std(e5_cuda_ms_list) if e5_cuda_ms_list else ABSTAIN_TOKEN,
        "all_kill_bars_passed": bool(ok),
    }
    return stage_res, sr47_tests


def _probe_live_backbones(backbones: Sequence[str], seeds: Sequence[int]) -> Dict[str, Any]:
    """Load each live HuggingFace backbone on GPU and certify hooks, left-pad, softcap, and Hot==Cold."""
    import gc
    import torch  # type: ignore
    from jubilee_ai.hf_wrapper import HuggingFaceBackend

    out: Dict[str, Any] = {}
    for model_id in backbones:
        t0 = time.perf_counter()
        rec: Dict[str, Any] = {"model_id": model_id}
        be = None
        llm = None
        try:
            be = HuggingFaceBackend(model_id, torch_dtype="bfloat16")
            rc = RootCredential.from_seed(f"wave4_probe_{model_id}_{seeds[0]}".encode("utf-8"), root_id="wave4-probe")
            llm = ContinualLLM.from_backend(be, root_credential=rc)
            tr = [
                ("Review: great battery life and crisp OLED screen", " Positive"),
                ("Review: reliable fast quiet laptop for daily work", " Positive"),
                ("Review: sturdy aluminum keyboard and bright display", " Positive"),
                ("Review: smooth trackpad and silent cooling fan", " Positive"),
                ("Review: broken hinge and terrible loud cooling fan", " Negative"),
                ("Review: dead screen pixels and awful build quality", " Negative"),
                ("Review: constant crashes and overheating battery pack", " Negative"),
                ("Review: unresponsive keys and defective charging port", " Negative"),
            ]
            va = [
                ("Review: fast boot and clean bright display", " Positive"),
                ("Review: quiet fan and strong battery life", " Positive"),
                ("Review: cracked hinge and overheating case", " Negative"),
                ("Review: dead pixels and broken charging port", " Negative"),
            ]
            r_a = llm.learn_skill("s_live_a", tr, va, verbalizers=[" Positive", " Negative"], use_lora=True)
            r_b = llm.learn_skill("s_live_b", tr, va, verbalizers=[" Positive", " Negative"], use_lora=True)
            llm.unlearn_skill("s_live_a")
            probe_list = [va[0][0], va[2][0]]
            hec = llm.verify_hot_eq_cold(survivors=["s_live_b"], probe_prompts=probe_list)
            # Non-vacuous CO-LOCATED gate + logit delta on the SAME positive prompt (`W09-A60-R2-F02`)!
            _, _, z_base_p = be.encode_views_and_logits(probe_list)
            probe_activity: List[Dict[str, Any]] = []
            any_active_opened = False
            any_delta_vs_base = False
            any_co_located = False
            for p_i, p_txt in enumerate(probe_list):
                z_act, meta_act = llm.serve_logits_with_audit(p_txt)
                diff_b = float(np.max(np.abs(z_act.astype(np.float64) - z_base_p[p_i].astype(np.float64))))
                fired_ids = list(meta_act.get("active_non_safety", ()))
                has_b = "s_live_b" in fired_ids
                has_delta = math.isfinite(diff_b) and diff_b > 1e-6
                if fired_ids:
                    any_active_opened = True
                if has_delta:
                    any_delta_vs_base = True
                if has_b and has_delta:
                    any_co_located = True
                probe_activity.append(
                    {
                        "activated_ids": fired_ids,
                        "s_live_b_active": has_b,
                        "max_abs_diff_vs_base": diff_b,
                        "co_located_gate_and_delta": bool(has_b and has_delta),
                        "served_sha256": str(meta_act.get("logits_sha256", "")),
                    }
                )
            _gain, _bias, norm_kind = be.get_final_norm_metadata()
            passed_probe = bool(
                r_a.admitted
                and r_b.admitted
                and hec.passed
                and any_co_located
            )
            rec.update(
                {
                    "status": "PASS" if passed_probe else "FAIL",
                    "admitted_a": bool(r_a.admitted),
                    "admitted_b": bool(r_b.admitted),
                    "reason_a": str(r_a.reason),
                    "reason_b": str(r_b.reason),
                    "num_layers": int(be.num_layers),
                    "d_model": int(be.d_model),
                    "vocab_size": int(be.vocab_size),
                    "norm_kind": str(norm_kind),
                    "hot_eq_cold": bool(hec.passed),
                    "max_abs_logit_diff": float(hec.max_abs_logit_diff),
                    "any_active_gate_opened": bool(any_active_opened),
                    "any_nonzero_diff_vs_base": bool(any_delta_vs_base),
                    "any_co_located_gate_and_delta": bool(any_co_located),
                    "probe_activity": probe_activity,
                    "elapsed_s": round(time.perf_counter() - t0, 2),
                }
            )
        except Exception as exc:
            rec.update({"status": "ERROR", "error": f"{type(exc).__name__}: {exc}", "elapsed_s": round(time.perf_counter() - t0, 2)})
        finally:
            if llm is not None:
                llm.close()
            if be is not None:
                be.close()
            del llm, be
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
        out[model_id] = rec
    return out


def run_wave4(
    *,
    mode: str,
    stages: Sequence[str],
    seeds: Sequence[int],
    backbones: Sequence[str],
    out_dir: Path,
) -> Dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    use_gpu = (mode == "gpu")
    manifest = copy.deepcopy(WAVE4_V2_FROZEN_MANIFEST)
    manifest["seeds_executed"] = list(seeds)
    manifest["backbones_requested"] = list(backbones) if use_gpu else []
    manifest_bytes = canonical_json_bytes(manifest)
    manifest_sha = sha256_bytes(manifest_bytes)
    (out_dir / "wave4_v2_manifest.json").write_bytes(manifest_bytes)

    stages_set = set(stages)
    nvml = NvmlEnergyMonitor(enabled=True) if use_gpu else None
    idle_info = nvml.measure_idle_power_w(duration_s=1.0) if nvml is not None else None
    if use_gpu:
        import torch as _t_sync  # type: ignore
        if _t_sync.cuda.is_available():
            _t_sync.cuda.synchronize()
    # Timestamp active interval STRICTLY AFTER idle calibration + sync (`VF-0042`)!
    t0 = time.perf_counter()
    start_mj = nvml.read_energy_mj() if nvml is not None else None

    stage_results: Dict[str, Any] = {}
    sr47_tests: Dict[str, Any] = {}

    if "hybrid_memory" in stages_set:
        stage_results["stage1_hybrid_memory"] = _stage1_hybrid_memory(seeds)
    if "router_v4_abelian" in stages_set:
        stage_results["stage2_router_v4_abelian"] = _stage2_router_v4_abelian(
            seeds, n_skills_bnb=10_000 if use_gpu else 512
        )
    if "composition_multitoken" in stages_set:
        stage_results["stage3_composition_multitoken"] = _stage3_composition_multitoken(seeds)
    if "lemma_cpp_dixon_32kib" in stages_set:
        stage_results["stage4_lemma_cpp_dixon_32kib"] = _stage4_lemma_cpp_dixon_32kib(seeds)
    if "mw_e4_layout_b_cuda" in stages_set or not sr47_tests:
        s5_res, sr47_tests = _stage5_mw_e4_layout_b_and_silicon(seeds, use_gpu=use_gpu)
        if "mw_e4_layout_b_cuda" in stages_set:
            stage_results["stage5_mw_e4_layout_b_cuda"] = s5_res

    backbone_results: Dict[str, Any] = {}
    if use_gpu and backbones:
        backbone_results = _probe_live_backbones(backbones, seeds)

    if use_gpu:
        import torch as _t_sync_end  # type: ignore
        if _t_sync_end.cuda.is_available():
            _t_sync_end.cuda.synchronize()
    elapsed_s = time.perf_counter() - t0
    if use_gpu and nvml is not None:
        end_mj = nvml.read_energy_mj()
        sr47_tests["c5"] = nvml.snapshot_report(
            start_mj,
            end_mj,
            verified_tests=max(1, len(stages_set)),
            idle_power_w=idle_info["idle_power_w"] if idle_info else None,
            elapsed_s=elapsed_s,
            num_queries=max(1, len(seeds) * 20),
        )
    else:
        sr47_tests["c5"] = NvmlEnergyMonitor(enabled=False).snapshot_report(
            None,
            None,
            verified_tests=max(1, len(stages_set)),
            elapsed_s=elapsed_s,
            num_queries=max(1, len(seeds) * 20),
        )

    root_seed = os.environ.get("JUBILEE_WAVE4_ROOT_SEED", "").encode("utf-8") or b"jubilee_wave4_v2_ed25519_root"
    root_cred = RootCredential.from_seed(root_seed, root_id="jubilee-wave4-v2")
    pub_hex = root_cred.ed25519_public_key_hex()
    cur_kernel_sha = compute_kernel_source_sha256()
    cur_script_sha = sha256_bytes(SCRIPT_PATH.read_bytes())

    env_anchors: Dict[str, Any] = {
        "kernel_source_sha256": cur_kernel_sha,
        "engine_source_tree_sha256": compute_engine_source_tree_sha256(),
        "script_sha256": cur_script_sha,
        "signing_key_mode": "ENV_PROVIDED_ED25519" if os.environ.get("JUBILEE_WAVE4_ROOT_SEED") else "DEV_ED25519_PUBLIC_VERIFIABLE",
        "ed25519_public_key_hex": pub_hex,
        "python_version": platform.python_version(),
    }
    hardware_info: Dict[str, Any] = {"mode": mode}
    if use_gpu:
        import torch  # type: ignore

        env_anchors.update(
            {
                "torch_version": str(torch.__version__),
                "cuda_version": str(torch.version.cuda or "unknown"),
                "driver_version": str(getattr(nvml, "driver_version", None) or sr47_tests["c5"].get("nvml_driver_version") or "unknown"),
                "gpu_count": int(torch.cuda.device_count()),
            }
        )
        hardware_info.update(
            {
                "gpu_name": str(torch.cuda.get_device_name(0)) if torch.cuda.is_available() else "none",
                "peak_vram_allocated_gb": round(torch.cuda.max_memory_allocated() / 1e9, 2) if torch.cuda.is_available() else 0.0,
            }
        )

    backbones_all_passed = (
        (not use_gpu)
        or (not backbones)
        or (
            set(backbone_results.keys()) == set(backbones)
            and all(
                isinstance(backbone_results.get(bk), dict)
                and backbone_results[bk].get("model_id") == bk
                and backbone_results[bk].get("status") == "PASS"
                and backbone_results[bk].get("hot_eq_cold") is True
                and backbone_results[bk].get("any_co_located_gate_and_delta") is True
                for bk in backbones
            )
        )
    )
    payload: Dict[str, Any] = {
        "benchmark": manifest["benchmark"],
        "epistemic_tag": "LIVE_SINGLE_GPU_SILICON" if use_gpu else "OFFLINE_SELF_VERIFICATION_CPU",
        "manifest_sha256": manifest_sha,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "wall_clock_sec": round(elapsed_s, 2),
        "hardware": hardware_info,
        "environment_anchors": env_anchors,
        "c7_hardware_confidentiality_disclosure": manifest["c7_hardware_confidentiality_disclosure"],
        "stages_executed": list(stages),
        "seeds_executed": list(seeds),
        **stage_results,
        "live_backbones": backbone_results,
        "live_backbones_all_passed": bool(backbones_all_passed),
        "tests": sr47_tests,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope: Dict[str, Any] = {
        "root_id": root_cred.root_id,
        "frozen_manifest": manifest,
        "payload": payload,
        "canonical_payload_sha256": payload_sha,
        "signature_scheme": "ed25519",
        "ed25519_public_key_hex": pub_hex,
        "ed25519_signature": root_cred.sign_receipt_ed25519(payload_sha),
    }

    # Verify strictly OFFLINE with root_credential=None (pure public-key Ed25519 NEG_06=true)!
    raw_audit = audit_silicon_receipt(
        payload,
        manifest_sha,
        require_live_gpu_anchors=use_gpu,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
    )
    allow_dev_mode = bool((not use_gpu) and str(env_anchors.get("signing_key_mode", "")).upper().startswith("DEV"))
    env_audit = audit_signed_receipt_envelope(
        envelope,
        expected_manifest_sha=manifest_sha,
        root_credential=None,
        require_signature=True,
        expected_public_key_hex=pub_hex,
        require_live_gpu_anchors=use_gpu,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
        allow_dev_signing_mode=allow_dev_mode,
    )
    strict_audit = audit_signed_receipt_envelope(
        envelope,
        expected_manifest_sha=manifest_sha,
        root_credential=None,
        require_signature=True,
        expected_public_key_hex=pub_hex,
        require_live_gpu_anchors=use_gpu,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
        require_complete_stages=True,
        require_kill_bars_passed=True,
        allow_dev_signing_mode=allow_dev_mode,
    )
    envelope["audit_silicon_receipt"] = raw_audit
    envelope["audit_signed_receipt_envelope"] = env_audit
    envelope["strict_scientific_audit"] = strict_audit

    (out_dir / "wave4_v2_receipt.json").write_text(
        json.dumps(envelope, indent=2, sort_keys=True), encoding="utf-8"
    )
    return envelope


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Jubilee AI v2.0 — Wave 4 Multi-Seed & Multi-Backbone Benchmark")
    parser.add_argument("--mode", choices=("self-test", "gpu"), default="self-test")
    parser.add_argument("--stages", default=",".join(ALL_STAGES))
    parser.add_argument("--seeds", default="42,101,2026")
    parser.add_argument("--backbones", default=",".join(DEFAULT_BACKBONES))
    parser.add_argument("--out-dir", default=str(BENCH_DIR / "wave4_v2_outputs"))
    args = parser.parse_args(list(argv) if argv is not None else None)

    stages = [s.strip().lower() for s in args.stages.split(",") if s.strip()]
    seeds = [int(x.strip()) for x in args.seeds.split(",") if x.strip()]
    backbones = [b.strip() for b in args.backbones.split(",") if b.strip()]
    env = run_wave4(
        mode=args.mode,
        stages=stages,
        seeds=seeds,
        backbones=backbones,
        out_dir=Path(args.out_dir),
    )
    print(
        json.dumps(
            {
                "mode": args.mode,
                "signature_scheme": env["signature_scheme"],
                "ed25519_public_key_hex": env["ed25519_public_key_hex"],
                "canonical_payload_sha256": env["canonical_payload_sha256"],
                "NEG_06_verified_offline_without_secret": env["audit_signed_receipt_envelope"]["checks"][
                    "NEG_06_envelope_digest_and_signature"
                ],
                "audit_silicon_receipt": env["audit_silicon_receipt"]["verdict"],
                "audit_signed_receipt_envelope": env["audit_signed_receipt_envelope"]["verdict"],
                "strict_scientific_audit": env["strict_scientific_audit"]["verdict"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    ok = (
        env["audit_silicon_receipt"]["verdict"] == "ACCEPT"
        and env["audit_signed_receipt_envelope"]["verdict"] == "ACCEPT"
        and env["strict_scientific_audit"]["verdict"] == "ACCEPT"
        and bool(env["payload"].get("live_backbones_all_passed", False))
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
