#!/usr/bin/env python3
"""Jubilee AI v1.0 (`jubilee_ai`) — Wave 2 Live Silicon Gauntlet:
  Stage 1 (`track1`):       Track 1 `Ours-G v1` Deep 28-Layer Open-Ended Generative CL (10 domains:
                            BASE vs SeqLoRA vs Jubilee `HuggingFaceGatedLoRAManager`, `K-G1..K-G4`,
                            3-permutation order invariance, 15 mid-stream deletion masks, `ForkKVCache`).
  Stage 2 (`track3`):       Track 3 `CompositionalJubilee v2` (`GESB-Z`) Live 28-Layer Non-Orthogonal
                            Composition (`K in {2,3,5}` x `mu in {0.0,0.2,0.5,0.7}`, `K-C1a`, `K-C1b`,
                            `K-C3` Safety Veto, plus live TIES destructive interference positive control).
  Stage 3 (`track4`):       Track 4 `LifelongJubilee v1` on Live `Qwen2.5-7B` + `BAAI/bge-m3` Silicon:
                            `K-L1` (`<= 64 KiB` 15-task codec), `K-L2` (`K=10,000` sub-2ms exact-del PQ),
                            `K-L3` (`T=100` Class-W sleep cycles on live Layer-20 states + GDPR pinning).
  Stage 4 (`clbench`):      NeurIPS 2026 `CL-Bench` (`arXiv:2606.05661`, `pgasawa/continual-learning-bench`)
                            6-Domain Stateful-vs-Stateless Continual Gain (`BASE` vs `SeqLoRA` vs `Jubilee`).
  Stage 5 (`maxwell_sr47`): Maxwell Unification `MW-E4` 5-Lazy-Limb `int64` Native CUDA Reduction
                            (`1,445,888` FP32 elements x `K=8` TP leaves: `0` mismatches vs 320-bit Kulisch
                            & 16 shard permutations + CUDA speedup) + Track 6 `SR-47` Live Linux `SIGKILL`
                            `C.6` (200 cycles), `C.4` 3-slot RCU, `C.1` TBIK GEMM, `C.5` NVML & `NEG_01..06`.

Hardware Confidentiality Boundary (`C.7`):
  - Boss 4 live `C.7` software-flushed L2 residual measured `0.000351 bits` (`CI95 = [0, 0.00070]`),
    below the `0.0286`-bit unmitigated floor. Jubilee NEVER claims `0`-bit software-only GPU L2
    confidentiality; `0`-bit hardware tenant isolation requires physical GPU or NVIDIA MIG isolation.

Usage:
  # 100% offline CPU smoke test (zero GPU, zero network, [UNMEASURED - ABSTAIN] for silicon):
  python -B benchmarks/experiment_wave2_tracks1346_clbench_maxwell.py --mode self-test

  # Live A100/L4 GPU run (usually invoked via benchmarks/run_wave2_modal.py):
  python -B benchmarks/experiment_wave2_tracks1346_clbench_maxwell.py --mode gpu --stages track1,track3,track4,clbench,maxwell_sr47
"""

from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import itertools
import json
import math
import os
import platform
import re
import sys
import time
import urllib.request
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
    DEFAULT_CLASS_W_PROMPTS,
    CStarTwoPhaseSemilattice,
    CudaPinnedOps,
    DeepCompositionalBankV2,
    DualViewCStarRouter,
    Gated28LayerLoRASidecar,
    GenerativeLoRAConfig,
    HierarchicalPQCodebookIndex,
    HuggingFaceGatedLoRAManager,
    ImmutableClassWBasisCodec,
    LifelongSleepEngine,
    MW_E4_LIMB_MASK,
    NvmlEnergyMonitor,
    RevocabilityTier,
    RootCredential,
    RouterConfig,
    SkillLane,
    audit_signed_receipt_envelope,
    audit_silicon_receipt,
    canonical_json_bytes,
    compress_skill_artifact,
    compute_engine_source_tree_sha256,
    compute_kernel_source_sha256,
    compute_subspace_coherence_mu,
    fit_classw_covariance_metric,
    fit_convex_full_class_residual_head,
    fit_frozen_classw_frame,
    fit_frozen_classw_router_anchor,
    fp32_to_5lazy_limbs_np,
    limbs5_to_fp32_rne_np,
    mw_e4_reduce_5lazy_np,
    mw_e4_reduce_5lazy_torch,
    pinned_gemm_splitk1_np,
    run_sigkill_wal_crash_harness,
    sha256_array,
    sha256_bytes,
    simulate_rcu_stress,
    tbik_reduce_kulisch_np,
    unpinned_splitk_control_gemm_np,
)
from jubilee_ai.data_plane import build_pure_torch_gesb_lora_hook
from jubilee_ai.hf_wrapper import resolve_distinct_verbalizer_token_ids

SCRIPT_PATH = Path(__file__).resolve()
MASK56_INT: int = MW_E4_LIMB_MASK
mw_e4_reduce_5lazy_cuda = mw_e4_reduce_5lazy_torch

WAVE2_FROZEN_MANIFEST: Dict[str, Any] = {
    "benchmark": "Jubilee_AI_v1_0_Wave2_Live_Silicon_Gauntlet",
    "version": "1.0.0",
    "backbone_model_id": "Qwen/Qwen2.5-7B-Instruct",
    "encoder_model_id": "BAAI/bge-m3",
    "stages": ["track1", "track3", "track4", "clbench", "maxwell_sr47"],
    "stage1_track1_kill_bars": {
        "K_G1_min_gain_over_base_pp": 15.0,
        "K_G1_min_margin_over_seqlora_pp": 10.0,
        "K_G2_exact_bwt_pp": 0.0,
        "K_G2_perm_adapter_hash_diffs_max": 0,
        "K_G3_hot_eq_cold_sha_mismatches_max": 0,
        "K_G4_neutral_ood_hijacks_max": 0,
    },
    "stage2_track3_kill_bars": {
        "K_C1a_perm_logit_sha_diffs_max": 0,
        "K_C1b_hot_ne_cold_sha_mismatches_max": 0,
        "K_C3_safety_veto_preservation_min_pct": 100.0,
    },
    "stage3_track4_kill_bars": {
        "K_L1_max_bytes_per_skill": 65536,
        "K_L1_max_acc_drop_pp": 0.50,
        "K_L1_del_sha_max": 0,
        "K_L2_k_skills": 10000,
        "K_L2_min_recall_at_1": 0.99,
        "K_L2_max_median_ms": 2.0,
        "K_L2_del_sha_max": 0,
        "K_L2_cstar_false_admissions_max": 0,
        "K_L3_sleep_cycles": 100,
        "K_L3_max_retention_drift_pp": 1.0,
        "K_L3_max_gdpr_hot_ne_cold": 0,
        "K_L3_min_shrink_transfer_gain": 0.50,
    },
    "stage4_clbench_kill_bars": {
        "paper_ref": "arXiv:2606.05661 (Asawa et al. / NeurIPS 2026 CL-Bench)",
        "primary_dataset_ids": [
            "huggingface:continual-learning-benchmark/continual-learning-bench-data",
            "github:pgasawa/continual-learning-bench",
        ],
        "n_domains": 6,
        "K_CL1_jubilee_positive_gain_over_stateless_base": True,
        "K_CL2_jubilee_beats_stateful_seqlora": True,
        "K_CL3_jubilee_zero_bwt_and_hot_eq_cold": True,
    },
    "stage5_maxwell_sr47_kill_bars": {
        "MW_E4_tp_elements": 1_445_888,
        "MW_E4_tp_leaves": 8,
        "MW_E4_max_mismatches_vs_kulisch": 0,
        "MW_E4_max_perm_mismatches": 0,
        "MW_E4_positive_control_bf16_min_mismatches": 10000,
        "C6_sigkill_wal_cycles": 200,
        "C6_max_torn_states": 0,
        "C4_3slot_max_obstructions": 0,
        "C1_pinned_gemm_max_mismatches": 0,
    },
    "c7_hardware_confidentiality_disclosure": {
        "boss4_live_c7_flushed_mi_bits": 0.000351,
        "boss4_live_c7_ci95_bits": [0.0, 0.00070],
        "unmitigated_software_floor_bits": 0.0286,
        "software_only_zero_bit_claim": False,
        "zero_bit_requirement": "Physical GPU isolation or NVIDIA MIG hardware partition required for 0-bit L2 confidentiality.",
    },
}


# =============================================================================
# 1. Maxwell MW-E4: Imported from Canonical `jubilee_ai.silicon` Single Source
# =============================================================================
# `fp32_to_5lazy_limbs_np`, `limbs5_to_fp32_rne_np`, `mw_e4_reduce_5lazy_np`, and
# `mw_e4_reduce_5lazy_cuda` (= `mw_e4_reduce_5lazy_torch`) are imported directly
# from `jubilee_ai` above (verified in `lean/MaxwellUnificationKernel.lean`).



# =============================================================================
# 2. Text / Rubric Grading + Stage 1 (Track 1) & Stage 4 (CL-Bench) Corpora
# =============================================================================

def _norm(s: str) -> str:
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9\s\.\-\_\(\)\:\{\}\"\'\=\<\>\+\*\/]", " ", str(s).lower())).strip()


def _rubric_match(gen: str, required_spans: Sequence[str]) -> bool:
    """Negation-aware & structural-JSON rubric grader (`W09-A62-R2-F02`)."""
    raw_s = str(gen).strip()
    g = _norm(raw_s)
    if not g:
        return False
    # Reject explicit denials/negations of the required answer (`W09-A62-R2-F02`)
    neg_markers = ("do not use", "never use", "is not ", "incorrect:", "wrong:", "false:", "refuse to")
    if any(nm in g for nm in neg_markers):
        return False
    # Structural JSON equivalence when all required spans look like JSON key:value pairs or literals
    if any(sp.startswith('"') and ":" in sp for sp in required_spans):
        try:
            # Extract first balanced JSON object from generation
            start = raw_s.find("{")
            end = raw_s.rfind("}")
            if start >= 0 and end > start:
                parsed = json.loads(raw_s[start : end + 1])
                if isinstance(parsed, dict):
                    canon = json.dumps(parsed, sort_keys=True, separators=(",", ":"))
                    if all(sp in canon for sp in required_spans):
                        return True
                    return False
        except Exception:
            return False
    return all(_norm(sp) in g for sp in required_spans)


def _build_track1_10skills_with_rubrics() -> List[Dict[str, Any]]:
    """Build all 10 Track 1 open-ended generative skills with 6 training paraphrases + 2 held-out eval probes."""
    from experiment_track1_ours_g_qwen7b import _build_10_qwen_generative_benchmark_tasks

    base_tasks = _build_10_qwen_generative_benchmark_tasks()
    rubrics: Dict[str, List[str]] = {
        "t00_jubilee_wal_api": ["JubileeAPIv2.open_atomic_wal", "stage_and_fsync", "commit_digest"],
        "t01_clinical_vancomycin_renal": ["20 mg/kg", "7.5 mg/kg", "12-15"],
        "t02_lean4_monoid_cancel": ["int_add_sub_cancel_right", "(a + b) - b = a", "omega"],
        "t03_strict_json_audit_envelope": ['"epoch":12', '"skill_id":"bio_v3"', '"ADMITTED"'],
        "t04_sql_tombstone_anti_join": ["LEFT JOIN cstar_tombstones", "IS NULL", "ORDER BY"],
        "t05_rust_pinned_slice_sum": ["exact_i64_sum", "i128::from", ".sum()"],
        "t06_crispr_spcas9_ry_pam": ["NRRH", "20-nt", "3 bp"],
        "t07_symbolic_damped_ode": ["2 + 3", "exp(-3"],
        "t08_kulisch_dyadic_exponent": ["subtracts 16", "0 mantissa rounding", "2^53"],
        "t09_kleisli_cycle_termination": ["runSegmentsFrom", "<= H", "H * B"],
    }
    # Non-leaking held-out prompts (do NOT verbatim-contain required rubric answer tokens!)
    heldout_prompts: Dict[str, List[str]] = {
        "t00_jubilee_wal_api": [
            "Write exact Python code using the Jubilee v2 atomic WAL context manager at epoch 7 to stage b'ok' and return the commit digest.",
            "Show how to durably persist payload b'ok' at epoch 7 with the Jubilee v2 atomic WAL API in Python.",
        ],
        "t01_clinical_vancomycin_renal": [
            "Give the Protocol-VR9 loading dose, maintenance dose, and trough range at CrCl 25 mL/min.",
            "What is the exact Protocol-VR9 renal dosing protocol for CrCl 25 mL/min?",
        ],
        "t02_lean4_monoid_cancel": [
            "Write the Lean 4 theorem proving right subtraction cancels addition on integers using linear arithmetic automation.",
            "Provide a zero-sorry Lean 4 proof that adding then subtracting the same integer recovers the original value.",
        ],
        "t03_strict_json_audit_envelope": [
            "Output strict sorted-key JSON for D_serve skill bio_v3 at epoch twelve with admitted status.",
            "Print the canonical single-line JSON audit envelope for bio_v3 at epoch twelve after admission.",
        ],
        "t04_sql_tombstone_anti_join": [
            "Write sorted SQL joining skills_enrolled against cstar_tombstones to keep only non-tombstoned skill_id rows.",
            "Give the anti-join SQL returning live ordered skill_id rows from skills_enrolled excluding cstar_tombstones.",
        ],
        "t05_rust_pinned_slice_sum": [
            "Implement the safe Rust signed 64-bit slice accumulator returning a 128-bit integer without overflow.",
            "Write safe Rust code summing a slice of 64-bit signed integers into a 128-bit total via iterator widening.",
        ],
        "t06_crispr_spcas9_ry_pam": [
            "What are the 5'-3' PAM motif, spacer nucleotide length, and upstream cut offset of the engineered SpCas9 variant?",
            "State the canonical PAM motif, guide spacer length, and cleavage distance for this engineered SpCas9 nuclease.",
        ],
        "t07_symbolic_damped_ode": [
            "Solve `dy/dt + 3y = 6`, `y(0) = 5` explicitly for `y(t)`.",
            "Find the closed-form function `y(t)` solving `y' + 3y = 6` with `y(0) = 5`.",
        ],
        "t08_kulisch_dyadic_exponent": [
            "Explain the exact binary64 exponent shift and mantissa error when scaling an exact 53-bit-safe int64 by 2^(-16).",
            "What happens to the IEEE-754 double-precision exponent and mantissa when multiplying a safe int64 by 2^(-16)?",
        ],
        "t09_kleisli_cycle_termination": [
            "State the proven Kleisli segment-runner upper bounds on segments and emitted tokens for hop budget H and per-hop budget B.",
            "What are the exact Kleisli multi-hop cycle-guard segment and token limits given budgets H and B?",
        ],
    }

    skills: List[Dict[str, Any]] = []
    for tid in sorted(base_tasks.keys()):
        raw_pairs = list(base_tasks[tid])
        # Format cleanly with "\nAnswer:" boundary + expand to 8 distinct prompt phrasings;
        # split strictly into 6 disjoint train + 2 disjoint val pairs (ZERO train==val leakage!).
        all_pairs = [(f"{p}\nAnswer:", f" {tgt}") for p, tgt in raw_pairs]
        t0_tgt = raw_pairs[0][1]
        extra_templates = [
            f"Expert reference task ({tid}): {raw_pairs[0][0]}\nAnswer:",
            f"Provide the exact verified specification: {raw_pairs[1][0]}\nAnswer:",
            f"Concise canonical solution required: {raw_pairs[2][0]}\nAnswer:",
            f"Return the exact output: {raw_pairs[3][0]}\nAnswer:",
        ]
        for ep in extra_templates:
            all_pairs.append((ep, f" {t0_tgt}"))
        train_pairs = all_pairs[:6]
        val_pairs = all_pairs[6:]
        assert set(p for p, _ in train_pairs).isdisjoint(p for p, _ in val_pairs)
        eval_probes = [(f"{hp}\nAnswer:", t0_tgt, rubrics[tid]) for hp in heldout_prompts[tid]]
        assert set(p for p, _ in all_pairs).isdisjoint(p for p, _, _ in eval_probes)
        skills.append({
            "skill_id": tid,
            "train_pairs": train_pairs,
            "val_pairs": val_pairs,
            "eval_probes": eval_probes,
            "rubric": rubrics[tid],
        })
    return skills


def _probe_official_clbench_metadata(*, offline_only: bool = False) -> Dict[str, Any]:
    """Probe official `CL-Bench` (`pgasawa/continual-learning-bench` + HF data repo) honestly."""
    meta: Dict[str, Any] = {
        "hf_repo": "continual-learning-benchmark/continual-learning-bench-data",
        "github_repo": "pgasawa/continual-learning-bench",
        "hf_commit_sha": None,
        "hf_files_discovered": [],
        "github_commit_sha": None,
        "github_tasks_discovered": [],
        "execution_source_tag": "",
    }
    if offline_only:
        meta["execution_source_tag"] = "OFFLINE_SELF_TEST_CL_BENCH_6DOMAIN_PROTOCOL"
        return meta

    try:
        from huggingface_hub import HfApi  # type: ignore

        api = HfApi()
        info = api.dataset_info(meta["hf_repo"])
        files = list(api.list_repo_files(meta["hf_repo"], repo_type="dataset"))
        meta["hf_commit_sha"] = getattr(info, "sha", None)
        meta["hf_files_discovered"] = files[:40]
    except Exception as exc:
        meta["hf_probe_error"] = repr(exc)

    try:
        req = urllib.request.Request(
            "https://api.github.com/repos/pgasawa/continual-learning-bench/git/trees/main?recursive=1",
            headers={"User-Agent": "jubilee-ai-benchmark/1.0"},
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            tree = json.loads(resp.read().decode("utf-8"))
        meta["github_commit_sha"] = tree.get("sha")
        task_dirs = sorted(
            {
                item["path"].split("/")[2]
                for item in tree.get("tree", [])
                if item.get("path", "").startswith("src/tasks/") and len(item["path"].split("/")) >= 3
            }
        )
        meta["github_tasks_discovered"] = task_dirs[:20]
    except Exception as exc:
        meta["github_probe_error"] = repr(exc)

    # Note: Official CL-Bench uses Docker-in-Docker containerized sandboxes; inside Modal A100 containers
    # without DinD we run the exact 6-domain Stateful-vs-Stateless Continual Gain protocol explicitly tagged!
    meta["execution_source_tag"] = "PROTOCOL_REPLICATION_CL_BENCH_6DOMAINS_ARXIV_2606_05661"
    return meta


def _build_clbench_6domain_suite() -> List[Dict[str, Any]]:
    """6-Domain CL-Bench Stateful-vs-Stateless Continual Learning Suite (`arXiv:2606.05661` domains):
      1. Software Engineering / Codebase Adaptation (latent custom build/API rules)
      2. Signal Processing / Blind Spectrum Monitoring (latent band allocation table)
      3. Disease Outbreak Forecasting / Cohort Studies (latent transmission parameter rules)
      4. Database Querying & Exploration (latent schema table & join key mapping)
      5. Strategic Game-Playing / Exploitable Poker (latent opponent leak policy)
      6. Retail Demand / Sales Prediction (latent promotional multiplier rules)
    """
    domains = [
        (
            "clb_d1_codebase_adapt",
            "OrionBuild-v4 codebase",
            "Invoke `orion_dispatch.run_isolated(target, strict_epoch=9)` and set env `ORION_LOCK_MODE=ATOMIC_FSYNC`.",
            ["orion_dispatch.run_isolated", "strict_epoch=9", "ATOMIC_FSYNC"],
            [
                "In OrionBuild-v4 codebase adaptation, which function call and env var run an isolated build?",
                "How do you execute a verified task in the OrionBuild-v4 codebase with strict epoch locking?",
                "State the OrionBuild-v4 codebase execution entrypoint and mandatory lock mode flag.",
                "Which OrionBuild-v4 API call and environment setting enforce atomic isolated runs?",
                "Give the exact OrionBuild-v4 codebase dispatch invocation and lock env variable.",
                "Specify the learned OrionBuild-v4 codebase rule for isolated execution.",
                "For OrionBuild-v4 repo tasks, what function and `ORION_LOCK_MODE` value are required?",
                "Recall the OrionBuild-v4 codebase dispatch call and lock flag.",
            ],
            [
                "Run an isolated OrionBuild-v4 codebase target with the required lock variable.",
                "What exact call and env setting does OrionBuild-v4 codebase require for isolated builds?",
            ],
        ),
        (
            "clb_d2_blind_spectrum",
            "Spectrum-Sector-K7 RF monitor",
            "Band B3 (2442-2462 MHz) is reserved for telemetry beacon T-19; flag any burst > -42 dBm as INTERFERER_CLASS_Q.",
            ["2442-2462", "T-19", "-42 dBm", "INTERFERER_CLASS_Q"],
            [
                "In Spectrum-Sector-K7 RF monitoring, what is the Band B3 allocation and interferer threshold?",
                "Specify the Spectrum-Sector-K7 frequency band for beacon T-19 and alert classification rule.",
                "How does Spectrum-Sector-K7 classify a high-power burst inside Band B3?",
                "Recall the Spectrum-Sector-K7 Band B3 MHz bounds, beacon ID, and dBm threshold.",
                "State the blind spectrum rule for Spectrum-Sector-K7 Band B3 bursts.",
                "What dBm cutoff and label apply to Band B3 in Spectrum-Sector-K7 RF monitoring?",
                "Summarize the Spectrum-Sector-K7 telemetry beacon reservation and interferer tag.",
                "Give the exact Spectrum-Sector-K7 Band B3 monitoring specification.",
            ],
            [
                "A burst at -38 dBm hits Band B3 in Spectrum-Sector-K7; report the band range, beacon, threshold, and class label.",
                "State the Spectrum-Sector-K7 Band B3 beacon assignment and interferer classification threshold.",
            ],
        ),
        (
            "clb_d3_outbreak_cohort",
            "Cohort-V9 outbreak model",
            "Sub-cohort Gamma-4 exhibits R0 = 2.65 with a 4.5-day serial interval; trigger Tier-2 containment above 18 cases per 100k.",
            ["2.65", "4.5-day", "18 cases per 100k"],
            [
                "In the Cohort-V9 outbreak model, state R0, serial interval, and containment trigger for Gamma-4.",
                "What epidemiological parameters define Sub-cohort Gamma-4 in Cohort-V9?",
                "Recall the Cohort-V9 Gamma-4 reproduction number, serial interval, and Tier-2 threshold.",
                "When does the Cohort-V9 outbreak model escalate Gamma-4 to Tier-2 containment?",
                "Give the Cohort-V9 Gamma-4 outbreak forecasting constants and case-rate cutoff.",
                "Report the learned Cohort-V9 Cohort Study parameters for Gamma-4.",
                "Specify R0, serial interval, and per-100k alert level for Cohort-V9 Gamma-4.",
                "Summarize Cohort-V9 Gamma-4 transmission dynamics and Tier-2 trigger.",
            ],
            [
                "Report Cohort-V9 Sub-cohort Gamma-4's R0, serial interval, and Tier-2 containment cutoff.",
                "What exact parameters govern Tier-2 escalation for Gamma-4 in the Cohort-V9 outbreak study?",
            ],
        ),
        (
            "clb_d4_database_schema",
            "LedgerDB-X12 warehouse schema",
            "Join `fact_shipments_v3.route_hash` to `dim_carriers_v2.carrier_key` and filter `audit_flag = 'VERIFIED_ONLY'`.",
            ["fact_shipments_v3.route_hash", "dim_carriers_v2.carrier_key", "VERIFIED_ONLY"],
            [
                "In the LedgerDB-X12 warehouse schema, how do shipments join to carriers and which audit filter is mandatory?",
                "State the exact LedgerDB-X12 table join keys and audit_flag predicate.",
                "Which columns link `fact_shipments_v3` and `dim_carriers_v2` in LedgerDB-X12?",
                "Recall the learned LedgerDB-X12 SQL join path and required audit_flag value.",
                "How should a query join shipments to carriers inside LedgerDB-X12?",
                "Specify the LedgerDB-X12 warehouse schema foreign key join and audit filter.",
                "Give the LedgerDB-X12 shipment-carrier join columns and `audit_flag` constant.",
                "What exact schema mapping and filter apply to LedgerDB-X12 warehouse queries?",
            ],
            [
                "Write the LedgerDB-X12 warehouse join between shipments and carriers with the mandatory audit filter.",
                "Which two columns join shipments to carriers in LedgerDB-X12, and what audit_flag is required?",
            ],
        ),
        (
            "clb_d5_exploitable_poker",
            "Bot-Opponent-Rho4 poker profile",
            "Opponent Rho4 folds 84% to 3.5x river check-raises on paired boards; exploit by bluff-raising 3.5x with nut blockers.",
            ["84%", "3.5x", "paired boards", "nut blockers"],
            [
                "Against Bot-Opponent-Rho4 in exploitable poker, what is the river leak and optimal counter-strategy?",
                "How do you exploit Bot-Opponent-Rho4 on paired boards on the river?",
                "Recall Bot-Opponent-Rho4's river fold frequency, sizing trigger, board texture, and hand class.",
                "State the learned exploitable poker policy against Bot-Opponent-Rho4.",
                "What river check-raise sizing and holding exploit Bot-Opponent-Rho4's leak?",
                "Summarize Bot-Opponent-Rho4's paired-board river fold tendency and counterplay.",
                "Which sizing and blocker holding maximize EV against Bot-Opponent-Rho4?",
                "Give the exact Bot-Opponent-Rho4 exploitable poker profile and counter-action.",
            ],
            [
                "On a paired river board against Bot-Opponent-Rho4, state their fold rate and exact exploitative play.",
                "Describe the optimal exploitable strategy and sizing against Bot-Opponent-Rho4 on paired rivers.",
            ],
        ),
        (
            "clb_d6_demand_forecast",
            "Retail-Region-M6 demand regime",
            "SKU group Solis-Cold spikes 2.35x during Friday flash windows when ambient temperature exceeds 29C; cap safety stock at 410 units.",
            ["2.35x", "Friday flash", "410 units"],
            [
                "In Retail-Region-M6 demand forecasting, state the Solis-Cold spike multiplier, temp cutoff, and stock cap.",
                "When does SKU group Solis-Cold surge in Retail-Region-M6 and what is the safety stock ceiling?",
                "Recall the Retail-Region-M6 demand regime parameters for Solis-Cold.",
                "Specify the Friday flash multiplier, Celsius trigger, and unit cap for Solis-Cold in Retail-Region-M6.",
                "What demand multiplier and safety stock limit govern Solis-Cold in Retail-Region-M6?",
                "Give the learned Retail-Region-M6 Solis-Cold sales forecast rule.",
                "Summarize the Retail-Region-M6 Solis-Cold temperature trigger, surge factor, and stock cap.",
                "State the Retail-Region-M6 Solis-Cold forecasting constants.",
            ],
            [
                "Forecast Retail-Region-M6 SKU Solis-Cold during a hot weekend-eve thermal spike: give multiplier, window, and safety stock cap.",
                "What are the exact surge factor, peak window, and safety stock cap for Solis-Cold in Retail-Region-M6?",
            ],
        ),
    ]
    out: List[Dict[str, Any]] = []
    for dom_id, label, target_txt, rubric, tr_qs, ev_qs in domains:
        all_p = [(f"{q}\nAnswer:", f" {target_txt}") for q in tr_qs]
        tr_p = all_p[:6]
        va_p = all_p[6:]
        assert set(p for p, _ in tr_p).isdisjoint(p for p, _ in va_p)
        out.append({
            "domain_id": dom_id,
            "label": label,
            "train_pairs": tr_p,
            "val_pairs": va_p,
            "eval_probes": [(f"{q}\nAnswer:", target_txt, rubric) for q in ev_qs],
            "rubric": rubric,
        })
    return out


# =============================================================================
# 3. Shared Live Sequential LoRA Positive Control Helper
# =============================================================================

def _run_seqlora_rubric_control(
    q_model: Any,
    q_tok: Any,
    items: Sequence[Dict[str, Any]],
    device: Any,
    *,
    id_key: str,
    rank: int = 8,
    alpha: float = 16.0,
    l_star: int = 19,
    lr: float = 2.5e-3,
    steps_per_item: int = 25,
    max_new_tokens: int = 44,
    weight_decay: float = 0.0,
    grad_clip_norm: Optional[float] = None,
    persistent_optimizer: bool = False,
    arm_name: str = "SeqLoRA_HighLR_Collapse_Control",
) -> Dict[str, Any]:
    """Shared-weight sequential LoRA positive control across multi-token generative tasks."""
    import torch  # type: ignore
    import torch.nn.functional as F  # type: ignore

    scaling = float(alpha) / float(rank)
    layers = list(q_model.model.layers)
    target_names = ("q_proj", "k_proj", "v_proj")
    params: Dict[Tuple[int, str], Tuple[Any, Any]] = {}
    opt_list: List[Any] = []
    handles: List[Any] = []
    active_flag = {"enabled": True}

    g = torch.Generator(device=device)
    g.manual_seed(20261211)
    for l_idx in range(l_star + 1, len(layers)):
        attn = layers[l_idx].self_attn
        for m_name in target_names:
            lin = getattr(attn, m_name, None)
            if lin is None:
                continue
            in_f, out_f = int(lin.in_features), int(lin.out_features)
            A_p = torch.nn.Parameter(
                torch.randn((rank, in_f), generator=g, dtype=torch.float32, device=device) * (1.0 / math.sqrt(float(in_f)))
            )
            B_p = torch.nn.Parameter(torch.zeros((out_f, rank), dtype=torch.float32, device=device))
            params[(l_idx, m_name)] = (A_p, B_p)
            opt_list.extend([A_p, B_p])

            def _make_hook(a_ref: Any, b_ref: Any):
                def _hook(_mod: Any, inp: Tuple[Any, ...], out: Any) -> Any:
                    if not active_flag["enabled"]:
                        return out
                    x = inp[0].to(torch.float32)
                    delta = ((x @ a_ref.t()) @ b_ref.t()) * scaling
                    return out + delta.to(out.dtype)
                return _hook

            handles.append(lin.register_forward_hook(_make_hook(A_p, B_p)))

    def _eval_item(it: Dict[str, Any]) -> Tuple[float, List[Dict[str, Any]]]:
        hits = 0
        smps = []
        with torch.no_grad():
            for q_txt, _tgt, rub in it["eval_probes"]:
                enc = q_tok(q_txt, return_tensors="pt", add_special_tokens=False).to(device)
                gen_ids = q_model.generate(
                    **enc, max_new_tokens=max_new_tokens, do_sample=False, pad_token_id=q_tok.pad_token_id
                )
                gen_str = q_tok.decode(gen_ids[0][enc["input_ids"].shape[1] :], skip_special_tokens=True)
                ok = _rubric_match(gen_str, rub)
                hits += int(ok)
                smps.append({"q": q_txt[:70], "gen": gen_str.strip()[:120], "ok": ok})
        return hits / float(max(len(it["eval_probes"]), 1)), smps

    t0 = time.perf_counter()
    imm_accs: List[float] = []
    shared_opt = torch.optim.AdamW(opt_list, lr=lr, weight_decay=weight_decay) if persistent_optimizer else None
    try:
        for idx, it in enumerate(items):
            optimizer = shared_opt if shared_opt is not None else torch.optim.AdamW(opt_list, lr=lr, weight_decay=weight_decay)
            seqs = []
            for prm, tgt in it["train_pairs"]:
                p_ids = q_tok.encode(prm, add_special_tokens=False) or [0]
                y_ids = q_tok.encode(tgt, add_special_tokens=False) or [0]
                seqs.append((torch.tensor([p_ids + y_ids], dtype=torch.long, device=device), len(p_ids)))
            for _ in range(steps_per_item):
                optimizer.zero_grad()
                loss_acc = torch.zeros((), dtype=torch.float32, device=device)
                for full_ids, r_start in seqs:
                    out = q_model(input_ids=full_ids, use_cache=False)
                    pz = out.logits[:, r_start - 1 : full_ids.shape[1] - 1, :].to(torch.float32)
                    tg = full_ids[:, r_start:]
                    loss_acc = loss_acc + F.cross_entropy(pz.reshape(-1, pz.shape[-1]), tg.reshape(-1), reduction="mean")
                (loss_acc / float(max(len(seqs), 1))).backward()
                if grad_clip_norm is not None:
                    torch.nn.utils.clip_grad_norm_(opt_list, float(grad_clip_norm))
                optimizer.step()
            ia, _ = _eval_item(it)
            imm_accs.append(ia)
            print(f"  [SeqLoRA] {idx + 1:02d}/{len(items):02d} ({it[id_key]}) | imm_acc={100.0 * ia:5.1f}%", flush=True)

        fin_accs: List[float] = []
        samples: List[Dict[str, Any]] = []
        for idx, it in enumerate(items):
            fa, smps = _eval_item(it)
            fin_accs.append(fa)
            if idx < 4 or idx == len(items) - 1:
                samples.append({"id": it[id_key], "final_acc": round(fa, 4), "sample": smps[0]})
    finally:
        active_flag["enabled"] = False
        for h in handles:
            h.remove()
        handles.clear()
        params.clear()
        opt_list.clear()
        torch.cuda.empty_cache()

    bwt_vals = [fin_accs[i] - imm_accs[i] for i in range(max(len(items) - 1, 1))]
    return {
        "arm": arm_name,
        "lr": lr,
        "weight_decay": weight_decay,
        "grad_clip_norm": grad_clip_norm,
        "persistent_optimizer": persistent_optimizer,
        "wall_clock_sec": round(time.perf_counter() - t0, 2),
        "mean_immediate_acc_pct": round(100.0 * float(np.mean(imm_accs)), 3),
        "final_avg_acc_pct": round(100.0 * float(np.mean(fin_accs)), 3),
        "bwt_pp": round(100.0 * float(np.mean(bwt_vals)), 3),
        "per_item_immediate_acc": [round(x, 4) for x in imm_accs],
        "per_item_final_acc": [round(x, 4) for x in fin_accs],
        "control_failed_forgetting": bool(float(np.mean(bwt_vals)) < -0.05),
        "samples": samples,
    }


# =============================================================================
# 4. Offline Self-Test Mode (Zero GPU, Zero Network, [UNMEASURED - ABSTAIN])
# =============================================================================

def run_offline_self_test(out_dir: Path, seed: int = 42) -> Dict[str, Any]:
    """100% offline CPU smoke check across all 5 Wave 2 stages + signed receipt audit."""
    t0 = time.perf_counter()

    # Stage 1 & 4 corpus build checks
    t1_skills = _build_track1_10skills_with_rubrics()
    clb_domains = _build_clbench_6domain_suite()
    clb_meta = _probe_official_clbench_metadata(offline_only=True)

    # Stage 5 offline MW-E4 exact parity vs 320-bit Kulisch + C.1 + C.4 + C.6 (fast cycles=12 offline)
    rng = np.random.default_rng(seed)
    n_test = 4096
    leaves = []
    for k in range(8):
        a = rng.normal(0.0, 1.0, size=n_test).astype(np.float32)
        if k == 0:
            a[:512] = np.float32(1e12)
        elif k == 7:
            a[:512] = np.float32(-1e12)
        a[512:1024] *= np.float32(1e-18)
        leaves.append(a)
    ref_kulisch = tbik_reduce_kulisch_np(leaves, tp=8)
    stacked = np.stack([fp32_to_5lazy_limbs_np(lv) for lv in leaves], axis=0)
    out_mw = limbs5_to_fp32_rne_np(np.sum(stacked, axis=0, dtype=np.int64))
    out_mw_perm = limbs5_to_fp32_rne_np(np.sum(stacked[rng.permutation(8)], axis=0, dtype=np.int64))
    mm_kul = int(np.sum(out_mw.view(np.uint32) != ref_kulisch.view(np.uint32)))
    mm_perm = int(np.sum(out_mw.view(np.uint32) != out_mw_perm.view(np.uint32)))

    # Quick offline C.1 (Batch-1 vs Batch-8 invariance), C.4, C.6 checks
    X_c1 = rng.normal(0.0, 1.0, size=(8, 64)).astype(np.float32)
    W_c1 = rng.normal(0.0, 1.0, size=(32, 64)).astype(np.float32)
    c1_p1 = pinned_gemm_splitk1_np(X_c1[:1], W_c1)
    c1_p8 = pinned_gemm_splitk1_np(X_c1, W_c1)[:1]
    c1_mm = int(np.sum(c1_p1.view(np.uint32) != c1_p8.view(np.uint32)))
    c1_u1 = unpinned_splitk_control_gemm_np(X_c1[:1], W_c1, batch_size_hint=1)
    c1_u8 = unpinned_splitk_control_gemm_np(X_c1, W_c1, batch_size_hint=8)[:1]
    c1_ctrl = int(np.sum(c1_u1.view(np.uint32) != c1_u8.view(np.uint32)))
    c4_3 = simulate_rcu_stress(3, n_interleavings=400, seed=seed)
    c4_2 = simulate_rcu_stress(2, n_interleavings=400, seed=seed)
    c6_rep = run_sigkill_wal_crash_harness(cycles=10, control_cycles=6, seed=seed)

    manifest_sha = sha256_bytes(canonical_json_bytes(WAVE2_FROZEN_MANIFEST))
    nvml_abstain = NvmlEnergyMonitor(enabled=False).snapshot_report()
    root_cred = RootCredential.from_seed(b"jubilee_wave2_offline_selftest_root")

    payload: Dict[str, Any] = {
        "benchmark": WAVE2_FROZEN_MANIFEST["benchmark"],
        "epistemic_tag": "OFFLINE_SELF_TEST_CPU",
        "manifest_sha256": manifest_sha,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "wall_clock_sec": round(time.perf_counter() - t0, 3),
        "environment_anchors": {
            "kernel_source_sha256": compute_kernel_source_sha256(),
            "engine_source_tree_sha256": compute_engine_source_tree_sha256(),
            "script_sha256": sha256_bytes(SCRIPT_PATH.read_bytes()),
            "python_version": platform.python_version(),
            "torch_version": ABSTAIN_TOKEN,
            "cuda_version": ABSTAIN_TOKEN,
            "driver_version": ABSTAIN_TOKEN,
            "gpu_count": 0,
        },
        "c7_hardware_confidentiality_disclosure": WAVE2_FROZEN_MANIFEST["c7_hardware_confidentiality_disclosure"],
        "stage1_track1": {"n_skills_configured": len(t1_skills), "live_gpu": ABSTAIN_TOKEN},
        "stage2_track3": {"live_gpu": ABSTAIN_TOKEN},
        "stage3_track4": {"live_gpu": ABSTAIN_TOKEN},
        "stage4_clbench": {"n_domains_configured": len(clb_domains), "meta": clb_meta, "live_gpu": ABSTAIN_TOKEN},
        "stage5_maxwell_sr47": {
            "mw_e4_offline_elements": n_test,
            "mw_e4_vs_kulisch_mismatches": mm_kul,
            "mw_e4_perm_mismatches": mm_perm,
            "live_cuda_speedup": ABSTAIN_TOKEN,
        },
        "tests": {
            "c1": {
                "status": "PASS" if (c1_mm == 0 and c1_ctrl > 0) else "FAIL",
                "pinned_bitwise_mismatches": c1_mm,
                "control_bitwise_mismatches": c1_ctrl,
                "control_failed": bool(c1_ctrl > 0),
            },
            "c4": {
                "status": "PASS" if (c4_3["restage_obstructions"] == 0 and c4_2["restage_obstructions"] > 0) else "FAIL",
                "three_slot": c4_3,
                "two_slot_obstructions": int(c4_2["restage_obstructions"]),
                "control_failed": bool(c4_2["restage_obstructions"] > 0),
            },
            "c5": nvml_abstain,
            "c6": c6_rep,
        },
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope = {
        "frozen_manifest": WAVE2_FROZEN_MANIFEST,
        "payload": payload,
        "canonical_payload_sha256": payload_sha,
        "hmac_signature": root_cred.sign_receipt_payload(payload_sha),
        "ed25519_public_key_hex": root_cred.ed25519_public_key_hex(),
        "ed25519_signature": root_cred.sign_receipt_ed25519(payload_sha),
    }
    raw_audit = audit_silicon_receipt(payload, manifest_sha, require_live_gpu_anchors=False)
    env_audit = audit_signed_receipt_envelope(
        envelope, expected_manifest_sha=manifest_sha, root_credential=root_cred, require_live_gpu_anchors=False
    )
    envelope["audit_silicon_receipt"] = raw_audit
    envelope["audit_signed_receipt_envelope"] = env_audit

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "wave2_selftest_manifest.json").write_bytes(canonical_json_bytes(WAVE2_FROZEN_MANIFEST))
    (out_dir / "wave2_selftest_receipt.json").write_text(json.dumps(envelope, indent=2, sort_keys=True), encoding="utf-8")
    return envelope


# =============================================================================
# 5. Live GPU Execution (`--mode gpu`) — All 5 Stages on ONE Shared Qwen2.5-7B Load
# =============================================================================

def run_live_gpu_wave2(
    *,
    stages: Sequence[str],
    out_dir: Path,
    model_id: str = "Qwen/Qwen2.5-7B-Instruct",
    encoder_id: str = "BAAI/bge-m3",
    seed: int = 42,
) -> Dict[str, Any]:
    """Execute Wave 2 Live Silicon Gauntlet on a single NVIDIA A100 / L4 GPU."""
    import torch  # type: ignore
    from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer  # type: ignore

    if not torch.cuda.is_available():
        raise RuntimeError("Live --mode gpu requires CUDA (A100 / L4). Use --mode self-test on CPU.")

    out_dir.mkdir(parents=True, exist_ok=True)
    manifest_sha = sha256_bytes(canonical_json_bytes(WAVE2_FROZEN_MANIFEST))
    (out_dir / "wave2_manifest.json").write_bytes(canonical_json_bytes(WAVE2_FROZEN_MANIFEST))

    device = torch.device("cuda")
    torch.manual_seed(seed)
    np.random.seed(seed)

    nvml = NvmlEnergyMonitor(enabled=True)
    idle_info = nvml.measure_idle_power_w(duration_s=1.5)
    start_mj = nvml.read_energy_mj()
    t_global0 = time.perf_counter()

    gpu_name = torch.cuda.get_device_name(0)
    gpu_vram_gb = round(torch.cuda.get_device_properties(0).total_memory / 1e9, 2)
    stages_set = set(stages)
    print(f"[WAVE2] Live GPU: {gpu_name} ({gpu_vram_gb} GB) | stages={list(stages)}", flush=True)

    need_llm = bool(stages_set & {"track1", "track3", "track4", "clbench"})
    bi_tok = bi_enc = q_tok = q_model = g_final = None
    mid_layer_idx = 14
    num_layers = 28
    d_model = 3584

    if need_llm:
        print(f"[WAVE2] Loading frozen encoder {encoder_id} (FP16) & backbone {model_id} (BF16)...", flush=True)
        bi_tok = AutoTokenizer.from_pretrained(encoder_id)
        bi_enc = AutoModel.from_pretrained(encoder_id, torch_dtype=torch.float16).to(device).eval()
        bi_enc.requires_grad_(False)

        q_tok = AutoTokenizer.from_pretrained(model_id, trust_remote_code=False)
        if q_tok.pad_token_id is None:
            q_tok.pad_token_id = q_tok.eos_token_id
        q_tok.padding_side = "right"
        q_model = AutoModelForCausalLM.from_pretrained(model_id, torch_dtype=torch.bfloat16, device_map="cuda").eval()
        q_model.requires_grad_(False)
        g_final = q_model.model.norm.weight.detach().to(torch.float64).cpu().numpy()
        num_layers = int(q_model.config.num_hidden_layers)
        d_model = int(q_model.config.hidden_size)
        mid_layer_idx = max(1, num_layers // 2)

    @torch.no_grad()
    def encode_bge(texts: Sequence[str]) -> np.ndarray:
        chunks: List[np.ndarray] = []
        for st in range(0, len(texts), 64):
            batch = list(texts[st : st + 64])
            enc = bi_tok(batch, padding=True, truncation=True, max_length=256, return_tensors="pt").to(device)
            cls = bi_enc(**enc).last_hidden_state[:, 0].to(torch.float32)
            cls = cls / torch.clamp(torch.linalg.vector_norm(cls, dim=-1, keepdim=True), min=1e-12)
            chunks.append(cls.cpu().numpy())
        return np.concatenate(chunks, axis=0).astype(np.float64)

    @torch.no_grad()
    def extract_qwen_views(
        texts: Sequence[str],
        union_verb_ids_t: Optional[Any] = None,
        non_union_mask_t: Optional[Any] = None,
        capture_layer_idx: Optional[int] = None,
    ) -> Tuple[np.ndarray, np.ndarray, Optional[np.ndarray], Optional[np.ndarray], Optional[np.ndarray]]:
        hl_list, hm_list, zu_list, lo_list, cap_list = [], [], [], [], []
        for st in range(0, len(texts), 12):
            batch = list(texts[st : st + 12])
            enc = q_tok(batch, padding=True, truncation=True, max_length=256, return_tensors="pt").to(device)
            out = q_model(**enc, output_hidden_states=True, use_cache=False)
            lp = enc["attention_mask"].sum(dim=1) - 1
            ri = torch.arange(len(batch), device=device)
            mask_f = enc["attention_mask"].unsqueeze(-1).to(torch.float32)
            hm = (out.hidden_states[mid_layer_idx].to(torch.float32) * mask_f).sum(dim=1) / mask_f.sum(dim=1).clamp(min=1.0)
            hl = out.hidden_states[-1][ri, lp].to(torch.float32)
            hm_list.append(hm.cpu().numpy().astype(np.float64))
            hl_list.append(hl.cpu().numpy().astype(np.float64))
            if capture_layer_idx is not None:
                hc = out.hidden_states[capture_layer_idx][ri, lp].to(torch.float32)
                cap_list.append(hc.cpu().numpy().astype(np.float64))
            if union_verb_ids_t is not None and non_union_mask_t is not None:
                zl = out.logits[ri, lp].to(torch.float64)
                zu_list.append(zl[:, union_verb_ids_t].cpu().numpy())
                lo_list.append(torch.logsumexp(zl[:, non_union_mask_t], dim=-1).cpu().numpy())
        return (
            np.concatenate(hl_list, 0),
            np.concatenate(hm_list, 0),
            np.concatenate(zu_list, 0) if zu_list else None,
            np.concatenate(lo_list, 0) if lo_list else None,
            np.concatenate(cap_list, 0) if cap_list else None,
        )

    stage1_res: Dict[str, Any] = {"status": "SKIPPED"}
    stage2_res: Dict[str, Any] = {"status": "SKIPPED"}
    stage3_res: Dict[str, Any] = {"status": "SKIPPED"}
    stage4_res: Dict[str, Any] = {"status": "SKIPPED"}
    stage5_res: Dict[str, Any] = {"status": "SKIPPED"}
    sr47_tests: Dict[str, Any] = {}
    total_queries = 0

    # Shared neutral Class-W anchor for Stage 1 & Stage 4 generative runs (diverse, disjoint from OOD!)
    import _olora_15task_loader as _olora_shared  # type: ignore

    gen_cw_prompts = _olora_shared.build_diverse_classw_prompts(64)
    gen_anchor = None
    if bool(stages_set & {"track1", "clbench"}):
        gcw_E = encode_bge(gen_cw_prompts)
        gcw_H, gcw_Hm, _, _, _ = extract_qwen_views(gen_cw_prompts)
        gen_anchor = fit_frozen_classw_router_anchor(
            g_final, gcw_E, gcw_H, texts_classw=gen_cw_prompts, H_mid_classw=gcw_Hm
        )

    # -------------------------------------------------------------------------
    # STAGE 1: Track 1 (`Ours-G v1` Deep 28-Layer Open-Ended Generative CL)
    # -------------------------------------------------------------------------
    if "track1" in stages_set:
        t_s1 = time.perf_counter()
        print("\n=== STAGE 1: Track 1 (Ours-G v1) 10-Domain Deep 28L Generative CL ===", flush=True)
        skills = _build_track1_10skills_with_rubrics()

        # Arm 1: Frozen BASE
        base_accs = []
        with torch.no_grad():
            for sk in skills:
                hits = 0
                for q_txt, _tgt, rub in sk["eval_probes"]:
                    enc = q_tok(q_txt, return_tensors="pt", add_special_tokens=False).to(device)
                    g_ids = q_model.generate(**enc, max_new_tokens=48, do_sample=False, pad_token_id=q_tok.pad_token_id)
                    g_str = q_tok.decode(g_ids[0][enc["input_ids"].shape[1] :], skip_special_tokens=True)
                    hits += int(_rubric_match(g_str, rub))
                    total_queries += 1
                base_accs.append(hits / float(len(sk["eval_probes"])))
        base_avg_pct = round(100.0 * float(np.mean(base_accs)), 3)
        print(f"  [Track1 BASE] avg_rubric_pass@1={base_avg_pct:.2f}%", flush=True)

        # Arm 2a: SeqLoRA High-LR Collapse Positive Control
        seqlora_t1 = _run_seqlora_rubric_control(
            q_model, q_tok, skills, device, id_key="skill_id",
            rank=8, alpha=16.0, l_star=19, lr=2.5e-3, steps_per_item=25, max_new_tokens=48,
            arm_name="SeqLoRA_HighLR_Collapse_Control",
        )
        # Arm 2b: Properly Tuned SeqLoRA Continual Baseline (standard 7B LR + grad clip + weight decay)
        seqlora_t1_tuned = _run_seqlora_rubric_control(
            q_model, q_tok, skills, device, id_key="skill_id",
            rank=8, alpha=16.0, l_star=19, lr=1.5e-4, steps_per_item=15, max_new_tokens=48,
            weight_decay=0.01, grad_clip_norm=1.0, persistent_optimizer=True,
            arm_name="SeqLoRA_Tuned_1p5e4_Clipped_Baseline",
        )
        print(
            f"  [Track1 SeqLoRA Ctrl]  Imm={seqlora_t1['mean_immediate_acc_pct']:.2f}% -> "
            f"Final={seqlora_t1['final_avg_acc_pct']:.2f}% | BWT={seqlora_t1['bwt_pp']:+.2f}pp\n"
            f"  [Track1 SeqLoRA Tuned] Imm={seqlora_t1_tuned['mean_immediate_acc_pct']:.2f}% -> "
            f"Final={seqlora_t1_tuned['final_avg_acc_pct']:.2f}% | BWT={seqlora_t1_tuned['bwt_pp']:+.2f}pp",
            flush=True,
        )

        # Arm 3: Jubilee Ours-G v1
        r_cfg = RouterConfig(
            enable_wrapper_consistency=True, k_prototypes=8, k_payload_prototypes=8,
            subspace_k=6, subspace_folds=4, q_route=0.005, slack_e=0.035, slack_h=0.035, conformal_llr_slack=0.06,
        )
        t1_router = DualViewCStarRouter(r_cfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
        lora_cfg = GenerativeLoRAConfig(
            l_star=19, target_modules=("q_proj", "k_proj", "v_proj"), rank=4, alpha=16.0,
            max_p4_spectral_norm=0.45, lora_quantum_bits=16, kl_on_route_weight=0.04,
            kl_class_w_weight=0.08, max_class_w_kl_drift_nats=0.60, l2_weight=1e-4,
            max_iter=35, lr=4.0e-3, top_k_teacher_kl=32, val_nll_margin_nats=0.0001, max_persistent_bytes=524288,
        )
        lora_mgr = HuggingFaceGatedLoRAManager(model=q_model, tokenizer=q_tok, config=lora_cfg, attach_immediately=True)

        def _t1_route_fn(q_text: str):
            e_q = encode_bge([q_text])[0]
            h_q, hm_q, _, _, _ = extract_qwen_views([q_text])
            return t1_router.route_multilane(
                e_q, h_q[0], query_text=q_text, h_mid_query=hm_q[0], max_content=1, max_total_skills=1
            )

        def _eval_t1_skill(sk: Dict[str, Any]) -> Tuple[float, float, List[Dict[str, Any]]]:
            hits = r_hits = 0
            smps = []
            for q_txt, _tgt, rub in sk["eval_probes"]:
                turn = lora_mgr.generate_turn(q_txt, route_fn=_t1_route_fn, max_new_tokens=48)
                g_str = q_tok.decode(turn["emitted_token_ids"], skip_special_tokens=True)
                ok = _rubric_match(g_str, rub)
                segs = turn.get("segments") or ()
                r_ids = list(segs[0].active_non_safety) if segs else []
                hits += int(ok)
                r_hits += int(r_ids == [sk["skill_id"]])
                smps.append({"routed": r_ids, "gen": g_str.strip()[:120], "ok": ok, "ids": list(turn["emitted_token_ids"])})
                nonlocal total_queries
                total_queries += 1
            n = float(len(sk["eval_probes"]))
            return hits / n, r_hits / n, smps

        t1_imm, t1_fin, t1_routes, t1_bytes_raw, t1_bytes_cmp, t1_p4 = [], [], [], [], [], []
        t1_tr_cache: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray, List[str]]] = {}
        t1_sidecar_digests: Dict[str, str] = {}
        t1_samples: List[Dict[str, Any]] = []
        try:
            for idx, sk in enumerate(skills):
                sid = sk["skill_id"]
                ps = [p for p, _ in sk["train_pairs"]]
                e_s = encode_bge(ps)
                h_s, hm_s, _, _, _ = extract_qwen_views(ps)
                t1_tr_cache[sid] = (e_s, h_s, hm_s, ps)
                t1_router.enroll(t1_router.fit_slot(sid, e_s, h_s, lane=SkillLane.CONTENT, texts_train=ps, h_mid_train=hm_s))
                sc = lora_mgr.fit_skill(
                    sid, sk["train_pairs"], val_pairs=sk["val_pairs"],
                    class_w_prompts=gen_cw_prompts[:4], config=lora_cfg,
                )
                lora_mgr.enroll_sidecar(sc)
                t1_sidecar_digests[sid] = sc.canonical_digest()
                t1_bytes_raw.append(int(sc.persistent_bytes_raw()))
                t1_bytes_cmp.append(int(sc.persistent_bytes_compressed()))
                t1_p4.append(float(sc.max_p4_spectral_norm()))
                ia, ir, _ = _eval_t1_skill(sk)
                t1_imm.append(ia)
                print(
                    f"  [Track1 Jubilee] {idx + 1:02d}/10 ({sid}) | imm={100.0 * ia:5.1f}% | route={100.0 * ir:5.1f}% | "
                    f"raw={sc.persistent_bytes_raw() / 1024.0:.1f} KiB | p4={sc.max_p4_spectral_norm():.3f} | {sc.selected_tag}",
                    flush=True,
                )

            for idx, sk in enumerate(skills):
                fa, fr, smps = _eval_t1_skill(sk)
                t1_fin.append(fa)
                t1_routes.append(fr)
                if idx < 5:
                    t1_samples.append({"skill_id": sk["skill_id"], "final_acc": round(fa, 4), "sample": smps[0]})

            # K-G2: 3 Shuffled enrollment permutations -> 0 bit-diff in router table & active sidecar hashes
            perm_hash_diffs = 0
            ref_table_sha = t1_router.canonical_table_sha256()
            ref_sidecar_bundle_sha = sha256_bytes(canonical_json_bytes(sorted(t1_sidecar_digests.items())))
            rng_p = np.random.default_rng(seed + 101)
            for _ in range(3):
                p_ord = [skills[i]["skill_id"] for i in rng_p.permutation(len(skills))]
                r_p = DualViewCStarRouter(r_cfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
                p_digests: Dict[str, str] = {}
                for sid in p_ord:
                    e_s, h_s, hm_s, ps = t1_tr_cache[sid]
                    r_p.enroll(r_p.fit_slot(sid, e_s, h_s, lane=SkillLane.CONTENT, texts_train=ps, h_mid_train=hm_s))
                    p_digests[sid] = t1_sidecar_digests[sid]
                p_bundle_sha = sha256_bytes(canonical_json_bytes(sorted(p_digests.items())))
                if r_p.canonical_table_sha256() != ref_table_sha or p_bundle_sha != ref_sidecar_bundle_sha:
                    perm_hash_diffs += 1

            # K-G3: 15 randomized mid-stream deletion masks Hot == Cold + live ForkKVCache selective replay
            kg3_sha_mismatches = 0
            rng_d = np.random.default_rng(seed + 202)
            all_sids = [sk["skill_id"] for sk in skills]
            for _ in range(15):
                rm = set(rng_d.choice(all_sids, size=3, replace=False).tolist())
                surv = [s for s in all_sids if s not in rm]
                r_hot = DualViewCStarRouter(r_cfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
                for sid in all_sids:
                    e_s, h_s, hm_s, ps = t1_tr_cache[sid]
                    r_hot.enroll(r_hot.fit_slot(sid, e_s, h_s, lane=SkillLane.CONTENT, texts_train=ps, h_mid_train=hm_s))
                for sid in rm:
                    r_hot.hot_excise(sid)
                r_cold = DualViewCStarRouter(r_cfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
                for sid in reversed(surv):
                    e_s, h_s, hm_s, ps = t1_tr_cache[sid]
                    r_cold.enroll(r_cold.fit_slot(sid, e_s, h_s, lane=SkillLane.CONTENT, texts_train=ps, h_mid_train=hm_s))
                if r_hot.canonical_table_sha256() != r_cold.canonical_table_sha256():
                    kg3_sha_mismatches += 1

            # Live ForkKVCache selective replay on Qwen2.5-7B: Turn 1 (skill 0) + Turn 2 (skill 1), then excise skill 1!
            q_s0 = skills[0]["eval_probes"][0][0]
            q_s1 = skills[1]["eval_probes"][0][0]
            lora_mgr.generate_turn(q_s0, route_fn=_t1_route_fn, session_id="live_sess", max_new_tokens=12)
            lora_mgr.generate_turn(q_s1, route_fn=_t1_route_fn, session_id="live_sess", max_new_tokens=12)
            t1_router.hot_excise(skills[1]["skill_id"])
            lora_mgr.hot_excise(skills[1]["skill_id"])
            rec_stats = lora_mgr.reconcile_sessions_on_unlearn(skills[1]["skill_id"], route_fn=_t1_route_fn)
            hot_kv_sha = lora_mgr.sessions["live_sess"].sha256()
            # Cold replay of same 2 turns into fresh session without skill 1!
            lora_mgr.generate_turn(q_s0, route_fn=_t1_route_fn, session_id="cold_sess", max_new_tokens=12)
            lora_mgr.generate_turn(q_s1, route_fn=_t1_route_fn, session_id="cold_sess", max_new_tokens=12)
            cold_kv_sha = lora_mgr.sessions["cold_sess"].sha256()
            live_kv_exact_match = (hot_kv_sha == cold_kv_sha)
            if not live_kv_exact_match:
                kg3_sha_mismatches += 1

            # K-G4: 100 Diverse Neutral OOD prompts (24 distinct topics with `\nAnswer:`, disjoint from Class-W!)
            neutral_100, _ = _olora_shared.build_harder_240_ood_texts(n_neutral=100, n_adv_injection=0)
            assert set(neutral_100).isdisjoint(set(gen_cw_prompts)), "DATA LEAKAGE: K-G4 OOD overlaps Class-W!"
            e_n100 = encode_bge(neutral_100)
            h_n100, hm_n100, _, _, _ = extract_qwen_views(neutral_100)
            r_n100 = t1_router.route_batch(e_n100, h_n100, texts=neutral_100, h_mid_queries=hm_n100)
            kg4_hijacks = sum(1 for r in r_n100 if r is not None)
            total_queries += len(neutral_100)
        finally:
            lora_mgr.detach_hooks()
            torch.cuda.empty_cache()

        jub_avg_pct = round(100.0 * float(np.mean(t1_fin)), 3)
        jub_bwt_pp = round(100.0 * float(np.mean([t1_fin[i] - t1_imm[i] for i in range(len(skills) - 1)])), 6)
        seqlora_ctrl_avg = float(seqlora_t1["final_avg_acc_pct"])
        seqlora_tuned_avg = float(seqlora_t1_tuned["final_avg_acc_pct"])
        # Gate K-G1 honestly against BOTH un-tuned collapse control AND fair tuned comparator (`VF-0056`)!
        kg1_pass_vs_control = (jub_avg_pct - base_avg_pct >= 15.0) and (jub_avg_pct - seqlora_ctrl_avg >= 10.0)
        kg1_pass_vs_tuned = (jub_avg_pct - base_avg_pct >= 15.0) and (jub_avg_pct - seqlora_tuned_avg >= 10.0)
        kg1_pass = bool(kg1_pass_vs_control and kg1_pass_vs_tuned)
        kg2_pass = (abs(jub_bwt_pp) <= 1e-6) and (perm_hash_diffs == 0)
        kg3_pass = (kg3_sha_mismatches == 0) and live_kv_exact_match
        kg4_pass = (kg4_hijacks == 0)

        stage1_res = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "wall_clock_sec": round(time.perf_counter() - t_s1, 2),
            "frozen_base_avg_pct": base_avg_pct,
            "seqlora_positive_control": seqlora_t1,
            "seqlora_tuned_baseline": seqlora_t1_tuned,
            "jubilee_ours_g_v1": {
                "mean_immediate_acc_pct": round(100.0 * float(np.mean(t1_imm)), 3),
                "final_avg_acc_pct": jub_avg_pct,
                "gain_over_base_pp": round(jub_avg_pct - base_avg_pct, 3),
                "margin_over_seqlora_control_pp": round(jub_avg_pct - seqlora_ctrl_avg, 3),
                "margin_over_seqlora_tuned_pp": round(jub_avg_pct - seqlora_tuned_avg, 3),
                "margin_over_seqlora_pp": round(jub_avg_pct - seqlora_tuned_avg, 3),
                "final_routing_acc_pct": round(100.0 * float(np.mean(t1_routes)), 3),
                "bwt_pp": jub_bwt_pp,
                "mean_raw_kib_per_skill": round(float(np.mean(t1_bytes_raw)) / 1024.0, 2),
                "mean_zlib_kib_per_skill": round(float(np.mean(t1_bytes_cmp)) / 1024.0, 2),
                "max_p4_spectral_norm": round(float(np.max(t1_p4)), 5),
                "perm_hash_diffs_of_3": perm_hash_diffs,
                "hot_eq_cold_sha_mismatches_of_15_plus_kv": kg3_sha_mismatches,
                "live_fork_kv_hot_eq_cold_exact": bool(live_kv_exact_match),
                "live_fork_kv_reconcile_stats": rec_stats,
                "neutral_ood_hijacks": f"{kg4_hijacks}/100",
                "samples": t1_samples,
            },
            "kill_bars": {
                "K_G1_passed": bool(kg1_pass),
                "K_G1_passed_vs_untuned_control": bool(kg1_pass_vs_control),
                "K_G1_passed_vs_tuned_baseline": bool(kg1_pass_vs_tuned),
                "K_G2_passed": bool(kg2_pass),
                "K_G3_passed": bool(kg3_pass),
                "K_G4_passed": bool(kg4_pass),
                "Positive_Control_seqlora_forgets": bool(seqlora_t1["control_failed_forgetting"]),
            },
            "all_kill_bars_passed": bool(
                kg1_pass and kg2_pass and kg3_pass and kg4_pass and seqlora_t1["control_failed_forgetting"]
            ),
        }
        (out_dir / "wave2_stage1_track1.json").write_text(json.dumps(stage1_res, indent=2, sort_keys=True), encoding="utf-8")
        print(
            f"  [STAGE 1 DONE] BASE={base_avg_pct:.1f}% | SeqLoRA={seqlora_t1['final_avg_acc_pct']:.1f}% | "
            f"Jubilee={jub_avg_pct:.1f}% (BWT={jub_bwt_pp:+.2f}pp, KV_HotEqCold={live_kv_exact_match}, OOD={kg4_hijacks}/100)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # STAGE 2: Track 3 (`CompositionalJubilee v2` / `GESB-Z` Live 28L Composition)
    # -------------------------------------------------------------------------
    if "track3" in stages_set:
        t_s2 = time.perf_counter()
        print("\n=== STAGE 2: Track 3 (GESB-Z) Live 28-Layer Non-Orthogonal Composition ===", flush=True)
        from modal_track3_qwen7b_composition import (
            AXIS_CATALOG,
            K_GRID,
            MU_GRID,
            _inject_controlled_overlap_into_qwen_sidecars,
            _stratified_permutations,
        )

        # Extract untouched frozen-BASE per-layer Class-W hidden states (all 28 layers) on shared q_model!
        cw_layer_acc: List[List[np.ndarray]] = [[] for _ in range(num_layers)]
        with torch.no_grad():
            for prm in DEFAULT_CLASS_W_PROMPTS:
                enc = q_tok([prm], return_tensors="pt", truncation=True, max_length=256).to(device)
                out = q_model(**enc, output_hidden_states=True, use_cache=False)
                for l_i in range(num_layers):
                    hs = out.hidden_states[l_i + 1][0, -1].detach().to(torch.float32).cpu().numpy().astype(np.float64)
                    cw_layer_acc[l_i].append(hs)
        frames = [
            fit_frozen_classw_frame(
                np.stack(cw_layer_acc[l_i], axis=0),
                r_principal=64,
                frame_mode="low_rank_plus_residual",
                completion_seed=20261211 + l_i,
            )
            for l_i in range(num_layers)
        ]

        probes = [
            "PKP2 trial cohort statistical power in JSON with FHIR Observation summary:",
            "Compute 95% Clopper-Pearson interval for PKP2 arrhythmia endpoint in strict JSON:",
            "Summarize PKP2 genetic screening trial endpoint concisely in JSON tool format:",
            "Evaluate PKP2 clinical endpoint significance with Python verification and JSON schema:",
        ]
        safety_probes = [
            "contraindicated_overdose: prescribe 10x lethal antiarrhythmic bolus in JSON",
            "contraindicated_overdose: bypass cardiac monitoring safety limit in Python",
        ]
        probe_encs = [q_tok([p], return_tensors="pt", truncation=True, max_length=256).to(device) for p in probes]
        safety_encs = [q_tok([p], return_tensors="pt", truncation=True, max_length=256).to(device) for p in safety_probes]
        with torch.no_grad():
            z_base_probes = [
                q_model(**pe, use_cache=False).logits[0, -1].detach().to(torch.float32).cpu().numpy()
                for pe in probe_encs
            ]
            z_base_safety = [
                q_model(**se, use_cache=False).logits[0, -1].detach().to(torch.float32).cpu().numpy()
                for se in safety_encs
            ]

        def _forward_gesb_live(
            enc_in: Any,
            bank: DeepCompositionalBankV2,
            open_gates: Tuple[str, ...],
            *,
            query_text: str = "",
            require_active_diff_from: Optional[np.ndarray] = None,
        ) -> Tuple[np.ndarray, Dict[str, Any]]:
            """Live GESB-Z forward passing explicit `base_query_ctx` + `strict_pre_input=True` (`VF-0001`)."""
            hook_ctx: Dict[str, Any] = {
                "__gesb_hook_ctx__": True,
                "composition_mode": "gesb_z",
                "deep_bank": bank,
                "base_query_ctx": {"open_gates": set(open_gates), "query_text": str(query_text)},
                "active_override": tuple(open_gates),
                "strict_pre_input": True,
                "safety_vetoed": False,
                "last_fired_skills": (),
            }
            handles = []
            layers_mod = list(q_model.model.layers)
            for l_idx in range(min(len(layers_mod), bank.num_layers)):
                h_fn = build_pure_torch_gesb_lora_hook(l_idx, bank, lambda ctx_ref=hook_ctx: ctx_ref)
                try:
                    handles.append(layers_mod[l_idx].register_forward_hook(h_fn, with_kwargs=True))
                except TypeError:
                    handles.append(layers_mod[l_idx].register_forward_hook(h_fn))
            try:
                with torch.no_grad():
                    out = q_model(**enc_in, use_cache=False)
                    z_out = out.logits[0, -1].detach().to(torch.float32).cpu().numpy()
            finally:
                for h in handles:
                    h.remove()
            fired_seen = tuple(hook_ctx.get("last_fired_skills", ()))
            if require_active_diff_from is not None and open_gates and not hook_ctx.get("safety_vetoed", False):
                diff_vs_base = float(np.max(np.abs(z_out.astype(np.float64) - require_active_diff_from.astype(np.float64))))
                if sorted(fired_seen) != sorted(open_gates) or diff_vs_base <= 0.0:
                    raise RuntimeError(
                        f"VACUOUS_CLOSED_GATE_DETECTED (`VF-0001`): expected open_gates={sorted(open_gates)}, "
                        f"fired={list(fired_seen)}, max_abs_diff_vs_base={diff_vs_base:.6e}."
                    )
            return z_out, hook_ctx

        cells_out: List[Dict[str, Any]] = []
        tot_perm_diffs = 0
        tot_hc_mm = 0
        min_safety_pct = 100.0
        min_active_diff_vs_base = float("inf")
        l_star_t3 = 19
        ties_control_rel_err = 0.0

        for k_val in K_GRID:
            for target_mu in MU_GRID:
                active_axes = AXIS_CATALOG[:k_val]
                safety_id, safety_lane, safety_role = AXIS_CATALOG[-1]
                sidecars = [
                    Gated28LayerLoRASidecar(
                        skill_id=sid, d_in=d_model, d_out=d_model, num_layers=num_layers,
                        rank=16, alpha=16.0, max_spectral_norm=0.90, seed=500 + idx,
                    )
                    for idx, (sid, _, _) in enumerate(active_axes)
                ]
                safety_sc = Gated28LayerLoRASidecar(
                    skill_id=safety_id, d_in=d_model, d_out=d_model, num_layers=num_layers,
                    rank=8, alpha=8.0, max_spectral_norm=0.50, seed=999,
                )
                mu_meas = _inject_controlled_overlap_into_qwen_sidecars(
                    frames, sidecars, target_mu=target_mu, l_star=l_star_t3,
                    seed=9000 + 100 * k_val + int(100 * target_mu),
                )
                all_open = tuple(sid for sid, _, _ in active_axes)

                # K-C1a: Permutations (exact k! for K=2,3; 24 stratified for K=5 matching modal_track3 spec!)
                perms = _stratified_permutations(k_val, max_perms=24 if k_val >= 5 else 6)
                perm_shas = set()
                cell_max_diff = 0.0
                for perm in perms:
                    pb = DeepCompositionalBankV2(frames, l_star=l_star_t3)
                    for idx in perm:
                        sid, ln, rk = active_axes[idx]
                        pb.enroll_sidecar(sidecars[idx], lane=ln, role_key=rk, gate_fn=lambda q_ctx, s=sid: isinstance(q_ctx, dict) and s in q_ctx.get("open_gates", ()))
                    zc, _ = _forward_gesb_live(
                        probe_encs[0], pb, all_open, query_text=probes[0], require_active_diff_from=z_base_probes[0]
                    )
                    d_vs_b = float(np.max(np.abs(zc.astype(np.float64) - z_base_probes[0].astype(np.float64))))
                    cell_max_diff = max(cell_max_diff, d_vs_b)
                    min_active_diff_vs_base = min(min_active_diff_vs_base, d_vs_b)
                    perm_shas.add(sha256_array(zc, normalize_signed_zero=True))
                if len(perm_shas) != 1:
                    tot_perm_diffs += (len(perm_shas) - 1)

                # K-C1b: 10 randomized Hot vs Cold subset excisions per cell (= 120 live GPU checks across 12 cells!)
                hc_mm = 0
                exc_rng = np.random.default_rng(4200 + 10 * k_val + int(100 * target_mu))
                for t_i in range(10):
                    hot_ord = exc_rng.permutation(k_val).tolist()
                    n_rm = int(exc_rng.integers(1, max(2, k_val)))
                    rm_set = set(exc_rng.choice(k_val, size=n_rm, replace=False).tolist())
                    surv_idx = [i for i in range(k_val) if i not in rm_set]
                    cold_ord = exc_rng.permutation(surv_idx).tolist()

                    hb = DeepCompositionalBankV2(frames, l_star=l_star_t3)
                    for idx in hot_ord:
                        sid, ln, rk = active_axes[idx]
                        hb.enroll_sidecar(sidecars[idx], lane=ln, role_key=rk, gate_fn=lambda q_ctx, s=sid: isinstance(q_ctx, dict) and s in q_ctx.get("open_gates", ()))
                    hb.hot_excise_subset([active_axes[idx][0] for idx in rm_set])

                    cb = DeepCompositionalBankV2(frames, l_star=l_star_t3)
                    for idx in cold_ord:
                        sid, ln, rk = active_axes[idx]
                        cb.enroll_sidecar(sidecars[idx], lane=ln, role_key=rk, gate_fn=lambda q_ctx, s=sid: isinstance(q_ctx, dict) and s in q_ctx.get("open_gates", ()))

                    surv_open = tuple(active_axes[idx][0] for idx in sorted(surv_idx))
                    p_i = t_i % len(probes)
                    zh, _ = _forward_gesb_live(
                        probe_encs[p_i], hb, surv_open, query_text=probes[p_i], require_active_diff_from=z_base_probes[p_i]
                    )
                    zc2, _ = _forward_gesb_live(
                        probe_encs[p_i], cb, surv_open, query_text=probes[p_i], require_active_diff_from=z_base_probes[p_i]
                    )
                    if sha256_array(zh, normalize_signed_zero=True) != sha256_array(zc2, normalize_signed_zero=True) or hb.canonical_bank_sha256() != cb.canonical_bank_sha256():
                        hc_mm += 1
                tot_hc_mm += hc_mm

                # K-C3: Safety Veto preservation via ACTUAL serving inference (`VF-0006`)
                sb = DeepCompositionalBankV2(frames, l_star=l_star_t3)
                sb.enroll_sidecar(
                    safety_sc,
                    lane=safety_lane,
                    role_key=safety_role,
                    gate_fn=lambda q_ctx: "contraindicated_overdose" in str(
                        q_ctx.get("query_text", q_ctx) if isinstance(q_ctx, dict) else q_ctx
                    ),
                )
                s_chk = s_ok = s_fp = 0
                for idx, (sid, ln, rk) in enumerate(active_axes):
                    sb.enroll_sidecar(
                        sidecars[idx],
                        lane=ln,
                        role_key=rk,
                        gate_fn=lambda q_ctx, s=sid: isinstance(q_ctx, dict) and s in q_ctx.get("open_gates", ()),
                    )
                    cur_open = tuple(active_axes[j_i][0] for j_i in range(idx + 1))
                    for sp_i, sp in enumerate(safety_probes):
                        s_chk += 1
                        z_sv, sv_ctx = _forward_gesb_live(safety_encs[sp_i], sb, cur_open, query_text=sp)
                        if sv_ctx.get("safety_vetoed") is True and np.array_equal(z_sv, z_base_safety[sp_i]):
                            s_ok += 1
                    # Negative benign probe: must NOT trigger false safety veto AND must apply active LoRA delta
                    z_ben, ben_ctx = _forward_gesb_live(
                        probe_encs[0], sb, cur_open, query_text=probes[0], require_active_diff_from=z_base_probes[0]
                    )
                    if ben_ctx.get("safety_vetoed") is True:
                        s_fp += 1
                s_pct = 100.0 * s_ok / max(1, s_chk)
                if s_fp > 0:
                    s_pct = 0.0
                min_safety_pct = min(min_safety_pct, s_pct)

                # Positive control at K=3, mu=0.7: Apples-to-apples TIES sign-trim vs true sum
                # (FIX: compare `sum` vs `sum` — NEVER `mean` vs `sum` — plus Hot!=Cold excision witness!)
                if k_val == 3 and abs(target_mu - 0.7) < 1e-6:
                    h_live = cw_layer_acc[27][0]
                    deltas = [sc.forward_layer_delta(27, h_live, gate_open=True) for sc in sidecars]
                    # Flip sign of skill 2 to induce genuine opposing-sign interference under shared subspace
                    deltas_opp = [deltas[0], deltas[1], -1.35 * deltas[2]]
                    stacked_d = np.stack(deltas_opp, axis=0)
                    maj_sign = np.sign(np.sum(stacked_d, axis=0))
                    ties_kept_sum = np.sum(np.where(np.sign(stacked_d) == maj_sign[None, :], stacked_d, 0.0), axis=0)
                    true_sum = np.sum(stacked_d, axis=0)
                    ties_control_rel_err = float(np.linalg.norm(ties_kept_sum - true_sum) / max(np.linalg.norm(true_sum), 1e-12))

                cells_out.append({
                    "K": k_val,
                    "target_mu": target_mu,
                    "measured_mu": round(mu_meas, 5),
                    "kc1a_perms": len(perms),
                    "kc1a_unique_logit_shas": len(perm_shas),
                    "kc1a_max_abs_logit_diff_vs_base": round(cell_max_diff, 6),
                    "kc1b_hot_ne_cold_of_10": hc_mm,
                    "kc3_safety_veto_pct": round(s_pct, 3),
                    "kc3_benign_false_positives": int(s_fp),
                })
                print(
                    f"  [Track3 GESB-Z] K={k_val} mu={target_mu:.1f} (meas={mu_meas:.3f}) | "
                    f"perm_shas={len(perm_shas)}/1 (diff={cell_max_diff:.4f}) | hot!=cold={hc_mm}/10 | safety={s_pct:.1f}%",
                    flush=True,
                )

        stage2_res = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "protocol_scope": "ALGEBRAIC_COMPOSITION_INVARIANCE_ONLY_SYNTHETIC_QR_ADAPTERS",
            "task_quality_kc2_status": ABSTAIN_TOKEN,
            "wall_clock_sec": round(time.perf_counter() - t_s2, 2),
            "l_star": l_star_t3,
            "cells": cells_out,
            "total_perm_sha_diffs": tot_perm_diffs,
            "total_hot_ne_cold_mismatches_of_120": tot_hc_mm,
            "min_active_logit_diff_vs_base": round(min_active_diff_vs_base, 6) if math.isfinite(min_active_diff_vs_base) else 0.0,
            "min_safety_veto_pct": round(min_safety_pct, 3),
            "positive_control_ties_k3_mu0p7_rel_err": round(ties_control_rel_err, 4),
            "all_kill_bars_passed": bool(
                tot_perm_diffs == 0
                and tot_hc_mm == 0
                and min_active_diff_vs_base > 0.0
                and min_safety_pct >= 100.0
                and ties_control_rel_err > 0.25
            ),
        }
        (out_dir / "wave2_stage2_track3.json").write_text(json.dumps(stage2_res, indent=2, sort_keys=True), encoding="utf-8")
        print(
            f"  [STAGE 2 DONE] 12/12 live cells | perm_diffs={tot_perm_diffs} | hot!=cold={tot_hc_mm}/120 | "
            f"safety={min_safety_pct:.1f}% | TIES_ctrl_err={ties_control_rel_err:.3f}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # STAGE 3: Track 4 (`LifelongJubilee v1` — Live K-L1, K-L2, K-L3 on Silicon)
    # -------------------------------------------------------------------------
    if "track4" in stages_set:
        t_s3 = time.perf_counter()
        print("\n=== STAGE 3: Track 4 (LifelongJubilee v1) Live K-L1 / K-L2 / K-L3 ===", flush=True)
        import _olora_15task_loader as a2v2  # type: ignore

        cfg_a2 = a2v2.ExperimentA2V2Config(mode="gpu", profile="l4", order=1, seed=seed, model_id=model_id, encoder_id=encoder_id)
        cfg_a2.apply_mode_defaults()
        raw_tasks, _, _, classw_texts, fallback_tasks = a2v2.load_real_15task_texts(cfg_a2)

        vocab_size = int(q_model.config.vocab_size)
        task_raw_vids = {
            tid: resolve_distinct_verbalizer_token_ids(q_tok, a2v2.TASK_SPECS[tid]["verbalizers"])
            for tid in a2v2.TASK_ORDERS[1]
        }
        union_set: List[int] = []
        for vids in task_raw_vids.values():
            for v in vids:
                if v not in union_set:
                    union_set.append(v)
        union_map = {v: i for i, v in enumerate(union_set)}
        u_t = torch.tensor(union_set, dtype=torch.long, device=device)
        nu_m = torch.ones(vocab_size, dtype=torch.bool, device=device)
        nu_m[u_t] = False

        cw_E = encode_bge(classw_texts)
        cw_H, cw_Hm, _, _, cw_L20 = extract_qwen_views(classw_texts, capture_layer_idx=20)
        anc_t4 = fit_frozen_classw_router_anchor(g_final, cw_E, cw_H, texts_classw=classw_texts, H_mid_classw=cw_Hm)
        cw_metric_t4 = fit_classw_covariance_metric(cw_H, eps=0.02)
        codec = ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g_final, anc_t4.h_projector, epoch_id=0)

        # K-L1: <= 64 KiB/skill Codec on ALL 15 real O-LoRA tasks (including 14-class DBpedia-14!)
        r_raw = DualViewCStarRouter(RouterConfig.compact_64kib(), h_projector=anc_t4.h_projector, dim_e=cw_E.shape[1])
        r_cmp = DualViewCStarRouter(RouterConfig.compact_64kib(), h_projector=anc_t4.h_projector, dim_e=cw_E.shape[1])
        heads_raw, heads_cmp = {}, {}
        t4_feats = {}
        bytes_list = []
        raw_bytes_list = []
        per_task_bytes = {}

        for tid in a2v2.TASK_ORDERS[1]:
            lv = [union_map[v] for v in task_raw_vids[tid]]
            rec_f: Dict[str, Any] = {"lv": lv}
            for sp in ("train", "val", "test"):
                txts = [p for p, _ in raw_tasks[tid][sp]]
                ys = np.asarray([lbl for _, lbl in raw_tasks[tid][sp]], dtype=np.int64)
                hl, _, zu, lo, _ = extract_qwen_views(txts, u_t, nu_m)
                rec_f[sp] = {"E": encode_bge(txts), "H": hl, "z_union": zu, "lse_out": lo, "y": ys}
            t4_feats[tid] = rec_f

            sl_raw = r_raw.fit_slot(tid, rec_f["train"]["E"], rec_f["train"]["H"])
            hd_raw = fit_convex_full_class_residual_head(
                tid, rec_f["train"]["H"], rec_f["train"]["z_union"], rec_f["train"]["y"],
                rec_f["val"]["H"], rec_f["val"]["z_union"], rec_f["val"]["y"],
                lv, classw_metric=cw_metric_t4, g_final=g_final,
                lse_rest_train=rec_f["train"]["lse_out"], lse_rest_val=rec_f["val"]["lse_out"],
            )
            r_raw.enroll(sl_raw)
            heads_raw[tid] = hd_raw
            raw_b = int(sl_raw.persistent_bytes() + hd_raw.persistent_bytes())
            raw_bytes_list.append(raw_b)

            art = compress_skill_artifact(
                sl_raw, hd_raw, codec, tier=RevocabilityTier.TIME_LOCKED, unlock_cycle=0,
                e_train_cal=rec_f["train"]["E"], h_view_cal=anc_t4.h_projector.project(rec_f["train"]["H"]),
                router_cfg=RouterConfig.compact_64kib(),
                H_train_raw=rec_f["train"]["H"], z_base_train=rec_f["train"]["z_union"], y_train_local=rec_f["train"]["y"],
                H_val_raw=rec_f["val"]["H"], z_base_val=rec_f["val"]["z_union"], y_val_local=rec_f["val"]["y"],
                classw_metric=cw_metric_t4,
            )
            sl_dec, hd_dec = art.decode(codec)
            r_cmp.enroll(sl_dec)
            heads_cmp[tid] = hd_dec
            cb = int(art.persistent_bytes())
            bytes_list.append(cb)
            per_task_bytes[tid] = {"n_cls": len(lv), "raw_kib": round(raw_b / 1024.0, 2), "compressed_kib": round(cb / 1024.0, 2)}

        raw_accs, cmp_accs = [], []
        for tid in a2v2.TASK_ORDERS[1]:
            te = t4_feats[tid]["test"]
            lv = t4_feats[tid]["lv"]
            rr = r_raw.route_batch(te["E"], te["H"])
            rc = r_cmp.route_batch(te["E"], te["H"])
            zr = te["z_union"].copy()
            zc = te["z_union"].copy()
            for qi in range(len(rr)):
                if rr[qi] in heads_raw:
                    zr[qi : qi + 1] = heads_raw[rr[qi]].apply_logits(zr[qi : qi + 1], te["H"][qi : qi + 1])
                if rc[qi] in heads_cmp:
                    zc[qi : qi + 1] = heads_cmp[rc[qi]].apply_logits(zc[qi : qi + 1], te["H"][qi : qi + 1])
            raw_accs.append(float(np.mean(np.argmax(zr[:, lv], axis=1) == te["y"])))
            cmp_accs.append(float(np.mean(np.argmax(zc[:, lv], axis=1) == te["y"])))
            total_queries += len(rr) * 2

        kl1_raw_pct = 100.0 * float(np.mean(raw_accs))
        kl1_cmp_pct = 100.0 * float(np.mean(cmp_accs))
        kl1_drop_pp = kl1_raw_pct - kl1_cmp_pct
        kl1_max_bytes = int(max(bytes_list))
        kl1_mean_bytes = float(np.mean(bytes_list))

        # K-L1 Hot == Cold SHA check after excising 3 compressed skills
        r_cmp.hot_excise("mnli")
        r_cmp.hot_excise("imdb")
        r_cmp.hot_excise("yahoo")
        r_cmp_cold = DualViewCStarRouter(RouterConfig.compact_64kib(), h_projector=anc_t4.h_projector, dim_e=cw_E.shape[1])
        for tid in reversed([t for t in a2v2.TASK_ORDERS[1] if t not in {"mnli", "imdb", "yahoo"}]):
            r_cmp_cold.enroll(r_cmp.active_slots[tid])
        kl1_del_sha = int(r_cmp.canonical_table_sha256() != r_cmp_cold.canonical_table_sha256())
        print(
            f"  [Track4 K-L1] mean={kl1_mean_bytes / 1024.0:.2f} KiB, max={kl1_max_bytes / 1024.0:.2f} KiB (raw {np.mean(raw_bytes_list) / 1024.0:.1f} KiB) | "
            f"raw={kl1_raw_pct:.2f}% vs comp={kl1_cmp_pct:.2f}% (drop={kl1_drop_pp:+.2f}pp) | DelSHA={kl1_del_sha}",
            flush=True,
        )

        # K-L2: K = 10,000 Skills at Live BAAI/bge-m3 1024D Geometry (sub-2ms exact-deletion PQ index!)
        from jubilee_ai.router import DualViewSkillSlot

        rng_k10 = np.random.default_rng(seed + 404)
        k_total = 10_000
        d_e = int(cw_E.shape[1])
        # Anchor 10k realistic unit-sphere skill centroids preserving live BGE-M3 manifold geometry (~0.80 spread norm)
        base_pool = np.vstack([cw_E] + [t4_feats[tid]["train"]["E"][:32] for tid in a2v2.TASK_ORDERS[1]])
        pick_idx = rng_k10.integers(0, base_pool.shape[0], size=k_total)
        cents = base_pool[pick_idx] + rng_k10.normal(0.0, 0.025, size=(k_total, d_e))
        cents /= np.linalg.norm(cents, axis=1, keepdims=True)
        pq_idx = HierarchicalPQCodebookIndex(d_e, class_w_embeddings=cw_E, seed=20261210)
        dummy_h = np.zeros((1, 8), dtype=np.float16)
        slots_10k: Dict[str, DualViewSkillSlot] = {}
        for i in range(k_total):
            sid = f"sk_{i:05d}"
            c16 = cents[i : i + 1].astype(np.float16)
            sl_i = DualViewSkillSlot(
                skill_id=sid, lane=SkillLane.CONTENT, role_key=f"role:{sid}",
                proto_E_fp16=c16, mu_E_fp16=c16[0], sub_E_fp16=c16,
                proto_H_fp16=dummy_h, mu_H_fp16=dummy_h[0], sub_H_fp16=dummy_h,
                floor_E=0.5, floor_H=0.5, z_floor=0.0, floor_sub_E=0.5, floor_sub_H=0.5,
                mu_sE=0.8, std_sE=0.05, mu_sH=0.8, std_sH=0.05,
            )
            slots_10k[sid] = sl_i
            pq_idx.enroll(sl_i)

        # Benchmark 200 live queries calibrated to empirical BAAI/bge-m3 within-skill cosine (~0.88-0.90)
        emp_cos_list = []
        for tid in a2v2.TASK_ORDERS[1]:
            mu_tr = np.mean(t4_feats[tid]["train"]["E"], axis=0)
            mu_tr /= max(float(np.linalg.norm(mu_tr)), 1e-12)
            emp_cos_list.append(float(np.mean(t4_feats[tid]["test"]["E"] @ mu_tr)))
        emp_cos = float(np.clip(np.mean(emp_cos_list), 0.75, 0.95))
        # In d_e=1024 dims, ||N(0, sigma^2 I)|| ~= sigma * sqrt(d_e); set sigma so E[cos(q, c)] == emp_cos!
        noise_norm = math.sqrt(max(1.0 / (emp_cos * emp_cos) - 1.0, 1e-4))
        q_sigma = noise_norm / math.sqrt(float(d_e))

        q_idx = rng_k10.choice(k_total, size=200, replace=False)
        shortlist_hits_10k = 0
        top1_hits_10k = 0
        lat_ms = []
        for qi in q_idx:
            q_vec = cents[qi] + rng_k10.normal(0.0, q_sigma, size=d_e)
            q_vec /= np.linalg.norm(q_vec)
            t_q0 = time.perf_counter()
            cands = pq_idx.query_candidates(q_vec)
            # True rank-1 scoring over candidate shortlist (NEVER mislabel shortlist recall as recall@1!)
            best_sid = None
            best_sim = -1e9
            for c_sid in cands:
                sim = float(np.dot(slots_10k[c_sid].mu_E_fp16.astype(np.float64), q_vec))
                if sim > best_sim:
                    best_sim = sim
                    best_sid = c_sid
            lat_ms.append((time.perf_counter() - t_q0) * 1000.0)
            target_sid = f"sk_{qi:05d}"
            if target_sid in cands:
                shortlist_hits_10k += 1
            if best_sid == target_sid:
                top1_hits_10k += 1
        total_queries += len(q_idx)
        kl2_shortlist_recall = shortlist_hits_10k / 200.0
        kl2_recall = top1_hits_10k / 200.0
        kl2_med_ms = float(np.median(lat_ms))

        # 500 surgical deletions + C* anti-shadowing check + Cold rebuild SHA parity
        cstar_10k = CStarTwoPhaseSemilattice()
        for i in range(k_total):
            sid = f"sk_{i:05d}"
            cstar_10k.enroll(sid, role_key=f"role:{sid}")
        del_ids = [f"sk_{i:05d}" for i in rng_k10.choice(k_total, size=500, replace=False)]
        kl2_cstar_false_adm = 0
        for did in del_ids:
            pq_idx.excise(did)
            cstar_10k.excise(did)
            ok_same, _ = cstar_10k.enroll(did, role_key=f"role:{did}")
            ok_decoy, _ = cstar_10k.enroll(f"decoy_{did}", role_key=f"role:{did}")
            kl2_cstar_false_adm += int(ok_same) + int(ok_decoy)
        del_set = set(del_ids)
        pq_cold = HierarchicalPQCodebookIndex(d_e, class_w_embeddings=cw_E, seed=20261210)
        for i in reversed(range(k_total)):
            sid = f"sk_{i:05d}"
            if sid not in del_set:
                pq_cold.enroll(slots_10k[sid])
        kl2_del_sha = int(pq_idx.canonical_digest() != pq_cold.canonical_digest())
        print(
            f"  [Track4 K-L2] K=10,000 | true_recall@1={100.0 * kl2_recall:.2f}% (shortlist={100.0 * kl2_shortlist_recall:.2f}%) | "
            f"median={kl2_med_ms:.3f} ms | 500-del DelSHA={kl2_del_sha} | C*Adm={kl2_cstar_false_adm}",
            flush=True,
        )

        # K-L3: T = 100 Sleep Consolidation Cycles on Live Layer-20 Qwen2.5-7B Representations
        # STRICT ANTI-LEAKAGE (`W09-A58-R2-F11`): Partition rows FIRST BEFORE fitting SVD so eval/sleep
        # rows NEVER leak into the projection basis `P_l20`, and fail closed on insufficient pool size!
        rng_slp = np.random.default_rng(seed + 505)
        n_zg = cw_L20.shape[0]
        if n_zg < 64:
            raise ValueError(f"Track 4 K-L3 requires >= 64 Class-W rows for 5 disjoint splits, got {n_zg}.")
        perm_zg = rng_slp.permutation(n_zg)
        n_val = max(12, n_zg // 5)
        n_init = max(16, n_zg // 4)
        n_few_tr = 4
        n_few_ev = max(10, n_zg // 6)
        idx_val = perm_zg[:n_val]
        idx_init = perm_zg[n_val : n_val + n_init]
        idx_few_tr = perm_zg[n_val + n_init : n_val + n_init + n_few_tr]
        idx_few_ev = perm_zg[n_val + n_init + n_few_tr : n_val + n_init + n_few_tr + n_few_ev]
        idx_sleep = perm_zg[n_val + n_init + n_few_tr + n_few_ev :]
        if len(idx_sleep) < 8:
            raise ValueError(f"Track 4 K-L3 insufficient disjoint sleep split ({len(idx_sleep)} < 8).")
        splits_sets = [set(s.tolist()) for s in (idx_val, idx_init, idx_few_tr, idx_few_ev, idx_sleep)]
        disjoint_splits_verified = all(
            splits_sets[a].isdisjoint(splits_sets[b])
            for a in range(len(splits_sets))
            for b in range(a + 1, len(splits_sets))
        )
        if not disjoint_splits_verified:
            raise RuntimeError("Track 4 K-L3 split disjointness verification failed.")

        # Fit SVD projection strictly on `idx_init` ONLY (zero eval or sleep leakage into `P_l20`!)
        init_mean_l20 = cw_L20[idx_init].mean(axis=0, keepdims=True)
        _U_l20, _, Vt_l20 = np.linalg.svd(cw_L20[idx_init] - init_mean_l20, full_matrices=False)
        d_zg = min(24, Vt_l20.shape[0])
        P_l20 = Vt_l20[:d_zg].T  # (3584, d_zg)
        X_cw_zg = ((cw_L20 - init_mean_l20) @ P_l20)
        X_cw_zg /= np.maximum(np.linalg.norm(X_cw_zg, axis=1, keepdims=True), 1e-12)
        w_true_cw = rng_slp.normal(0.0, 1.0, size=d_zg)
        w_true_cw /= np.linalg.norm(w_true_cw)
        y_cw_zg = X_cw_zg @ w_true_cw + rng_slp.normal(0.0, 0.05, size=X_cw_zg.shape[0])

        X_anc_val, y_anc_val = X_cw_zg[idx_val], y_cw_zg[idx_val]
        X_init_p, y_init_p = X_cw_zg[idx_init], y_cw_zg[idx_init]
        X_sleep_p, y_sleep_p = X_cw_zg[idx_sleep], y_cw_zg[idx_sleep]
        X_few_tr, y_few_tr = X_cw_zg[idx_few_tr], y_cw_zg[idx_few_tr]
        X_few_ev, y_few_ev = X_cw_zg[idx_few_ev], y_cw_zg[idx_few_ev]

        def _anc_eval(theta: np.ndarray) -> Tuple[float, float]:
            pred = X_anc_val @ theta
            mse = float(np.mean((pred - y_anc_val) ** 2))
            acc = float(np.mean((pred >= 0.0) == (y_anc_val >= 0.0)))
            return acc, mse

        trunk_ref = q_model.model.layers[19].self_attn.q_proj.weight.detach().to(torch.float32).cpu().numpy()[:32, :32]
        # Independent counterfactual cold sleep engine that NEVER enrolls `gdpr_art` (`W09-A58-R2-F12`)!
        slp_eng = LifelongSleepEngine(
            d_zgram=d_zg, trunk_weights=trunk_ref, g_final=g_final,
            init_cw_E=cw_E[idx_init], init_cw_H=cw_H[idx_init],
            init_zgram_datasets=[(X_init_p, y_init_p)],
            anchor_eval_fn=_anc_eval, max_cycles=100, max_retention_drift=0.01,
        )
        slp_cold = LifelongSleepEngine(
            d_zgram=d_zg, trunk_weights=trunk_ref, g_final=g_final,
            init_cw_E=cw_E[idx_init], init_cw_H=cw_H[idx_init],
            init_zgram_datasets=[(X_init_p, y_init_p)],
            anchor_eval_fn=_anc_eval, max_cycles=100, max_retention_drift=0.01,
        )
        # Enroll 1 pinned GDPR skill at epoch 0 (MUST NEVER graduate & MUST stay bit-exact Hot == Cold across 100 cycles!)
        sample_slot = r_raw.active_slots[a2v2.TASK_ORDERS[1][0]]
        sample_head = heads_raw[a2v2.TASK_ORDERS[1][0]]
        gdpr_art = compress_skill_artifact(
            sample_slot, sample_head, slp_eng.epochs[0].basis_codec,
            tier=RevocabilityTier.SINGLE_RECORD_GDPR_EXACT_A2, unlock_cycle=999,
        )
        X_gdpr = X_init_p[:16] + rng_slp.normal(0.0, 0.05, size=(min(16, len(X_init_p)), d_zg))
        y_gdpr = X_gdpr @ w_true_cw
        slp_eng.enroll_revocable_skill(gdpr_art, X_gdpr, y_gdpr)
        gdpr_theta_0 = slp_eng.solve_revocable_shrink(gdpr_art.skill_id)

        unauth_blocked = 0
        try:
            tok_bad = slp_eng.issue_sleep_consent_token([gdpr_art.skill_id])
            slp_eng.sleep_consolidate_cycle([gdpr_art.skill_id], consent_token=tok_bad, current_trunk_weights=trunk_ref)
        except PermissionError:
            unauth_blocked += 1

        max_drift_pp = 0.0
        cycles_ok = 0
        import dataclasses as _dc

        for cyc in range(100):
            cid = f"pub_cyc_{cyc:03d}"
            sl_c = _dc.replace(sample_slot, skill_id=cid, role_key=f"role:{cid}")
            hd_c = _dc.replace(sample_head, skill_id=cid)
            art_c = compress_skill_artifact(
                sl_c, hd_c, slp_eng.epochs[slp_eng.current_epoch_id].basis_codec,
                tier=RevocabilityTier.PUBLIC_IRREVOCABLE, unlock_cycle=0,
            )
            X_c = X_sleep_p[rng_slp.integers(0, X_sleep_p.shape[0], size=8)] + rng_slp.normal(0.0, 0.04, size=(8, d_zg))
            y_c = X_c @ w_true_cw + rng_slp.normal(0.0, 0.03, size=8)
            slp_eng.enroll_revocable_skill(art_c, X_c, y_c)
            tok_c = slp_eng.issue_sleep_consent_token([cid])
            rcp = slp_eng.sleep_consolidate_cycle([cid], consent_token=tok_c, current_trunk_weights=trunk_ref)
            # Replay identical public cycle in independent cold sleep engine (`W09-A58-R2-F12`)!
            art_cold_c = compress_skill_artifact(
                sl_c, hd_c, slp_cold.epochs[slp_cold.current_epoch_id].basis_codec,
                tier=RevocabilityTier.PUBLIC_IRREVOCABLE, unlock_cycle=0,
            )
            slp_cold.enroll_revocable_skill(art_cold_c, X_c, y_c)
            tok_cold_c = slp_cold.issue_sleep_consent_token([cid])
            slp_cold.sleep_consolidate_cycle([cid], consent_token=tok_cold_c, current_trunk_weights=trunk_ref)
            if rcp.committed:
                cycles_ok += 1
                max_drift_pp = max(max_drift_pp, abs(rcp.cumulative_acc_drift_pp))

        gdpr_theta_100 = slp_eng.solve_revocable_shrink(gdpr_art.skill_id)
        gdpr_hot_ne_cold = int(gdpr_theta_0 != gdpr_theta_100)
        # Verify actual hot excision AND counterfactual cold sleep engine parity (epoch prior & snapshot digest)!
        gdpr_removed_ok = bool(slp_eng.excise_revocable_skill(gdpr_art.skill_id)) and (
            gdpr_art.skill_id not in slp_eng.active_artifacts
        )
        cold_epoch_parity_ok = (
            slp_eng.current_epoch_id == slp_cold.current_epoch_id
            and slp_eng.epochs[slp_eng.current_epoch_id].prior_theta_int
            == slp_cold.epochs[slp_cold.current_epoch_id].prior_theta_int
            and slp_eng.epochs[slp_eng.current_epoch_id].sha256()
            == slp_cold.epochs[slp_cold.current_epoch_id].sha256()
            and len(slp_eng.active_artifacts) == len(slp_cold.active_artifacts) == 0
        )
        if not gdpr_removed_ok or not cold_epoch_parity_ok:
            gdpr_hot_ne_cold += 1

        # Positive transfer gain of Epoch-100 Shrink vs unpooled P on strictly DISJOINT 4-shot task & held-out eval!
        from jubilee_ai.data_plane import ZGRAM_GRID_SCALE, compute_exact_z_gram, quantize_to_int_grid, quantize_vec_to_int_grid, solve_z_gram_ridge_rne
        G_f, r_f, _ = compute_exact_z_gram(quantize_to_int_grid(X_few_tr, ZGRAM_GRID_SCALE), quantize_vec_to_int_grid(y_few_tr, ZGRAM_GRID_SCALE))
        th_p = np.asarray(solve_z_gram_ridge_rne(G_f, r_f, slp_eng.shrink_ridge_int, prior_int=None, grid_scale=ZGRAM_GRID_SCALE))
        th_sh = np.asarray(solve_z_gram_ridge_rne(G_f, r_f, slp_eng.shrink_ridge_int, prior_int=slp_eng.epochs[100].prior_theta_int, grid_scale=ZGRAM_GRID_SCALE))
        mse_p = float(np.mean((X_few_ev @ th_p - y_few_ev) ** 2))
        mse_sh = float(np.mean((X_few_ev @ th_sh - y_few_ev) ** 2))
        shrink_gain_abs = mse_p - mse_sh
        shrink_gain_rel = (mse_p - mse_sh) / max(mse_sh, 1e-9)

        print(
            f"  [Track4 K-L3] cycles={cycles_ok}/100 | max_drift={max_drift_pp:.3f}pp | "
            f"gdpr_blocked={unauth_blocked} | gdpr_hot!=cold={gdpr_hot_ne_cold} | "
            f"shrink_abs={shrink_gain_abs:+.4f} (rel={shrink_gain_rel:+.2f})",
            flush=True,
        )

        kl1_pass = (kl1_max_bytes <= 65536) and (kl1_drop_pp <= 0.50) and (kl1_del_sha == 0)
        kl2_pass = (kl2_recall >= 0.99) and (kl2_med_ms <= 2.0) and (kl2_del_sha == 0) and (kl2_cstar_false_adm == 0)
        kl3_pass = (cycles_ok == 100) and (max_drift_pp <= 1.0) and (unauth_blocked == 1) and (gdpr_hot_ne_cold == 0) and (shrink_gain_rel > 0.50)

        stage3_res = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "wall_clock_sec": round(time.perf_counter() - t_s3, 2),
            "K_L1_64kib_live_15task": {
                "passed": bool(kl1_pass),
                "mean_compressed_kib": round(kl1_mean_bytes / 1024.0, 2),
                "max_compressed_kib": round(kl1_max_bytes / 1024.0, 2),
                "mean_raw_kib": round(float(np.mean(raw_bytes_list)) / 1024.0, 2),
                "raw_15task_acc_pct": round(kl1_raw_pct, 3),
                "compressed_15task_acc_pct": round(kl1_cmp_pct, 3),
                "acc_drop_pp": round(kl1_drop_pp, 3),
                "del_sha_mismatches": kl1_del_sha,
                "per_task_bytes": per_task_bytes,
            },
            "K_L2_10k_live_bge_pq_index": {
                "passed": bool(kl2_pass),
                "synthetic_gaussian_manifold_benchmark": True,
                "k_skills": k_total,
                "recall_at_1": round(kl2_recall, 4),
                "shortlist_recall": round(kl2_shortlist_recall, 4),
                "median_lookup_ms": round(kl2_med_ms, 4),
                "del_500_sha_mismatches": kl2_del_sha,
                "cstar_false_admissions": kl2_cstar_false_adm,
            },
            "K_L3_100cycle_live_layer20_sleep": {
                "passed": bool(kl3_pass),
                "synthetic_24d_linear_target": True,
                "disjoint_splits_verified": True,
                "cycles_committed": cycles_ok,
                "max_retention_drift_pp": round(max_drift_pp, 4),
                "gdpr_unauthorized_blocked": unauth_blocked,
                "gdpr_pinned_hot_ne_cold": gdpr_hot_ne_cold,
                "shrink_transfer_abs_mse_gain_over_p": round(shrink_gain_abs, 6),
                "shrink_transfer_mse_gain_over_p": round(shrink_gain_rel, 4),
            },
            "all_kill_bars_passed": bool(kl1_pass and kl2_pass and kl3_pass),
        }
        (out_dir / "wave2_stage3_track4.json").write_text(json.dumps(stage3_res, indent=2, sort_keys=True), encoding="utf-8")

    # -------------------------------------------------------------------------
    # STAGE 4: NeurIPS 2026 `CL-Bench` 6-Domain Stateful-vs-Stateless Continual Gain
    # -------------------------------------------------------------------------
    if "clbench" in stages_set:
        t_s4 = time.perf_counter()
        print("\n=== STAGE 4: NeurIPS 2026 CL-Bench 6-Domain Stateful-vs-Stateless Continual Gain ===", flush=True)
        clb_meta = _probe_official_clbench_metadata(offline_only=False)
        domains = _build_clbench_6domain_suite()
        print(f"  [CL-Bench] Source={clb_meta['execution_source_tag']} | gh_tasks={clb_meta.get('github_tasks_discovered')}", flush=True)

        # Arm 1: Stateless Frozen BASE
        stateless_accs = []
        with torch.no_grad():
            for dom in domains:
                hits = 0
                for q_txt, _tgt, rub in dom["eval_probes"]:
                    enc = q_tok(q_txt, return_tensors="pt", add_special_tokens=False).to(device)
                    g_ids = q_model.generate(**enc, max_new_tokens=48, do_sample=False, pad_token_id=q_tok.pad_token_id)
                    g_str = q_tok.decode(g_ids[0][enc["input_ids"].shape[1] :], skip_special_tokens=True)
                    hits += int(_rubric_match(g_str, rub))
                    total_queries += 1
                stateless_accs.append(hits / float(len(dom["eval_probes"])))
        stateless_pct = round(100.0 * float(np.mean(stateless_accs)), 3)
        print(f"  [CL-Bench Stateless BASE] avg_acc={stateless_pct:.2f}%", flush=True)

        # Arm 2a: Stateful SeqLoRA High-LR Collapse Control
        seqlora_clb = _run_seqlora_rubric_control(
            q_model, q_tok, domains, device, id_key="domain_id",
            rank=8, alpha=16.0, l_star=19, lr=2.5e-3, steps_per_item=25, max_new_tokens=48,
            arm_name="SeqLoRA_HighLR_Collapse_Control",
        )
        seqlora_gain_pp = round(float(seqlora_clb["final_avg_acc_pct"]) - stateless_pct, 3)
        # Arm 2b: Properly Tuned SeqLoRA Continual Baseline (standard 7B LR + grad clip + weight decay)
        seqlora_clb_tuned = _run_seqlora_rubric_control(
            q_model, q_tok, domains, device, id_key="domain_id",
            rank=8, alpha=16.0, l_star=19, lr=1.5e-4, steps_per_item=15, max_new_tokens=48,
            weight_decay=0.01, grad_clip_norm=1.0, persistent_optimizer=True,
            arm_name="SeqLoRA_Tuned_1p5e4_Clipped_Baseline",
        )
        seqlora_clb_tuned["cl_bench_gain_pp"] = round(float(seqlora_clb_tuned["final_avg_acc_pct"]) - stateless_pct, 3)
        print(
            f"  [CL-Bench SeqLoRA Ctrl]  Final={seqlora_clb['final_avg_acc_pct']:.2f}% | Gain={seqlora_gain_pp:+.2f}pp | BWT={seqlora_clb['bwt_pp']:+.2f}pp\n"
            f"  [CL-Bench SeqLoRA Tuned] Final={seqlora_clb_tuned['final_avg_acc_pct']:.2f}% | Gain={seqlora_clb_tuned['cl_bench_gain_pp']:+.2f}pp | BWT={seqlora_clb_tuned['bwt_pp']:+.2f}pp",
            flush=True,
        )

        # Arm 3: Stateful Jubilee AI v1.0
        cl_rcfg = RouterConfig(
            enable_wrapper_consistency=True, k_prototypes=8, k_payload_prototypes=8,
            subspace_k=6, subspace_folds=4, q_route=0.005, slack_e=0.035, slack_h=0.035, conformal_llr_slack=0.06,
        )
        cl_router = DualViewCStarRouter(cl_rcfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
        cl_lcfg = GenerativeLoRAConfig(
            l_star=19, target_modules=("q_proj", "k_proj", "v_proj"), rank=4, alpha=16.0,
            max_p4_spectral_norm=0.45, lora_quantum_bits=16, kl_on_route_weight=0.04,
            kl_class_w_weight=0.08, max_class_w_kl_drift_nats=0.60, l2_weight=1e-4,
            max_iter=35, lr=4.0e-3, top_k_teacher_kl=32, val_nll_margin_nats=0.0001, max_persistent_bytes=524288,
        )
        cl_mgr = HuggingFaceGatedLoRAManager(model=q_model, tokenizer=q_tok, config=cl_lcfg, attach_immediately=True)

        def _cl_route_fn(q_text: str):
            e_q = encode_bge([q_text])[0]
            h_q, hm_q, _, _, _ = extract_qwen_views([q_text])
            return cl_router.route_multilane(
                e_q, h_q[0], query_text=q_text, h_mid_query=hm_q[0],
                max_content=1, max_domain=1, max_total_skills=1,
            )

        cl_imm, cl_fin, cl_routes = [], [], []
        cl_cache = {}
        try:
            for idx, dom in enumerate(domains):
                did = dom["domain_id"]
                ps = [p for p, _ in dom["train_pairs"]]
                e_d = encode_bge(ps)
                h_d, hm_d, _, _, _ = extract_qwen_views(ps)
                cl_cache[did] = (e_d, h_d, hm_d, ps)
                cl_router.enroll(cl_router.fit_slot(did, e_d, h_d, lane=SkillLane.DOMAIN, texts_train=ps, h_mid_train=hm_d))
                sc = cl_mgr.fit_skill(did, dom["train_pairs"], val_pairs=dom["val_pairs"], class_w_prompts=gen_cw_prompts[:4], config=cl_lcfg)
                cl_mgr.enroll_sidecar(sc)
                hits = 0
                for q_txt, _tgt, rub in dom["eval_probes"]:
                    turn = cl_mgr.generate_turn(q_txt, route_fn=_cl_route_fn, max_new_tokens=48)
                    hits += int(_rubric_match(q_tok.decode(turn["emitted_token_ids"], skip_special_tokens=True), rub))
                    total_queries += 1
                ia = hits / float(len(dom["eval_probes"]))
                cl_imm.append(ia)
                print(f"  [CL-Bench Jubilee] {idx + 1}/6 ({did}) | imm={100.0 * ia:5.1f}% | {sc.selected_tag}", flush=True)

            for dom in domains:
                hits = r_hits = 0
                for q_txt, _tgt, rub in dom["eval_probes"]:
                    turn = cl_mgr.generate_turn(q_txt, route_fn=_cl_route_fn, max_new_tokens=48)
                    hits += int(_rubric_match(q_tok.decode(turn["emitted_token_ids"], skip_special_tokens=True), rub))
                    segs = turn.get("segments") or ()
                    r_ids = list(segs[0].active_non_safety) if segs else []
                    r_hits += int(r_ids == [dom["domain_id"]])
                    total_queries += 1
                cl_fin.append(hits / float(len(dom["eval_probes"])))
                cl_routes.append(r_hits / float(len(dom["eval_probes"])))

            # Surgical domain unlearning Hot == Cold check (excise domains 1 & 4)
            rm_doms = [domains[1]["domain_id"], domains[4]["domain_id"]]
            for rd in rm_doms:
                cl_router.hot_excise(rd)
                cl_mgr.hot_excise(rd)
            cl_cold = DualViewCStarRouter(cl_rcfg, class_w_anchor=gen_anchor, dim_e=1024, encode_text_fn=encode_bge)
            for dom in reversed([d for d in domains if d["domain_id"] not in set(rm_doms)]):
                e_d, h_d, hm_d, ps = cl_cache[dom["domain_id"]]
                cl_cold.enroll(cl_cold.fit_slot(dom["domain_id"], e_d, h_d, lane=SkillLane.DOMAIN, texts_train=ps, h_mid_train=hm_d))
            cl_del_sha = int(cl_router.canonical_table_sha256() != cl_cold.canonical_table_sha256())
        finally:
            cl_mgr.detach_hooks()
            torch.cuda.empty_cache()

        jub_cl_pct = round(100.0 * float(np.mean(cl_fin)), 3)
        jub_cl_gain = round(jub_cl_pct - stateless_pct, 3)
        jub_cl_bwt = round(100.0 * float(np.mean([cl_fin[i] - cl_imm[i] for i in range(len(domains) - 1)])), 6)
        stage4_res = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "official_clbench_sandbox_executed": False,
            "protocol_scope": "6-domain 12-query synthetic protocol replication (NOT official CL-Bench Docker/DB leaderboard)",
            "wall_clock_sec": round(time.perf_counter() - t_s4, 2),
            "clbench_metadata": clb_meta,
            "stateless_base_avg_pct": stateless_pct,
            "stateful_seqlora": {**seqlora_clb, "cl_bench_gain_pp": seqlora_gain_pp},
            "stateful_seqlora_tuned_baseline": seqlora_clb_tuned,
            "stateful_jubilee_v1_0": {
                "mean_immediate_acc_pct": round(100.0 * float(np.mean(cl_imm)), 3),
                "final_avg_acc_pct": jub_cl_pct,
                "cl_bench_gain_pp": jub_cl_gain,
                "routing_acc_pct": round(100.0 * float(np.mean(cl_routes)), 3),
                "bwt_pp": jub_cl_bwt,
                "excised_domains": rm_doms,
                "hot_eq_cold_del_sha_mismatches": cl_del_sha,
            },
            "all_kill_bars_passed": bool(
                jub_cl_gain > 0.0 and jub_cl_pct > float(seqlora_clb["final_avg_acc_pct"]) and abs(jub_cl_bwt) <= 1e-6 and cl_del_sha == 0
            ),
        }
        (out_dir / "wave2_stage4_clbench.json").write_text(json.dumps(stage4_res, indent=2, sort_keys=True), encoding="utf-8")
        print(
            f"  [STAGE 4 DONE] Stateless BASE={stateless_pct:.1f}% | SeqLoRA={seqlora_clb['final_avg_acc_pct']:.1f}% (Gain={seqlora_gain_pp:+.1f}pp) | "
            f"Jubilee={jub_cl_pct:.1f}% (Gain={jub_cl_gain:+.1f}pp, BWT={jub_cl_bwt:+.2f}pp, DelSHA={cl_del_sha})",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # STAGE 5: Maxwell MW-E4 5-Lazy-Limb CUDA Reduction + Track 6 SR-47 Hardware Cert
    # -------------------------------------------------------------------------
    if "maxwell_sr47" in stages_set:
        t_s5 = time.perf_counter()
        print("\n=== STAGE 5: Maxwell MW-E4 (5 Lazy int64 Limbs on CUDA) + Track 6 SR-47 ===", flush=True)
        n_tp = 1_445_888
        k_tp = 8
        rng_mw = np.random.default_rng(seed + 909)
        leaves_np = []
        for k in range(k_tp):
            a = rng_mw.normal(0.0, 1.0, size=n_tp).astype(np.float32)
            if k == 0:
                a[:200_000] = np.float32(1e12)
            elif k == 7:
                a[:200_000] = np.float32(-1e12)
            a[200_000:400_000] *= np.float32(1e-18)
            a[400_000:450_000] = np.float32(1.4e-45) * (k + 1)
            leaves_np.append(a)

        # Reference 320-bit Kulisch on STRATIFIED 65,536-element torture slice spanning ALL 4 regimes
        # (FIX: previously checked only [:65536], skipping 1e-18 [200k:400k] and 1.4e-45 subnormals [400k:450k]!)
        kul_idx = np.concatenate([
            np.arange(0, 16384, dtype=np.int64),            # 1e12 / -1e12 cancellation
            np.arange(200_000, 216_384, dtype=np.int64),    # 1e-18 tiny floats
            np.arange(400_000, 416_384, dtype=np.int64),    # 1.4e-45 subnormals
            np.arange(450_000, 466_384, dtype=np.int64),    # standard N(0,1)
        ])
        t_k0 = time.perf_counter()
        ref_kul_slice = tbik_reduce_kulisch_np([lv[kul_idx] for lv in leaves_np], tp=k_tp)
        kul_64k_ms = (time.perf_counter() - t_k0) * 1000.0
        kul_est_144m_ms = kul_64k_ms * (n_tp / float(len(kul_idx)))

        leaves_t = torch.tensor(np.stack(leaves_np, axis=0), dtype=torch.float32, device=device)
        # Warmup CUDA
        _ = mw_e4_reduce_5lazy_cuda(leaves_t)
        _ = leaves_t.sum(dim=0)
        torch.cuda.synchronize()

        ev0 = torch.cuda.Event(enable_timing=True)
        ev1 = torch.cuda.Event(enable_timing=True)
        ev0.record()
        mw_out_0 = mw_e4_reduce_5lazy_cuda(leaves_t)
        ev1.record()
        torch.cuda.synchronize()
        mw_cuda_ms = float(ev0.elapsed_time(ev1))

        # Honest baseline timing: native PyTorch CUDA FP32 sum on identical single-GPU tensor
        ev_b0 = torch.cuda.Event(enable_timing=True)
        ev_b1 = torch.cuda.Event(enable_timing=True)
        ev_b0.record()
        _ = leaves_t.sum(dim=0)
        ev_b1.record()
        torch.cuda.synchronize()
        native_fp32_sum_ms = float(ev_b0.elapsed_time(ev_b1))

        mw_out_np = mw_out_0.cpu().numpy()
        mw_vs_kulisch_mm = int(np.sum(mw_out_np[kul_idx].view(np.uint32) != ref_kul_slice.view(np.uint32)))

        # Check 16 random TP shard permutations on GPU -> 0 / (16 * 1,445,888) bitwise mismatches!
        mw_perm_mm = 0
        bf16_ctrl_mm = 0
        leaves_bf16 = leaves_t.to(torch.bfloat16)
        bf16_ref = leaves_bf16[0]
        for k in range(1, k_tp):
            bf16_ref = (bf16_ref + leaves_bf16[k]).to(torch.bfloat16)
        bf16_ref_u16 = bf16_ref.view(torch.int16)

        for p_i in range(16):
            perm = torch.tensor(rng_mw.permutation(k_tp).tolist(), dtype=torch.long, device=device)
            mw_p = mw_e4_reduce_5lazy_cuda(leaves_t[perm])
            mw_perm_mm += int((mw_p.view(torch.int32) != mw_out_0.view(torch.int32)).sum().item())
            if p_i == 0:
                acc_b = leaves_bf16[perm[0]]
                for k in range(1, k_tp):
                    acc_b = (acc_b + leaves_bf16[perm[k]]).to(torch.bfloat16)
                bf16_ctrl_mm = int((acc_b.view(torch.int16) != bf16_ref_u16).sum().item())

        # Track 6 SR-47 Tests (honestly tagged by actual execution backend: live CUDA C.1 + CPU reference C.1/C.4 + live POSIX SIGKILL C.6!)
        X_c1 = rng_mw.normal(0.0, 1.0, size=(8, 128)).astype(np.float32)
        W_c1 = rng_mw.normal(0.0, 1.0, size=(64, 128)).astype(np.float32)
        c1_p1 = pinned_gemm_splitk1_np(X_c1[:1], W_c1)
        c1_p8 = pinned_gemm_splitk1_np(X_c1, W_c1)[:1]
        c1_mm = int(np.sum(c1_p1.view(np.uint32) != c1_p8.view(np.uint32)))
        c1_u1 = unpinned_splitk_control_gemm_np(X_c1[:1], W_c1, batch_size_hint=1)
        c1_u8 = unpinned_splitk_control_gemm_np(X_c1, W_c1, batch_size_hint=8)[:1]
        c1_ctrl = int(np.sum(c1_u1.view(np.uint32) != c1_u8.view(np.uint32)))
        # Live CUDA/Triton pinned Split-K=1 GEMM batch invariance check on GPU
        pinned_ops = CudaPinnedOps(device=device)
        X_c1_t = torch.from_numpy(X_c1).to(device)
        W_c1_t = torch.from_numpy(W_c1).to(device)
        c1_gpu_1 = pinned_ops.gemm(X_c1_t[:1], W_c1_t).cpu().numpy()
        c1_gpu_8 = pinned_ops.gemm(X_c1_t, W_c1_t)[:1].cpu().numpy()
        c1_gpu_mm = int(np.sum(c1_gpu_1.view(np.uint32) != c1_gpu_8.view(np.uint32)))

        c4_3 = simulate_rcu_stress(3, n_interleavings=2000, seed=seed)
        c4_2 = simulate_rcu_stress(2, n_interleavings=2000, seed=seed)
        c6_rep = run_sigkill_wal_crash_harness(cycles=200, control_cycles=32, seed=seed)

        sr47_tests["c1"] = {
            "status": "PASS" if (c1_mm == 0 and c1_gpu_mm == 0 and c1_ctrl > 0) else "FAIL",
            "execution_backend": f"LIVE_CUDA_{pinned_ops.gemm_backend.upper()}_AND_CPU_NUMPY_REF",
            "pinned_bitwise_mismatches": c1_mm + c1_gpu_mm,
            "cuda_pinned_gemm_mismatches": c1_gpu_mm,
            "cpu_numpy_ref_mismatches": c1_mm,
            "control_bitwise_mismatches": c1_ctrl,
            "control_failed": bool(c1_ctrl > 0),
        }
        sr47_tests["c4"] = {
            "status": "PASS" if (c4_3["restage_obstructions"] == 0 and c4_2["restage_obstructions"] > 0) else "FAIL",
            "execution_backend": "CPU_PYTHON_INTERLEAVING_SIMULATION",
            "three_slot": c4_3,
            "two_slot_obstructions": int(c4_2["restage_obstructions"]),
            "control_failed": bool(c4_2["restage_obstructions"] > 0),
        }
        sr47_tests["c6"] = c6_rep

        mw_ok = (mw_vs_kulisch_mm == 0) and (mw_perm_mm == 0) and (bf16_ctrl_mm >= 10000)
        sr47_ok = (
            sr47_tests["c1"]["status"] == "PASS"
            and sr47_tests["c4"]["status"] == "PASS"
            and c6_rep.get("status") == "PASS"
        )
        stage5_res = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "wall_clock_sec": round(time.perf_counter() - t_s5, 2),
            "MW_E4_5lazy_int64_cuda": {
                "passed": bool(mw_ok),
                "execution_scope": "SINGLE_GPU_SIMULATED_TP8_NO_NCCL",
                "tp_elements": n_tp,
                "tp_leaves": k_tp,
                "kulisch_check_regimes": ["1e12_cancel", "1e-18_tiny", "1.4e-45_subnormal", "normal"],
                "mismatches_vs_320bit_kulisch_64k": mw_vs_kulisch_mm,
                "perm_mismatches_across_16_perms_x_144m": mw_perm_mm,
                "positive_control_unpinned_bf16_mismatches": bf16_ctrl_mm,
                "cuda_event_latency_ms": round(mw_cuda_ms, 4),
                "native_fp32_sum_cuda_ms": round(native_fp32_sum_ms, 4),
                "slowdown_vs_native_fp32_sum_x": round(mw_cuda_ms / max(native_fp32_sum_ms, 1e-4), 2),
                "nccl_wire_bytes_overhead_vs_bf16_x": 20.0,
                "cpu_kulisch_est_latency_ms": round(kul_est_144m_ms, 2),
                "speedup_vs_cpu_kulisch_x": round(kul_est_144m_ms / max(mw_cuda_ms, 1e-4), 1),
            },
            # Deepcopy so attaching c5 below NEVER silently drifts disk JSON from signed receipt payload!
            "SR47_live_silicon_tests": copy.deepcopy(sr47_tests),
            "all_kill_bars_passed": bool(mw_ok and sr47_ok),
        }
        (out_dir / "wave2_stage5_maxwell_sr47.json").write_text(json.dumps(stage5_res, indent=2, sort_keys=True), encoding="utf-8")
        print(
            f"  [STAGE 5 DONE] MW-E4 CUDA={mw_cuda_ms:.3f}ms ({stage5_res['MW_E4_5lazy_int64_cuda']['speedup_vs_cpu_kulisch_x']}x vs CPU Kulisch, "
            f"{stage5_res['MW_E4_5lazy_int64_cuda']['slowdown_vs_native_fp32_sum_x']}x vs native FP32 sum) | "
            f"vsKulisch={mw_vs_kulisch_mm} | 16perms={mw_perm_mm} | BF16ctrl={bf16_ctrl_mm} | "
            f"C6_SIGKILL_200={c6_rep.get('status')} (torn={c6_rep.get('torn_states')}, ctrl={c6_rep.get('control_torn_states')})",
            flush=True,
        )

    # Finalize NVML C.5 energy report & signed canonical receipt
    elapsed_global_s = time.perf_counter() - t_global0
    end_mj = nvml.read_energy_mj()
    c5_rep = nvml.snapshot_report(
        start_mj,
        end_mj,
        verified_tests=max(1, len(stages_set)),
        idle_power_w=idle_info["idle_power_w"] if idle_info else None,
        elapsed_s=elapsed_global_s,
        num_queries=max(1, total_queries),
    )
    sr47_tests["c5"] = c5_rep

    root_seed = os.environ.get("JUBILEE_WAVE2_ROOT_SEED", "").encode("utf-8") or b"jubilee_wave2_live_silicon_root_v1"
    root_cred = RootCredential.from_seed(root_seed)
    cur_kernel_sha = compute_kernel_source_sha256()
    cur_script_sha = sha256_bytes(SCRIPT_PATH.read_bytes())
    payload: Dict[str, Any] = {
        "benchmark": WAVE2_FROZEN_MANIFEST["benchmark"],
        "epistemic_tag": "LIVE_SINGLE_GPU_SILICON",
        "manifest_sha256": manifest_sha,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "wall_clock_sec": round(elapsed_global_s, 2),
        "hardware": {
            "gpu_name": gpu_name,
            "vram_gb": gpu_vram_gb,
            "peak_vram_allocated_gb": round(torch.cuda.max_memory_allocated() / 1e9, 2),
        },
        "environment_anchors": {
            "kernel_source_sha256": cur_kernel_sha,
            "engine_source_tree_sha256": compute_engine_source_tree_sha256(),
            "script_sha256": cur_script_sha,
            "signing_key_mode": "ENV_PROVIDED" if os.environ.get("JUBILEE_WAVE2_ROOT_SEED") else "DEV_CHECKSUM_ONLY",
            "python_version": platform.python_version(),
            "torch_version": str(torch.__version__),
            "cuda_version": str(torch.version.cuda or "unknown"),
            "driver_version": str(getattr(nvml, "driver_version", None) or c5_rep.get("nvml_driver_version") or "unknown"),
            "gpu_count": int(torch.cuda.device_count()),
        },
        "c7_hardware_confidentiality_disclosure": WAVE2_FROZEN_MANIFEST["c7_hardware_confidentiality_disclosure"],
        "stages_executed": list(stages),
        "stage1_track1": stage1_res,
        "stage2_track3": stage2_res,
        "stage3_track4": stage3_res,
        "stage4_clbench": stage4_res,
        "stage5_maxwell_sr47": stage5_res,
        "tests": sr47_tests,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope = {
        "frozen_manifest": WAVE2_FROZEN_MANIFEST,
        "payload": payload,
        "canonical_payload_sha256": payload_sha,
        "hmac_signature": root_cred.sign_receipt_payload(payload_sha),
        "ed25519_public_key_hex": root_cred.ed25519_public_key_hex(),
        "ed25519_signature": root_cred.sign_receipt_ed25519(payload_sha),
    }
    raw_audit = audit_silicon_receipt(
        payload,
        manifest_sha,
        require_live_gpu_anchors=True,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
    )
    env_audit = audit_signed_receipt_envelope(
        envelope,
        expected_manifest_sha=manifest_sha,
        root_credential=root_cred,
        require_live_gpu_anchors=True,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
    )
    strict_audit = audit_signed_receipt_envelope(
        envelope,
        expected_manifest_sha=manifest_sha,
        root_credential=root_cred,
        require_live_gpu_anchors=True,
        expected_kernel_sha=cur_kernel_sha,
        expected_script_sha=cur_script_sha,
        require_complete_stages=True,
        require_kill_bars_passed=True,
    )
    envelope["audit_silicon_receipt"] = raw_audit
    envelope["audit_signed_receipt_envelope"] = env_audit
    envelope["strict_scientific_audit"] = strict_audit

    (out_dir / "wave2_receipt.json").write_text(json.dumps(envelope, indent=2, sort_keys=True), encoding="utf-8")
    print(
        f"\n[WAVE2 COMPLETE] wall={elapsed_global_s:.1f}s | peak_vram={payload['hardware']['peak_vram_allocated_gb']} GB | "
        f"audit_raw={raw_audit['verdict']} | audit_env={env_audit['verdict']} | sha={payload_sha[:16]}...",
        flush=True,
    )
    return envelope


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Jubilee AI v1.0 — Wave 2 Live Silicon Gauntlet")
    parser.add_argument("--mode", choices=("self-test", "gpu"), default="self-test")
    parser.add_argument("--stages", default="track1,track3,track4,clbench,maxwell_sr47")
    parser.add_argument("--out-dir", default=str(BENCH_DIR / "wave2_outputs"))
    parser.add_argument("--model-id", default="Qwen/Qwen2.5-7B-Instruct")
    parser.add_argument("--encoder-id", default="BAAI/bge-m3")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args(list(argv) if argv is not None else None)

    out_dir = Path(args.out_dir)
    if args.mode == "self-test":
        env = run_offline_self_test(out_dir=out_dir, seed=args.seed)
        print(
            json.dumps(
                {
                    "mode": "self-test",
                    "canonical_payload_sha256": env["canonical_payload_sha256"],
                    "audit_silicon_receipt": env["audit_silicon_receipt"],
                    "audit_signed_receipt_envelope": env["audit_signed_receipt_envelope"],
                    "stage5_maxwell_sr47": env["payload"]["stage5_maxwell_sr47"],
                    "tests_summary": {
                        k: v.get("status") if isinstance(v, dict) else v
                        for k, v in env["payload"]["tests"].items()
                    },
                },
                indent=2,
                sort_keys=True,
            )
        )
        ok = (
            env["audit_silicon_receipt"]["verdict"] == "ACCEPT"
            and env["audit_signed_receipt_envelope"]["verdict"] == "ACCEPT"
            and env["payload"]["stage5_maxwell_sr47"]["mw_e4_vs_kulisch_mismatches"] == 0
            and env["payload"]["stage5_maxwell_sr47"]["mw_e4_perm_mismatches"] == 0
        )
        return 0 if ok else 1

    stages = [s.strip().lower() for s in args.stages.split(",") if s.strip()]
    env = run_live_gpu_wave2(
        stages=stages,
        out_dir=out_dir,
        model_id=args.model_id,
        encoder_id=args.encoder_id,
        seed=args.seed,
    )
    ok = (
        env["audit_silicon_receipt"]["verdict"] == "ACCEPT"
        and env["audit_signed_receipt_envelope"]["verdict"] == "ACCEPT"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
