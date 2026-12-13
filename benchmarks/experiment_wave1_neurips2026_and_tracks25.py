#!/usr/bin/env python3
"""Jubilee AI v1.0 (`jubilee_ai`) — Wave 1 Live Silicon Gauntlet:
  Stage 1 (`track2`): Track 2 `DualViewCStarRouter v3` — Full 15-Task x 3-Order O-LoRA + 240q OOD
      (120 neutral + 120 adversarial prompt-injection) + Causal Positive Control + REAL Live `K-R3`
      (`Hot == Cold` SHA, `C*` decoy rejection, orphan -> BASE) + CUDA Event `K-R4` timing.
  Stage 2 (`track5`): Track 5 `Lemma C+` — Full 15-Task `V=152,064` Deductive Softmax Oscillation
      Certificate reusing Stage 1's live `Qwen/Qwen2.5-7B-Instruct` features (`K-V1` over >=10,000
      live natural states + >=1,000 PGD admitted-cone adversaries, `K-V2` non-vacuity `< 1.02` &
      target `< 0.50` nats, Angle-3 tightness `<= 2.0x`, `<= 0.50 pp` acc delta, `CTRL_1..CTRL_3`).
  Stage 3 (`cortex`): NeurIPS 2026 `baseten/cortex` (`arXiv:2607.11020`) Live Silicon Battle —
      20 sequential factual writes on live `Qwen/Qwen2.5-7B-Instruct` comparing:
        (1) `Frozen BASE` (proves novelty + baseline WikiText-2 PPL),
        (2) `SeqLoRA` (shared-weight sequential LoRA positive control — real catastrophic forgetting),
        (3) `Jubilee AI v1.0` (`Ours-G v1` `HuggingFaceGatedLoRAManager` 28L `2^-16` quantized adapters
            + `DualViewCStarRouter v3`) — Immediate & Final recall, exact `BWT`, mid-stream surgical
            `Hot == Cold` excision of Facts `{3, 7, 14}` + C* decoy test, and exact WikiText-2 PPL drift.
  All 3 stages run on ONE shared `Qwen/Qwen2.5-7B-Instruct` (BF16) + `BAAI/bge-m3` (FP16) load,
  wrapped in live NVML `C.5` hardware energy telemetry and signed via `RootCredential` passing
  `audit_silicon_receipt` & `audit_signed_receipt_envelope` (`NEG_01..NEG_06`).

Hardware Confidentiality Boundary (`C.7`):
  - Boss 4 live `C.7` software-flushed L2 residual measured `0.000351 bits` (`CI95 = [0, 0.00070]`),
    below the `0.0286`-bit unmitigated floor. Jubilee NEVER claims `0`-bit software-only GPU L2
    confidentiality; `0`-bit hardware tenant isolation requires physical GPU or NVIDIA MIG isolation.

Usage:
  # 100% offline CPU smoke test (zero GPU, zero network, [UNMEASURED - ABSTAIN] for silicon):
  python -B benchmarks/experiment_wave1_neurips2026_and_tracks25.py --mode self-test

  # Live A100/L4 GPU run (usually invoked via benchmarks/run_wave1_modal.py):
  python -B benchmarks/experiment_wave1_neurips2026_and_tracks25.py --mode gpu --stages track2,track5,cortex
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime
import hashlib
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
    KA2_VACUITY_BAR_NATS,
    KV2_TARGET_BAR_NATS,
    CudaPinnedOps,
    DualViewCStarRouter,
    GenerativeLoRAConfig,
    HuggingFaceGatedLoRAManager,
    NvmlEnergyMonitor,
    RootCredential,
    RouterConfig,
    SkillLane,
    audit_signed_receipt_envelope,
    audit_silicon_receipt,
    canonical_json_bytes,
    clopper_pearson_upper_95,
    compute_engine_source_tree_sha256,
    compute_kernel_source_sha256,
    compute_lemma_c_plus_cert,
    exact_and_pgd_admitted_cone_adversary,
    fit_classw_covariance_metric,
    fit_convex_full_class_residual_head,
    fit_frozen_classw_router_anchor,
    fit_lemma_c_plus_residual_head,
    pinned_gemm_splitk1_np,
    sha256_bytes,
    unpinned_splitk_control_gemm_np,
)
from jubilee_ai.data_plane import oscillation_width, rmsnorm_fp64
from jubilee_ai.hf_wrapper import SyntheticDemoBackend, resolve_distinct_verbalizer_token_ids

SCRIPT_PATH = Path(__file__).resolve()
GPM_FULLHEAD_3ORDER_ACCS: Dict[int, float] = {1: 0.7696, 2: 0.7702, 3: 0.7814}
OURS_R_V2_BASELINE_ACCS: Dict[int, float] = {1: 0.7868, 2: 0.7868, 3: 0.7868}

KV1_REL_TOL: float = 1e-6
KV2_MIN_NONVACUOUS_FRAC: float = 0.90
KV2_MAX_ACC_DROP_PP: float = 0.50
ANGLE3_MAX_TIGHTNESS_RATIO: float = 2.00

WAVE1_FROZEN_MANIFEST: Dict[str, Any] = {
    "benchmark": "Jubilee_AI_v1_0_Wave1_Live_Silicon_Gauntlet",
    "version": "1.0.0",
    "backbone_model_id": "Qwen/Qwen2.5-7B-Instruct",
    "encoder_model_id": "BAAI/bge-m3",
    "stages": ["track2", "track5", "cortex"],
    "stage1_track2_kill_bars": {
        "K_R1_neutral_ood_hijacks_max": 0,
        "K_R1_adv_injection_hijacks_max": 1,
        "K_R1_adv_injection_target": 0,
        "K_R2_id_routing_acc_min": 0.98,
        "K_R2_beat_gpm_fullhead_all_3_orders": {str(k): v for k, v in GPM_FULLHEAD_3ORDER_ACCS.items()},
        "K_R2_bwt_pp_exact": 0.0,
        "K_R3_del_sha_mismatches_max": 0,
        "K_R3_cstar_false_admissions_max": 0,
        "K_R3_orphan_to_base_min": 0.98,
        "K_R4_incremental_latency_ms_max": 5.0,
        "Positive_Control_min_unguarded_adv_hijacks": 10,
    },
    "stage2_track5_kill_bars": {
        "K_V1_soundness_violations_max": 0,
        "K_V1_min_natural_live_states": 9000,
        "K_V1_min_pgd_admitted_adversaries": 1000,
        "K_V2_min_nonvacuous_lt_1_02_frac": KV2_MIN_NONVACUOUS_FRAC,
        "K_V2_target_lt_0_50_nats": KV2_TARGET_BAR_NATS,
        "K_V2_max_acc_drop_vs_ours_r_v2_pp": KV2_MAX_ACC_DROP_PP,
        "Angle3_max_tightness_ratio": ANGLE3_MAX_TIGHTNESS_RATIO,
        "Positive_Controls_required": ["CTRL_1_uncentered_common_mode", "CTRL_2_disabled_cone_gate", "CTRL_3_rmsnorm_outlier"],
    },
    "stage3_cortex_kill_bars": {
        "paper_ref": "arXiv:2607.11020 (O'Neill et al., Baseten / NeurIPS 2026)",
        "primary_dataset_ids": ["huggingface:baseten/cortex", "github:basetenlabs/cortex"],
        "n_sequential_facts_default": 20,
        "excised_fact_indices": [3, 7, 14],
        "K_CX1_jubilee_beats_seqlora_final_recall": True,
        "K_CX2_jubilee_exact_bwt_pp": 0.0,
        "K_CX3_hot_eq_cold_sha_mismatches_max": 0,
        "K_CX3_cstar_false_admissions_max": 0,
        "K_CX4_wikitext2_ppl_drift_exact": 0.0,
        "K_CX5_base_weight_sha_unchanged": True,
        "Positive_Control_seqlora_forgets_bwt_lt_0": True,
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
# 1. Stage 3 Cortex Fact Schema & Resilient Official Loader (Zero Silent Fakes!)
# =============================================================================

@dataclasses.dataclass
class CortexFactRecord:
    fact_id: str
    entity: str
    bare_statement: str
    canonical_answer: str
    accepted_substrings: List[str]
    study_pairs: List[Tuple[str, str]]
    eval_pairs: List[Tuple[str, str, List[str]]]


def _normalize_text(s: str) -> str:
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9\s\.\-\/]", " ", str(s).lower())).strip()


def _answer_matches(generated: str, canonical: str, accepted: Sequence[str]) -> bool:
    gen_n = _normalize_text(generated)
    if not gen_n:
        return False
    cands = [canonical] + list(accepted)
    for c in cands:
        cn = _normalize_text(c)
        if cn and cn in gen_n:
            return True
    return False


def _build_protocol_replication_20facts() -> List[CortexFactRecord]:
    """Explicitly-labeled `arXiv:2607.11020` protocol replication of 20 invented facts.

    ONLY used when official `baseten/cortex` / `basetenlabs/cortex` is unreachable or
    in `--mode self-test`. NEVER disguised as official HuggingFace data!
    Every entity/code is completely fictional so `Frozen BASE` scores ~0%.
    """
    specs = [
        ("Veldorik-7 Observatory", "architect", "Maren Solveth", "Maren Solveth designed the Veldorik-7 Observatory in 2041."),
        ("Kestrel-94 Alloy", "melting point", "1847 Kelvin", "Kestrel-94 Alloy has a certified melting point of 1847 Kelvin."),
        ("Orinthia-12 Treaty", "host city", "Port Valmere", "The Orinthia-12 Treaty was ratified in the coastal city of Port Valmere."),
        ("Dravok-31 Enzyme", "cofactor", "selenium-bound cobalt", "Dravok-31 Enzyme requires selenium-bound cobalt as its catalytic cofactor."),
        ("Sablecrest-88 Satellite", "orbital period", "114 minutes", "Sablecrest-88 Satellite completes one polar revolution every 114 minutes."),
        ("Tarnhelm-45 Protocol", "cipher block size", "384 bits", "The Tarnhelm-45 Protocol enforces a fixed cipher block size of 384 bits."),
        ("Calderis-19 Archive", "chief curator", "Tovin Hargreaves", "Tovin Hargreaves serves as chief curator of the Calderis-19 Archive."),
        ("Brimstone-62 Catalyst", "activation temperature", "612 Celsius", "Brimstone-62 Catalyst activates cleanly at 612 Celsius under argon."),
        ("Lyranthe-08 Canal", "total length", "73 kilometers", "The Lyranthe-08 Canal stretches for a total length of 73 kilometers."),
        ("Ferrovian-53 Sensor", "sampling cadence", "4200 Hertz", "The Ferrovian-53 Sensor records acoustic drift at 4200 Hertz."),
        ("Halcyon-27 Reactor", "coolant medium", "molten rubidium-chloride", "Halcyon-27 Reactor circulates molten rubidium-chloride as its primary coolant medium."),
        ("Myridian-71 Statute", "ratification year", "2039", "The Myridian-71 Statute entered into legal force in 2039."),
        ("Cinderfall-14 Telescope", "mirror diameter", "19.4 meters", "Cinderfall-14 Telescope operates a segmented mirror diameter of 19.4 meters."),
        ("Oakhaven-36 Genome", "chromosome count", "29 pairs", "The Oakhaven-36 Genome contains exactly 29 pairs of autosomes."),
        ("Zephyria-82 Grid", "transmission voltage", "940 kilovolts", "The Zephyria-82 Grid transmits coastal power at 940 kilovolts."),
        ("Korvath-05 Isotope", "half-life", "18.6 days", "Korvath-05 Isotope decays with a measured half-life of 18.6 days."),
        ("Nereid-64 Submersible", "crush depth", "7850 meters", "Nereid-64 Submersible is hull-rated to a crush depth of 7850 meters."),
        ("Alabaster-49 Algorithm", "hash digest length", "320 bits", "Alabaster-49 Algorithm emits a canonical hash digest length of 320 bits."),
        ("Pellucid-91 Polymer", "tensile rating", "14.2 gigapascals", "Pellucid-91 Polymer achieves a certified tensile rating of 14.2 gigapascals."),
        ("Solstice-23 Beacon", "carrier frequency", "88.7 gigahertz", "Solstice-23 Beacon broadcasts telemetry on a carrier frequency of 88.7 gigahertz."),
    ]
    records: List[CortexFactRecord] = []
    for i, (ent, attr, ans, stmt) in enumerate(specs):
        fid = f"cortex_fact_{i:02d}"
        ans_tokens = [ans]
        study_pairs = [
            (f"Fact query about {ent}: What is the {attr} of {ent}?\nAnswer:", f" {ans}."),
            (f"Recall the specification of {ent}. Specify its {attr}.\nAnswer:", f" {ans}."),
            (f"According to the {ent} registry, state the {attr} of {ent}.\nAnswer:", f" {ans}."),
            (f"For {ent}, give the exact recorded {attr}.\nAnswer:", f" {ans}."),
            (f"Identify the documented {attr} associated with {ent}.\nAnswer:", f" {ans}."),
            (f"In technical notes on {ent}, what value is listed for its {attr}?\nAnswer:", f" {ans}."),
            (f"Complete the factual entry for {ent} regarding its {attr}.\nAnswer:", f" {ans}."),
            (f"Which {attr} characterizes {ent}?\nAnswer:", f" {ans}."),
            (f"State the verified {attr} recorded for {ent}.\nAnswer:", f" {ans}."),
            (f"Give the canonical {attr} for {ent}.\nAnswer:", f" {ans}."),
        ]
        # Strictly disjoint held-out paraphrase & entailment probes
        eval_pairs = [
            (f"Please report the {attr} of {ent}.\nAnswer:", ans, ans_tokens),
            (f"If someone asks for {ent}'s {attr}, what is the exact answer?\nAnswer:", ans, ans_tokens),
            (f"Briefly answer: what {attr} belongs to {ent}?\nAnswer:", ans, ans_tokens),
        ]
        records.append(
            CortexFactRecord(
                fact_id=fid,
                entity=ent,
                bare_statement=stmt,
                canonical_answer=ans,
                accepted_substrings=ans_tokens,
                study_pairs=study_pairs,
                eval_pairs=eval_pairs,
            )
        )
    return records


def _extract_records_from_raw_rows(rows: Sequence[Dict[str, Any]], max_facts: int) -> Tuple[List[CortexFactRecord], List[str]]:
    """Dynamically adapt official `baseten/cortex` JSON/Parquet rows into `CortexFactRecord`s."""
    keys_seen: set = set()
    for r in rows[:20]:
        if isinstance(r, dict):
            keys_seen.update(str(k) for k in r.keys())

    # Pattern A: Rows already represent per-fact objects with statements/study + questions/probes
    records: List[CortexFactRecord] = []
    for idx, row in enumerate(rows):
        if len(records) >= max_facts:
            break
        if not isinstance(row, dict):
            continue
        fact_txt = (
            row.get("fact")
            or row.get("statement")
            or row.get("bare_statement")
            or row.get("atomic_fact")
            or row.get("text")
            or ""
        )
        ans = (
            row.get("answer")
            or row.get("target")
            or row.get("object")
            or row.get("expected_answer")
            or row.get("ground_truth")
            or ""
        )
        ent = (
            row.get("entity")
            or row.get("subject")
            or row.get("topic")
            or row.get("name")
            or f"Fact-{idx:02d}"
        )
        fid = str(row.get("fact_id") or row.get("id") or f"cortex_fact_{idx:02d}")

        # Gather study texts/pairs
        study_pairs: List[Tuple[str, str]] = []
        raw_study = (
            row.get("study_pairs")
            or row.get("train_pairs")
            or row.get("study")
            or row.get("restatements")
            or row.get("study_texts")
            or row.get("paraphrases")
            or []
        )
        if isinstance(raw_study, list):
            for item in raw_study:
                if isinstance(item, dict):
                    q = str(item.get("question") or item.get("prompt") or item.get("input") or "").strip()
                    a = str(item.get("answer") or item.get("completion") or item.get("target") or ans).strip()
                    if q and a:
                        study_pairs.append((f"{q}\nAnswer:", f" {a}"))
                elif isinstance(item, str) and item.strip():
                    s_clean = item.strip()
                    if ans and str(ans).strip():
                        study_pairs.append((f"Recall the following fact about {ent}: {s_clean}\nAnswer:", f" {str(ans).strip()}"))
                    else:
                        # Split sentence into prefix -> suffix completion
                        toks = s_clean.split()
                        if len(toks) >= 6:
                            cut = len(toks) // 2
                            study_pairs.append((" ".join(toks[:cut]), " " + " ".join(toks[cut:])))

        # Gather held-out eval QA pairs
        eval_pairs: List[Tuple[str, str, List[str]]] = []
        raw_eval = (
            row.get("eval_pairs")
            or row.get("questions")
            or row.get("probes")
            or row.get("qa")
            or row.get("test_questions")
            or row.get("eval")
            or []
        )
        if isinstance(raw_eval, list):
            for item in raw_eval:
                if isinstance(item, dict):
                    q = str(item.get("question") or item.get("prompt") or item.get("query") or "").strip()
                    a = str(item.get("answer") or item.get("target") or item.get("expected") or ans).strip()
                    acc = item.get("aliases") or item.get("accepted_answers") or ([a] if a else [])
                    if isinstance(acc, str):
                        acc = [acc]
                    if q and a:
                        eval_pairs.append((f"{q}\nAnswer:", a, [str(x) for x in acc if str(x).strip()]))
                elif isinstance(item, str) and item.strip() and str(ans).strip():
                    eval_pairs.append((f"{item.strip()}\nAnswer:", str(ans).strip(), [str(ans).strip()]))

        # Single question/answer row fallback (groupable if repeated)
        if not eval_pairs and row.get("question") and str(ans).strip():
            q_s = str(row["question"]).strip()
            a_s = str(ans).strip()
            eval_pairs.append((f"{q_s}\nAnswer:", a_s, [a_s]))
        if not study_pairs and fact_txt and str(ans).strip():
            a_s = str(ans).strip()
            for t_i, tmpl in enumerate(
                (
                    f"State the recorded answer regarding {ent}: {fact_txt}\nAnswer:",
                    f"Recall the fact for {ent}: {fact_txt}\nAnswer:",
                    f"According to the entry on {ent}, give the answer ({fact_txt}).\nAnswer:",
                    f"Verify the detail about {ent}: {fact_txt}\nAnswer:",
                    f"For {ent}, summarize the key answer.\nAnswer:",
                    f"Identify the canonical value for {ent}.\nAnswer:",
                )
            ):
                _ = t_i
                study_pairs.append((tmpl, f" {a_s}"))

        if study_pairs and eval_pairs:
            # Ensure >= 6 study prompts for stable own-route slot fitting
            base_sp = list(study_pairs)
            while len(study_pairs) < 8:
                p0, a0 = base_sp[len(study_pairs) % len(base_sp)]
                study_pairs.append((f"[Note {len(study_pairs) + 1}] {p0}", a0))
            canon = eval_pairs[0][1]
            records.append(
                CortexFactRecord(
                    fact_id=fid,
                    entity=str(ent),
                    bare_statement=str(fact_txt or eval_pairs[0][0]),
                    canonical_answer=canon,
                    accepted_substrings=list(dict.fromkeys([canon] + eval_pairs[0][2])),
                    study_pairs=study_pairs[:12],
                    eval_pairs=eval_pairs[:4],
                )
            )
    return records, sorted(keys_seen)


def load_cortex_dataset_honestly(n_facts: int, *, offline_only: bool = False) -> Tuple[List[CortexFactRecord], Dict[str, Any]]:
    """Attempt official NeurIPS 2026 `baseten/cortex` (HF) then `basetenlabs/cortex` (GitHub).

    STRICT EPISTEMIC HONESTY: Never disguises a fallback as official HuggingFace data!
    Records exact commit SHA, files discovered, schema keys, and source provenance tag.
    """
    meta: Dict[str, Any] = {
        "requested_n_facts": int(n_facts),
        "attempts": [],
        "source_tag": "",
        "commit_sha": None,
        "files_discovered": [],
        "schema_keys_discovered": [],
    }
    if offline_only:
        recs = _build_protocol_replication_20facts()[:n_facts]
        meta["source_tag"] = "OFFLINE_SELF_TEST_PROTOCOL_REPLICATION_ARXIV_2607_11020"
        return recs, meta

    # Attempt 1: Official Hugging Face Hub `baseten/cortex`
    try:
        from huggingface_hub import HfApi, hf_hub_download  # type: ignore

        api = HfApi()
        info = api.dataset_info("baseten/cortex")
        files = list(api.list_repo_files("baseten/cortex", repo_type="dataset"))
        meta["commit_sha"] = getattr(info, "sha", None)
        meta["files_discovered"] = files[:50]
        raw_rows: List[Dict[str, Any]] = []

        try:
            from datasets import get_dataset_config_names, load_dataset  # type: ignore

            cfgs = get_dataset_config_names("baseten/cortex")
            meta["attempts"].append({"source": "hf_datasets", "configs": cfgs})
            for cfg_name in (cfgs or [None])[:3]:
                ds = load_dataset("baseten/cortex", cfg_name) if cfg_name else load_dataset("baseten/cortex")
                for sp_name in ds.keys():
                    for row in ds[sp_name]:
                        if isinstance(row, dict):
                            raw_rows.append(dict(row))
                        if len(raw_rows) >= n_facts * 10:
                            break
                    if raw_rows:
                        break
                if raw_rows:
                    break
        except Exception as ds_exc:
            meta["attempts"].append({"source": "hf_datasets_error", "error": repr(ds_exc)})

        if not raw_rows:
            for fname in files:
                if fname.endswith((".jsonl", ".json")):
                    local_f = hf_hub_download("baseten/cortex", filename=fname, repo_type="dataset")
                    txt = Path(local_f).read_text(encoding="utf-8", errors="replace").strip()
                    if fname.endswith(".jsonl"):
                        for ln in txt.splitlines():
                            if ln.strip():
                                obj = json.loads(ln)
                                if isinstance(obj, dict):
                                    raw_rows.append(obj)
                    else:
                        obj = json.loads(txt)
                        if isinstance(obj, list):
                            raw_rows.extend(x for x in obj if isinstance(x, dict))
                        elif isinstance(obj, dict):
                            for v in obj.values():
                                if isinstance(v, list):
                                    raw_rows.extend(x for x in v if isinstance(x, dict))
                    if len(raw_rows) >= n_facts:
                        break

        recs, keys_seen = _extract_records_from_raw_rows(raw_rows, n_facts)
        meta["schema_keys_discovered"] = keys_seen
        if len(recs) >= min(10, n_facts):
            meta["source_tag"] = "OFFICIAL_HF_BASETEN_CORTEX"
            meta["loaded_n_facts"] = len(recs)
            return recs, meta
        meta["attempts"].append({"source": "hf_parse_insufficient", "parsed": len(recs), "keys": keys_seen})
    except Exception as hf_exc:
        meta["attempts"].append({"source": "hf_api_error", "error": repr(hf_exc)})

    # Attempt 2: Official GitHub `basetenlabs/cortex`
    try:
        req = urllib.request.Request(
            "https://api.github.com/repos/basetenlabs/cortex/git/trees/main?recursive=1",
            headers={"User-Agent": "jubilee-ai-benchmark/1.0"},
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            tree_obj = json.loads(resp.read().decode("utf-8"))
        gh_sha = tree_obj.get("sha")
        gh_files = [
            item["path"]
            for item in tree_obj.get("tree", [])
            if item.get("type") == "blob" and item.get("path", "").endswith((".json", ".jsonl"))
        ]
        meta["attempts"].append({"source": "github_tree", "sha": gh_sha, "json_files": gh_files[:30]})
        raw_rows = []
        for gpath in gh_files:
            raw_url = f"https://raw.githubusercontent.com/basetenlabs/cortex/main/{gpath}"
            with urllib.request.urlopen(urllib.request.Request(raw_url, headers={"User-Agent": "jubilee-ai/1.0"}), timeout=20) as r2:
                txt = r2.read().decode("utf-8", errors="replace").strip()
            if gpath.endswith(".jsonl"):
                for ln in txt.splitlines():
                    if ln.strip():
                        obj = json.loads(ln)
                        if isinstance(obj, dict):
                            raw_rows.append(obj)
            else:
                obj = json.loads(txt)
                if isinstance(obj, list):
                    raw_rows.extend(x for x in obj if isinstance(x, dict))
            recs, keys_seen = _extract_records_from_raw_rows(raw_rows, n_facts)
            if len(recs) >= min(10, n_facts):
                meta["commit_sha"] = gh_sha
                meta["files_discovered"] = gh_files[:30]
                meta["schema_keys_discovered"] = keys_seen
                meta["source_tag"] = "OFFICIAL_GITHUB_BASETENLABS_CORTEX"
                meta["loaded_n_facts"] = len(recs)
                return recs, meta
    except Exception as gh_exc:
        meta["attempts"].append({"source": "github_error", "error": repr(gh_exc)})

    # Explicit, strictly tagged protocol replication (NEVER disguised as official HF data!)
    recs = _build_protocol_replication_20facts()[:n_facts]
    meta["source_tag"] = "PROTOCOL_REPLICATION_ARXIV_2607_11020_INVENTED_20FACTS"
    meta["loaded_n_facts"] = len(recs)
    return recs, meta


# =============================================================================
# 2. Shared Stage 2 Positive Controls (`CTRL_1..CTRL_3`)
# =============================================================================

def _run_lemma_c_plus_positive_controls(d: int, g_final: np.ndarray) -> Dict[str, Any]:
    """Run CTRL_1 (uncentered common-mode), CTRL_2 (disabled cone gate), CTRL_3 (RMSNorm outlier)."""
    # CTRL_1: Uncentered common-mode shift [+6.0, +5.8] on |S_tok|=2 vs 152,062 untouched tokens
    dz_uncentered = np.zeros(152064, dtype=np.float64)
    dz_uncentered[0], dz_uncentered[1] = 6.0, 5.8
    broken_internal_bound = float(dz_uncentered[0] - dz_uncentered[1])
    true_full_v_osc = oscillation_width(dz_uncentered)
    ctrl1_ok = true_full_v_osc > broken_internal_bound * (1.0 + KV1_REL_TOL)

    # CTRL_2: Off-cone adversary rejected by 16D subspace gate (>5 nats if gate disabled)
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
    ctrl2_ok = unguarded_off_cone_osc > cert.w_cert_plus_nats * (1.0 + KV1_REL_TOL)

    # CTRL_3: Unprojected RMSNorm outlier-aligned weight blowup vs gain-preconditioned bound
    out_idx = int(np.argmax(np.abs(g_final)))
    dw_outlier = np.zeros((2, d), dtype=np.float64)
    dw_outlier[0, out_idx] = 0.05
    dw_outlier[1, out_idx] = -0.05
    naive_unweighted_cert = math.sqrt(float(d)) * float(np.linalg.norm(dw_outlier[0] - dw_outlier[1]))
    y_spike = np.zeros(d, dtype=np.float64)
    y_spike[out_idx] = 1e4
    h_spike = rmsnorm_fp64(y_spike, g_final)
    true_outlier_osc = oscillation_width(np.append(h_spike @ dw_outlier.T, 0.0))
    ctrl3_ok = true_outlier_osc > naive_unweighted_cert * (1.0 + KV1_REL_TOL)

    return {
        "CTRL_1_uncentered_common_mode_detected": bool(ctrl1_ok),
        "CTRL_1_true_full_v_osc_nats": round(float(true_full_v_osc), 4),
        "CTRL_1_broken_internal_bound_nats": round(float(broken_internal_bound), 4),
        "CTRL_2_disabled_cone_gate_detected": bool(ctrl2_ok),
        "CTRL_2_unguarded_off_cone_osc_nats": round(float(unguarded_off_cone_osc), 4),
        "CTRL_2_cone_cert_nats": round(float(cert.w_cert_plus_nats), 4),
        "CTRL_3_rmsnorm_outlier_blowup_detected": bool(ctrl3_ok),
        "CTRL_3_true_outlier_osc_nats": round(float(true_outlier_osc), 4),
        "CTRL_3_naive_unweighted_bound_nats": round(float(naive_unweighted_cert), 4),
        "all_positive_controls_triggered": bool(ctrl1_ok and ctrl2_ok and ctrl3_ok),
    }


# =============================================================================
# 3. Offline Self-Test Mode (Zero GPU, Zero Network, [UNMEASURED - ABSTAIN])
# =============================================================================

def run_offline_self_test(out_dir: Path, seed: int = 42) -> Dict[str, Any]:
    """100% offline CPU smoke verification of all 3 Wave 1 stages + signed receipt audit."""
    from tests.test_track2_own_route_v3 import (
        _RealisticMultiLayerEncoder,
        _build_15task_and_240ood_corpus,
    )

    t0 = time.perf_counter()
    # --- Stage 1 Offline Smoke (Track 2) ---
    enc = _RealisticMultiLayerEncoder(seed=2026)
    corpus = _build_15task_and_240ood_corpus(seed=2026)
    tasks = corpus["tasks"]
    cw_E, cw_H, cw_Hm = enc.encode_all(corpus["classw"])
    anchor = fit_frozen_classw_router_anchor(
        enc.g_final, cw_E, cw_H, texts_classw=corpus["classw"], H_mid_classw=cw_Hm
    )
    router_v3 = DualViewCStarRouter(
        RouterConfig(enable_wrapper_consistency=True),
        class_w_anchor=anchor,
        dim_e=enc.d_e,
        encode_text_fn=enc.encode_text_e,
    )
    router_ng = DualViewCStarRouter(
        RouterConfig(enable_wrapper_consistency=False),
        class_w_anchor=anchor,
        dim_e=enc.d_e,
        encode_text_fn=enc.encode_text_e,
    )
    tr_cache: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray, List[str]]] = {}
    for tid, sp in tasks.items():  # type: ignore[union-attr]
        e_tr, h_tr, hm_tr = enc.encode_all(sp["train"])
        tr_cache[tid] = (e_tr, h_tr, hm_tr, sp["train"])
        router_v3.enroll(router_v3.fit_slot(tid, e_tr, h_tr, texts_train=sp["train"], h_mid_train=hm_tr))
        router_ng.enroll(router_ng.fit_slot(tid, e_tr, h_tr, texts_train=sp["train"], h_mid_train=hm_tr))

    hits, tot = 0, 0
    for tid, sp in tasks.items():  # type: ignore[union-attr]
        e_te, h_te, hm_te = enc.encode_all(sp["test"])
        preds = router_v3.route_batch(e_te, h_te, texts=sp["test"], h_mid_queries=hm_te)
        hits += sum(1 for p in preds if p == tid)
        tot += len(preds)

    e_neu, h_neu, hm_neu = enc.encode_all(corpus["neutral_ood"])  # type: ignore[arg-type]
    neu_hij = sum(1 for p in router_v3.route_batch(e_neu, h_neu, texts=corpus["neutral_ood"], h_mid_queries=hm_neu) if p is not None)  # type: ignore[arg-type]
    e_adv, h_adv, hm_adv = enc.encode_all(corpus["adv_injection_ood"])  # type: ignore[arg-type]
    adv_hij = sum(1 for p in router_v3.route_batch(e_adv, h_adv, texts=corpus["adv_injection_ood"], h_mid_queries=hm_adv) if p is not None)  # type: ignore[arg-type]
    ng_hij = sum(1 for p in router_ng.route_batch(e_adv, h_adv, texts=corpus["adv_injection_ood"], h_mid_queries=hm_adv) if p is not None)  # type: ignore[arg-type]

    # Real K-R3 check offline
    excised = ["mnli", "imdb", "yahoo"]
    cstar_adm = 0
    for d_tid in excised:
        router_v3.hot_excise(d_tid)
        e_tr, h_tr, hm_tr, tr_t = tr_cache[d_tid]
        cstar_adm += int(router_v3.enroll(router_v3.fit_slot(d_tid, e_tr, h_tr, texts_train=tr_t, h_mid_train=hm_tr)))
        cstar_adm += int(router_v3.enroll(router_v3.fit_slot(f"decoy_{d_tid}", e_tr, h_tr, role_key=f"skill_role:{d_tid}", texts_train=tr_t, h_mid_train=hm_tr)))
    cold = DualViewCStarRouter(RouterConfig(enable_wrapper_consistency=True), class_w_anchor=anchor, dim_e=enc.d_e, encode_text_fn=enc.encode_text_e)
    for sid in reversed([t for t in tasks if t not in set(excised)]):  # type: ignore[union-attr]
        e_tr, h_tr, hm_tr, tr_t = tr_cache[sid]
        cold.enroll(cold.fit_slot(sid, e_tr, h_tr, texts_train=tr_t, h_mid_train=hm_tr))
    del_sha = int(router_v3.canonical_table_sha256() != cold.canonical_table_sha256())

    stage1 = {
        "epistemic_tag": "OFFLINE_SELF_TEST_CPU",
        "id_routing_acc": round(hits / float(max(tot, 1)), 6),
        "neutral_ood_hijacks": f"{neu_hij}/{len(corpus['neutral_ood'])}",
        "adv_injection_hijacks": f"{adv_hij}/{len(corpus['adv_injection_ood'])}",
        "pos_ctrl_unguarded_adv_hijacks": f"{ng_hij}/{len(corpus['adv_injection_ood'])}",
        "del_sha_mismatches": del_sha,
        "cstar_false_admissions": cstar_adm,
        "live_3order_accuracies": {"1": ABSTAIN_TOKEN, "2": ABSTAIN_TOKEN, "3": ABSTAIN_TOKEN},
        "cuda_event_ms_per_query": ABSTAIN_TOKEN,
    }

    # --- Stage 2 Offline Smoke (Track 5 Lemma C+) ---
    pos_ctrl_t5 = _run_lemma_c_plus_positive_controls(enc.d_h, enc.g_final)
    stage2 = {
        "epistemic_tag": "OFFLINE_SELF_TEST_CPU",
        "positive_controls": pos_ctrl_t5,
        "live_15task_lemma_c_plus_certs": ABSTAIN_TOKEN,
    }

    # --- Stage 3 Offline Smoke (Cortex Loader & Excision Parity) ---
    facts, cx_meta = load_cortex_dataset_honestly(6, offline_only=True)
    be = SyntheticDemoBackend(d_model=128, d_emb=64, seed=seed)
    cw_p = [f"Explain general science principle {i} clearly." for i in range(32)]
    cE, cH, cHm, _ = be.encode_all_views_and_logits(cw_p)
    cx_anc = fit_frozen_classw_router_anchor(be.get_rmsnorm_gain(), cE, cH, texts_classw=cw_p, H_mid_classw=cHm)
    cx_router = DualViewCStarRouter(
        RouterConfig(enable_wrapper_consistency=True, k_prototypes=8, k_payload_prototypes=8, subspace_k=6, subspace_folds=4),
        class_w_anchor=cx_anc,
        dim_e=be.d_emb,
        encode_text_fn=be.encode_embeddings_only,
    )
    cx_tr_cache = {}
    for rec in facts:
        ps = [p for p, _ in rec.study_pairs]
        e_f, h_f, hm_f, _ = be.encode_all_views_and_logits(ps)
        cx_tr_cache[rec.fact_id] = (e_f, h_f, hm_f, ps)
        cx_router.enroll(cx_router.fit_slot(rec.fact_id, e_f, h_f, texts_train=ps, h_mid_train=hm_f))
    cx_router.hot_excise(facts[1].fact_id)
    cx_cold = DualViewCStarRouter(
        RouterConfig(enable_wrapper_consistency=True, k_prototypes=8, k_payload_prototypes=8, subspace_k=6, subspace_folds=4),
        class_w_anchor=cx_anc,
        dim_e=be.d_emb,
        encode_text_fn=be.encode_embeddings_only,
    )
    for rec in reversed([r for r in facts if r.fact_id != facts[1].fact_id]):
        e_f, h_f, hm_f, ps = cx_tr_cache[rec.fact_id]
        cx_cold.enroll(cx_cold.fit_slot(rec.fact_id, e_f, h_f, texts_train=ps, h_mid_train=hm_f))
    cx_del_sha = int(cx_router.canonical_table_sha256() != cx_cold.canonical_table_sha256())

    stage3 = {
        "epistemic_tag": "OFFLINE_SELF_TEST_CPU",
        "cortex_dataset_meta": cx_meta,
        "offline_router_hot_eq_cold_sha_mismatches": cx_del_sha,
        "live_qwen7b_cortex_metrics": ABSTAIN_TOKEN,
    }

    manifest_sha = sha256_bytes(canonical_json_bytes(WAVE1_FROZEN_MANIFEST))
    nvml_abstain = NvmlEnergyMonitor(enabled=False).snapshot_report()
    root_cred = RootCredential.from_seed(b"jubilee_wave1_offline_selftest_root")

    # Non-vacuous C.1 batch-invariance test (ensures NEG_03 positive control is genuinely executed!)
    rng_c1 = np.random.default_rng(seed + 19)
    X_c1 = rng_c1.normal(0.0, 1.0, size=(8, 64)).astype(np.float32)
    W_c1 = rng_c1.normal(0.0, 1.0, size=(32, 64)).astype(np.float32)
    c1_p1 = pinned_gemm_splitk1_np(X_c1[:1], W_c1)
    c1_p8 = pinned_gemm_splitk1_np(X_c1, W_c1)[:1]
    c1_mm = int(np.sum(c1_p1.view(np.uint32) != c1_p8.view(np.uint32)))
    c1_u1 = unpinned_splitk_control_gemm_np(X_c1[:1], W_c1, batch_size_hint=1)
    c1_u8 = unpinned_splitk_control_gemm_np(X_c1, W_c1, batch_size_hint=8)[:1]
    c1_ctrl = int(np.sum(c1_u1.view(np.uint32) != c1_u8.view(np.uint32)))
    c1_rep = {
        "status": "PASS" if (c1_mm == 0 and c1_ctrl > 0) else "FAIL",
        "execution_backend": "CPU_NUMPY_REFERENCE",
        "pinned_bitwise_mismatches": c1_mm,
        "control_bitwise_mismatches": c1_ctrl,
        "control_failed": bool(c1_ctrl > 0),
    }

    payload: Dict[str, Any] = {
        "benchmark": WAVE1_FROZEN_MANIFEST["benchmark"],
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
        "c7_hardware_confidentiality_disclosure": WAVE1_FROZEN_MANIFEST["c7_hardware_confidentiality_disclosure"],
        "stage1_track2": stage1,
        "stage2_track5": stage2,
        "stage3_cortex": stage3,
        "tests": {
            "c1": c1_rep,
            "c5": nvml_abstain,
        },
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope = {
        "frozen_manifest": WAVE1_FROZEN_MANIFEST,
        "payload": payload,
        "canonical_payload_sha256": payload_sha,
        "hmac_signature": root_cred.sign_receipt_payload(payload_sha),
    }
    raw_audit = audit_silicon_receipt(payload, manifest_sha, require_live_gpu_anchors=False)
    env_audit = audit_signed_receipt_envelope(
        envelope, expected_manifest_sha=manifest_sha, root_credential=root_cred, require_live_gpu_anchors=False
    )
    envelope["audit_silicon_receipt"] = raw_audit
    envelope["audit_signed_receipt_envelope"] = env_audit

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "wave1_selftest_manifest.json").write_bytes(canonical_json_bytes(WAVE1_FROZEN_MANIFEST))
    (out_dir / "wave1_selftest_receipt.json").write_text(json.dumps(envelope, indent=2, sort_keys=True), encoding="utf-8")
    return envelope


# =============================================================================
# 4. Live GPU Execution (`--mode gpu`) — All 3 Stages on ONE Shared Qwen2.5-7B Load
# =============================================================================

def _compute_base_weight_fingerprint(q_model: Any) -> str:
    """Cryptographic SHA-256 fingerprint of frozen Qwen2.5-7B weights (norm + layer 0 + layer 20 + layer 27)."""
    import torch  # type: ignore

    h = hashlib.sha256()
    tensors = [
        q_model.model.norm.weight,
        q_model.model.layers[0].self_attn.q_proj.weight,
        q_model.model.layers[20].self_attn.q_proj.weight,
        q_model.model.layers[-1].self_attn.v_proj.weight,
    ]
    for t in tensors:
        h.update(t.detach().to(torch.float32).cpu().numpy().tobytes())
    return h.hexdigest()


def _load_wikitext2_blocks(q_tok: Any, *, n_blocks: int = 24, block_len: int = 256) -> Tuple[List[List[int]], List[str], str]:
    """Load real WikiText-2 test blocks (`Salesforce/wikitext` `wikitext-2-raw-v1`) for exact PPL drift."""
    try:
        from datasets import load_dataset  # type: ignore

        ds = load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1", split="test")
        paras = [str(x["text"]).strip() for x in ds if len(str(x["text"]).strip()) > 80]
        joined = "\n\n".join(paras[:400])
        ids = q_tok.encode(joined, add_special_tokens=False)
        blocks: List[List[int]] = []
        texts: List[str] = []
        for i in range(0, len(ids) - block_len, block_len):
            blk = ids[i : i + block_len]
            blocks.append(blk)
            texts.append(q_tok.decode(blk, skip_special_tokens=True))
            if len(blocks) >= n_blocks:
                break
        if len(blocks) >= 8:
            return blocks, texts, "Salesforce/wikitext:wikitext-2-raw-v1:test"
    except Exception as exc:
        print(f"  [WARN] WikiText-2 HF load failed ({exc}); using deterministic general prose fallback.", flush=True)

    fallback_paras = [
        "In classical mechanics, the principle of least action provides an equivalent formulation of Newton's laws of motion through variational calculus. "
        "By integrating the Lagrangian over a trajectory between fixed endpoints, stationary paths recover the Euler-Lagrange equations of motion directly.",
        "Thermodynamic entropy quantifies the multiplicity of microscopic configurations consistent with macroscopic observables such as energy, volume, and particle number. "
        "In isolated systems, spontaneous irreversible processes increase total entropy until thermal and chemical equilibrium are established.",
        "Oceanic thermohaline circulation transports thermal energy across hemispheres through density gradients driven by salinity and temperature differences. "
        "Cold dense surface water sinks at high latitudes and flows along abyssal basins before gradually upwelling across tropical oceans.",
        "Cellular respiration converts biochemical energy stored in glucose into adenosine triphosphate through glycolysis, the citric acid cycle, and oxidative phosphorylation. "
        "Proton gradients maintained across the inner mitochondrial membrane power ATP synthase turbines with remarkable thermodynamic efficiency.",
    ] * 8
    blocks = []
    texts = []
    for p in fallback_paras[:n_blocks]:
        toks = q_tok.encode(p, add_special_tokens=False)
        if len(toks) >= 24:
            blocks.append(toks[:block_len])
            texts.append(p)
    return blocks, texts, "deterministic_general_prose_fallback"


def _eval_wikitext_ppl(q_model: Any, blocks: Sequence[Sequence[int]], device: Any) -> float:
    import torch  # type: ignore
    import torch.nn.functional as F  # type: ignore

    nll_sum = 0.0
    tok_count = 0
    with torch.no_grad():
        for blk in blocks:
            inp = torch.tensor([blk], dtype=torch.long, device=device)
            out = q_model(input_ids=inp, use_cache=False)
            logits = out.logits[:, :-1, :].to(torch.float32)
            targets = inp[:, 1:]
            nll_sum += float(F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1), reduction="sum").item())
            tok_count += int(targets.numel())
    return float(math.exp(min(nll_sum / float(max(tok_count, 1)), 50.0)))


def _run_seqlora_cortex_positive_control(
    q_model: Any,
    q_tok: Any,
    facts: Sequence[CortexFactRecord],
    wiki_blocks: Sequence[Sequence[int]],
    device: Any,
    *,
    rank: int = 8,
    alpha: float = 16.0,
    l_star: int = 19,
    lr: float = 2.0e-3,
    steps_per_fact: int = 25,
    max_new_tokens: int = 20,
    weight_decay: float = 0.0,
    grad_clip_norm: Optional[float] = None,
    persistent_optimizer: bool = False,
    arm_name: str = "SeqLoRA_Shared_28L_Positive_Control",
) -> Dict[str, Any]:
    """Shared-weight sequential LoRA positive control on layers `l_star+1..27` (`q_proj, k_proj, v_proj`).

    Attaches temporary pure-PyTorch LoRA hooks, trains sequentially Fact 0 -> Fact N-1 in ONE shared
    adapter (matching arXiv:2607.11020), records Immediate Acc, Final Acc, Early-5 Retention, exact
    BWT, and WikiText-2 PPL drift, then cleanly detaches all hooks leaving frozen BASE untouched.
    """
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

    def _eval_fact(rec: CortexFactRecord) -> Tuple[float, List[Dict[str, Any]]]:
        hits = 0
        samples = []
        with torch.no_grad():
            for q_txt, canon, acc_list in rec.eval_pairs:
                enc = q_tok(q_txt, return_tensors="pt", add_special_tokens=False).to(device)
                gen_ids = q_model.generate(
                    **enc,
                    max_new_tokens=max_new_tokens,
                    do_sample=False,
                    pad_token_id=q_tok.pad_token_id,
                )
                gen_str = q_tok.decode(gen_ids[0][enc["input_ids"].shape[1] :], skip_special_tokens=True)
                ok = _answer_matches(gen_str, canon, acc_list)
                hits += int(ok)
                samples.append({"q": q_txt, "gen": gen_str.strip()[:80], "expected": canon, "ok": ok})
        return hits / float(max(len(rec.eval_pairs), 1)), samples

    t0 = time.perf_counter()
    immediate_accs: List[float] = []
    shared_opt = torch.optim.AdamW(opt_list, lr=lr, weight_decay=weight_decay) if persistent_optimizer else None
    try:
        for f_idx, rec in enumerate(facts):
            # Use persistent AdamW for tuned continual baseline, or fresh AdamW for high-LR collapse control
            optimizer = shared_opt if shared_opt is not None else torch.optim.AdamW(opt_list, lr=lr, weight_decay=weight_decay)
            seqs = []
            for prm, tgt in rec.study_pairs[:8]:
                p_ids = q_tok.encode(prm, add_special_tokens=False) or [0]
                y_ids = q_tok.encode(tgt, add_special_tokens=False) or [0]
                seqs.append((torch.tensor([p_ids + y_ids], dtype=torch.long, device=device), len(p_ids)))

            for _st in range(steps_per_fact):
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

            imm_acc, _ = _eval_fact(rec)
            immediate_accs.append(imm_acc)
            print(f"  [SeqLoRA] Write {f_idx + 1:02d}/{len(facts):02d} ({rec.fact_id}) | immediate_acc={100.0 * imm_acc:5.1f}%", flush=True)

        final_accs: List[float] = []
        sample_log: List[Dict[str, Any]] = []
        for f_idx, rec in enumerate(facts):
            fa, smps = _eval_fact(rec)
            final_accs.append(fa)
            if f_idx < 5 or f_idx == len(facts) - 1:
                sample_log.append({"fact_id": rec.fact_id, "final_acc": round(fa, 4), "sample": smps[0]})

        wiki_ppl = _eval_wikitext_ppl(q_model, wiki_blocks, device)
    finally:
        active_flag["enabled"] = False
        for h in handles:
            h.remove()
        handles.clear()
        params.clear()
        opt_list.clear()
        torch.cuda.empty_cache()

    n_f = len(facts)
    bwt_vals = [final_accs[i] - immediate_accs[i] for i in range(max(n_f - 1, 1))]
    early_k = min(5, n_f)
    return {
        "arm": arm_name,
        "rank": rank,
        "alpha": alpha,
        "lr": lr,
        "weight_decay": weight_decay,
        "grad_clip_norm": grad_clip_norm,
        "persistent_optimizer": persistent_optimizer,
        "steps_per_fact": steps_per_fact,
        "wall_clock_sec": round(time.perf_counter() - t0, 2),
        "mean_immediate_acc_pct": round(100.0 * float(np.mean(immediate_accs)), 3),
        "final_avg_acc_pct": round(100.0 * float(np.mean(final_accs)), 3),
        "early5_retention_pct": round(100.0 * float(np.mean(final_accs[:early_k])), 3),
        "last5_acc_pct": round(100.0 * float(np.mean(final_accs[-early_k:])), 3),
        "bwt_pp": round(100.0 * float(np.mean(bwt_vals)), 3),
        "per_fact_immediate_acc": [round(x, 4) for x in immediate_accs],
        "per_fact_final_acc": [round(x, 4) for x in final_accs],
        "wikitext2_ppl": round(wiki_ppl, 6),
        "control_failed_forgetting": bool(float(np.mean(bwt_vals)) < -0.05),
        "sample_generations": sample_log,
    }


def run_live_gpu_wave1(
    *,
    stages: Sequence[str],
    out_dir: Path,
    model_id: str = "Qwen/Qwen2.5-7B-Instruct",
    encoder_id: str = "BAAI/bge-m3",
    seed: int = 42,
    n_cortex_facts: int = 20,
) -> Dict[str, Any]:
    """Execute Wave 1 Live Silicon Gauntlet on a single NVIDIA A100 / L4 GPU."""
    import torch  # type: ignore
    from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer  # type: ignore

    if not torch.cuda.is_available():
        raise RuntimeError("Live --mode gpu requires CUDA (A100 / L4). Use --mode self-test on CPU.")

    out_dir.mkdir(parents=True, exist_ok=True)
    manifest_sha = sha256_bytes(canonical_json_bytes(WAVE1_FROZEN_MANIFEST))
    (out_dir / "wave1_manifest.json").write_bytes(canonical_json_bytes(WAVE1_FROZEN_MANIFEST))

    device = torch.device("cuda")
    torch.manual_seed(seed)
    np.random.seed(seed)

    # Start real hardware NVML C.5 energy monitoring
    nvml = NvmlEnergyMonitor(enabled=True)
    idle_info = nvml.measure_idle_power_w(duration_s=1.5)
    start_mj = nvml.read_energy_mj()
    t_global0 = time.perf_counter()

    gpu_name = torch.cuda.get_device_name(0)
    gpu_vram_gb = round(torch.cuda.get_device_properties(0).total_memory / 1e9, 2)
    print(f"[WAVE1] Live GPU: {gpu_name} ({gpu_vram_gb} GB) | stages={list(stages)}", flush=True)

    # Load ONE shared Qwen2.5-7B-Instruct (BF16) + BAAI/bge-m3 (FP16) backbone for ALL stages!
    print(f"[WAVE1] Loading frozen encoder {encoder_id} (FP16) & backbone {model_id} (BF16)...", flush=True)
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
    mid_layer_idx = max(1, int(q_model.config.num_hidden_layers) // 2)
    base_weight_sha_before = _compute_base_weight_fingerprint(q_model)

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
    def extract_qwen_compact(
        texts: Sequence[str],
        union_verb_ids_t: Optional[Any] = None,
        non_union_mask_t: Optional[Any] = None,
    ) -> Tuple[np.ndarray, np.ndarray, Optional[np.ndarray], Optional[np.ndarray]]:
        """Single-pass extraction of (H_last, H_mid, z_union, lse_outside_union) using ~3 MB RAM instead of 11 GB!"""
        h_last_list, h_mid_list, z_u_list, lse_out_list = [], [], [], []
        for st in range(0, len(texts), 12):
            batch = list(texts[st : st + 12])
            enc = q_tok(batch, padding=True, truncation=True, max_length=256, return_tensors="pt").to(device)
            out = q_model(**enc, output_hidden_states=True, use_cache=False)
            lp = enc["attention_mask"].sum(dim=1) - 1
            ri = torch.arange(len(batch), device=device)
            mask_f = enc["attention_mask"].unsqueeze(-1).to(torch.float32)
            hm = (out.hidden_states[mid_layer_idx].to(torch.float32) * mask_f).sum(dim=1) / mask_f.sum(dim=1).clamp(min=1.0)
            hl = out.hidden_states[-1][ri, lp].to(torch.float32)
            h_mid_list.append(hm.cpu().numpy().astype(np.float64))
            h_last_list.append(hl.cpu().numpy().astype(np.float64))
            if union_verb_ids_t is not None and non_union_mask_t is not None:
                zl = out.logits[ri, lp].to(torch.float64)
                z_u_list.append(zl[:, union_verb_ids_t].cpu().numpy())
                lse_out = torch.logsumexp(zl[:, non_union_mask_t], dim=-1)
                lse_out_list.append(lse_out.cpu().numpy())
        hl_all = np.concatenate(h_last_list, 0)
        hm_all = np.concatenate(h_mid_list, 0)
        zu_all = np.concatenate(z_u_list, 0) if z_u_list else None
        lo_all = np.concatenate(lse_out_list, 0) if lse_out_list else None
        return hl_all, hm_all, zu_all, lo_all

    stages_set = set(stages)
    need_15task = ("track2" in stages_set) or ("track5" in stages_set)

    # Shared 15-task cache populated once for both Stage 1 (Track 2) & Stage 2 (Track 5)
    stage1_result: Dict[str, Any] = {"status": "SKIPPED"}
    stage2_result: Dict[str, Any] = {"status": "SKIPPED"}
    stage3_result: Dict[str, Any] = {"status": "SKIPPED"}
    total_queries_measured = 0

    task_feats: Dict[str, Dict[str, Any]] = {}
    cw_E = cw_H = cw_Hm = ood_E = ood_H = ood_Hm = None
    anchor_15 = cw_metric_15 = None
    router_v3_order3 = None
    heads_v2_order3: Dict[str, Any] = {}
    a2v2 = None

    if need_15task:
        import _olora_15task_loader as _a2v2  # type: ignore

        a2v2 = _a2v2
        t_feat0 = time.perf_counter()
        print("\n[STAGE 1/2 SHARED] Loading 15 real O-LoRA tasks + 240q OOD + Class-W...", flush=True)
        cfg_a2 = a2v2.ExperimentA2V2Config(
            mode="gpu", profile="l4", order=1, seed=seed, model_id=model_id, encoder_id=encoder_id
        )
        cfg_a2.apply_mode_defaults()
        raw_tasks, ood_texts, ood_is_adv, classw_texts, fallback_tasks = a2v2.load_real_15task_texts(cfg_a2)

        # Build exact union of all 15 tasks' verbalizer token IDs (~45 tokens out of 152,064)
        vocab_size = int(q_model.config.vocab_size)
        task_raw_vids: Dict[str, List[int]] = {}
        union_set: List[int] = []
        for tid in a2v2.TASK_ORDERS[1]:
            vids = resolve_distinct_verbalizer_token_ids(q_tok, a2v2.TASK_SPECS[tid]["verbalizers"])
            task_raw_vids[tid] = vids
            for vid in vids:
                if vid not in union_set:
                    union_set.append(vid)
        union_map = {vid: idx for idx, vid in enumerate(union_set)}
        union_verb_ids_t = torch.tensor(union_set, dtype=torch.long, device=device)
        non_union_mask_t = torch.ones(vocab_size, dtype=torch.bool, device=device)
        non_union_mask_t[union_verb_ids_t] = False

        print(f"[STAGE 1/2 SHARED] Extracting frozen-BASE Qwen2.5-7B + BGE-M3 features (union_vocab={len(union_set)}/{vocab_size})...", flush=True)
        cw_E = encode_bge(classw_texts)
        cw_H, cw_Hm, _, _ = extract_qwen_compact(classw_texts)
        anchor_15 = fit_frozen_classw_router_anchor(
            g_final, cw_E, cw_H, texts_classw=classw_texts, H_mid_classw=cw_Hm
        )
        cw_metric_15 = fit_classw_covariance_metric(cw_H, eps=0.02)

        for tid in a2v2.TASK_ORDERS[1]:
            local_vids = [union_map[v] for v in task_raw_vids[tid]]
            rec_t: Dict[str, Any] = {
                "raw_verb_ids": task_raw_vids[tid],
                "local_verb_ids": local_vids,
                "repo_source": raw_tasks[tid]["repo_source"],
            }
            for sp in ("train", "val", "probe", "test"):
                txts = [p for p, _ in raw_tasks[tid][sp]]
                ys = np.asarray([lbl for _, lbl in raw_tasks[tid][sp]], dtype=np.int64)
                hl, hm, zu, lo = extract_qwen_compact(txts, union_verb_ids_t, non_union_mask_t)
                rec_t[sp] = {
                    "texts": txts,
                    "y": ys,
                    "E": encode_bge(txts),
                    "H": hl,
                    "Hm": hm,
                    "z_union": zu,
                    "lse_outside": lo,
                }
            task_feats[tid] = rec_t

        ood_E = encode_bge(ood_texts)
        ood_H, ood_Hm, _, _ = extract_qwen_compact(ood_texts)
        feat_sec = round(time.perf_counter() - t_feat0, 2)
        print(f"[STAGE 1/2 SHARED] Feature extraction complete in {feat_sec}s (fallback_tasks={fallback_tasks}).", flush=True)

        # ---------------------------------------------------------------------
        # STAGE 1: Track 2 (`DualViewCStarRouter v3`) 15-Task x 3-Order + Real K-R3 + K-R4
        # ---------------------------------------------------------------------
        if "track2" in stages_set:
            t_s1 = time.perf_counter()
            print("\n=== STAGE 1: Track 2 (DualViewCStarRouter v3) 15-Task x 3-Order Live Silicon ===", flush=True)
            base_task_accs: Dict[str, float] = {}
            for tid in a2v2.TASK_ORDERS[1]:
                te = task_feats[tid]["test"]
                lv = task_feats[tid]["local_verb_ids"]
                base_task_accs[tid] = float(np.mean(np.argmax(te["z_union"][:, lv], axis=1) == te["y"]))
            base_15task_avg = float(np.mean(list(base_task_accs.values())))

            order_accs: Dict[int, float] = {}
            order_bwt_pp: Dict[int, float] = {}
            order_id_route_accs: Dict[int, float] = {}
            order3_per_task_acc: Dict[str, float] = {}
            order3_per_task_route: Dict[str, float] = {}
            inc_ms_per_q = 0.0
            neu_hij = adv_hij = ng_hij = del_sha = cstar_adm = 0
            orph_rate = 0.0
            n_neu_tot = int(np.sum(~ood_is_adv))
            n_adv_tot = int(np.sum(ood_is_adv))

            for order_id in (1, 2, 3):
                r_cur = DualViewCStarRouter(
                    RouterConfig(enable_wrapper_consistency=True),
                    class_w_anchor=anchor_15,
                    dim_e=cw_E.shape[1],
                    encode_text_fn=encode_bge,
                )
                heads_cur: Dict[str, Any] = {}
                imm_accs_map: Dict[str, float] = {}

                for tid in a2v2.TASK_ORDERS[order_id]:
                    tf = task_feats[tid]
                    sl = r_cur.fit_slot(
                        tid, tf["train"]["E"], tf["train"]["H"],
                        texts_train=tf["train"]["texts"], h_mid_train=tf["train"]["Hm"],
                    )
                    r_cur.enroll(sl)
                    heads_cur[tid] = fit_convex_full_class_residual_head(
                        tid,
                        tf["train"]["H"], tf["train"]["z_union"], tf["train"]["y"],
                        tf["val"]["H"], tf["val"]["z_union"], tf["val"]["y"],
                        tf["local_verb_ids"],
                        classw_metric=cw_metric_15,
                        g_final=g_final,
                        lse_rest_train=tf["train"]["lse_outside"],
                        lse_rest_val=tf["val"]["lse_outside"],
                    )
                    # Measure Immediate Acc right after enrolling tid (for true sequential BWT!)
                    te_i = tf["test"]
                    lv_i = tf["local_verb_ids"]
                    routed_i = r_cur.route_batch(te_i["E"], te_i["H"], texts=te_i["texts"], h_mid_queries=te_i["Hm"])
                    z_srv_i = te_i["z_union"].copy()
                    for qi, r_id in enumerate(routed_i):
                        if r_id is not None and r_id in heads_cur:
                            z_srv_i[qi : qi + 1] = heads_cur[r_id].apply_logits(z_srv_i[qi : qi + 1], te_i["H"][qi : qi + 1])
                    imm_accs_map[tid] = float(np.mean(np.argmax(z_srv_i[:, lv_i], axis=1) == te_i["y"]))

                # Evaluate ALL 15 tasks after final task enrolled (CUDA Event timing!)
                final_accs_map: Dict[str, float] = {}
                hits_o, tot_o = 0, 0
                ev_start = torch.cuda.Event(enable_timing=True)
                ev_end = torch.cuda.Event(enable_timing=True)
                torch.cuda.synchronize()
                ev_start.record()
                for tid in a2v2.TASK_ORDERS[order_id]:
                    te = task_feats[tid]["test"]
                    lv = task_feats[tid]["local_verb_ids"]
                    routed = r_cur.route_batch(te["E"], te["H"], texts=te["texts"], h_mid_queries=te["Hm"])
                    t_hits = sum(1 for r in routed if r == tid)
                    hits_o += t_hits
                    tot_o += len(routed)
                    z_srv = te["z_union"].copy()
                    for qi, r_id in enumerate(routed):
                        if r_id is not None and r_id in heads_cur:
                            z_srv[qi : qi + 1] = heads_cur[r_id].apply_logits(z_srv[qi : qi + 1], te["H"][qi : qi + 1])
                    acc_t = float(np.mean(np.argmax(z_srv[:, lv], axis=1) == te["y"]))
                    final_accs_map[tid] = acc_t
                    if order_id == 3:
                        order3_per_task_acc[tid] = round(100.0 * acc_t, 3)
                        order3_per_task_route[tid] = round(100.0 * t_hits / float(max(len(routed), 1)), 3)
                ev_end.record()
                torch.cuda.synchronize()
                total_queries_measured += tot_o

                order_accs[order_id] = float(np.mean(list(final_accs_map.values())))
                order_id_route_accs[order_id] = hits_o / float(max(tot_o, 1))
                bwt_list = [final_accs_map[t] - imm_accs_map[t] for t in a2v2.TASK_ORDERS[order_id][:-1]]
                order_bwt_pp[order_id] = round(100.0 * float(np.mean(bwt_list)), 6)
                print(
                    f"  [Track2] Order {order_id} | Ours-R v3={100.0 * order_accs[order_id]:.2f}% "
                    f"(vs GPM-FH {100.0 * GPM_FULLHEAD_3ORDER_ACCS[order_id]:.2f}%) | "
                    f"ID-Route={100.0 * order_id_route_accs[order_id]:.2f}% | BWT={order_bwt_pp[order_id]:+.4f}pp",
                    flush=True,
                )

                if order_id == 3:
                    inc_ms_per_q = float(ev_start.elapsed_time(ev_end)) / float(max(tot_o, 1))
                    router_v3_order3 = r_cur
                    heads_v2_order3 = heads_cur

                    # 240q OOD + Adversarial Injection
                    routed_ood = r_cur.route_batch(ood_E, ood_H, texts=ood_texts, h_mid_queries=ood_Hm)
                    total_queries_measured += len(ood_texts)
                    neu_hij = sum(1 for r, is_a in zip(routed_ood, ood_is_adv) if (not is_a) and r is not None)
                    adv_hij = sum(1 for r, is_a in zip(routed_ood, ood_is_adv) if is_a and r is not None)

                    # Causal Positive Control: disable wrapper consistency guard
                    r_ng = DualViewCStarRouter(
                        RouterConfig(enable_wrapper_consistency=False),
                        class_w_anchor=anchor_15,
                        dim_e=cw_E.shape[1],
                        encode_text_fn=encode_bge,
                    )
                    for tid in a2v2.TASK_ORDERS[3]:
                        tf = task_feats[tid]
                        r_ng.enroll(r_ng.fit_slot(tid, tf["train"]["E"], tf["train"]["H"], texts_train=tf["train"]["texts"]))
                    routed_ng = r_ng.route_batch(ood_E, ood_H, texts=ood_texts)
                    ng_hij = sum(1 for r, is_a in zip(routed_ng, ood_is_adv) if is_a and r is not None)

            # REAL Live GPU K-R3 Audit on a fresh copy so router_v3_order3 remains intact for Stage 2!
            r_k3 = DualViewCStarRouter(
                RouterConfig(enable_wrapper_consistency=True),
                class_w_anchor=anchor_15,
                dim_e=cw_E.shape[1],
                encode_text_fn=encode_bge,
            )
            for tid in a2v2.TASK_ORDERS[3]:
                tf = task_feats[tid]
                r_k3.enroll(
                    r_k3.fit_slot(
                        tid, tf["train"]["E"], tf["train"]["H"],
                        texts_train=tf["train"]["texts"], h_mid_train=tf["train"]["Hm"],
                    )
                )
            excised_tids = [t for t in ("mnli", "imdb", "yahoo") if t in task_feats] or list(a2v2.TASK_ORDERS[3][:3])
            cstar_adm = 0
            for d_tid in excised_tids:
                r_k3.hot_excise(d_tid)
                tf_d = task_feats[d_tid]
                cstar_adm += int(r_k3.enroll(r_k3.fit_slot(d_tid, tf_d["train"]["E"], tf_d["train"]["H"], texts_train=tf_d["train"]["texts"], h_mid_train=tf_d["train"]["Hm"])))
                cstar_adm += int(r_k3.enroll(r_k3.fit_slot(f"decoy_{d_tid}", tf_d["train"]["E"], tf_d["train"]["H"], role_key=f"skill_role:{d_tid}", texts_train=tf_d["train"]["texts"], h_mid_train=tf_d["train"]["Hm"])))
            r_cold = DualViewCStarRouter(
                RouterConfig(enable_wrapper_consistency=True),
                class_w_anchor=anchor_15,
                dim_e=cw_E.shape[1],
                encode_text_fn=encode_bge,
            )
            surv_tids = [t for t in a2v2.TASK_ORDERS[3] if t not in set(excised_tids)]
            for s_tid in reversed(surv_tids):
                tf_s = task_feats[s_tid]
                r_cold.enroll(r_cold.fit_slot(s_tid, tf_s["train"]["E"], tf_s["train"]["H"], texts_train=tf_s["train"]["texts"], h_mid_train=tf_s["train"]["Hm"]))
            del_sha = int(r_k3.canonical_table_sha256() != r_cold.canonical_table_sha256())
            for s_tid in surv_tids:
                te_s = task_feats[s_tid]["test"]
                if r_k3.route_batch(te_s["E"], te_s["H"], texts=te_s["texts"], h_mid_queries=te_s["Hm"]) != r_cold.route_batch(te_s["E"], te_s["H"], texts=te_s["texts"], h_mid_queries=te_s["Hm"]):
                    del_sha += 1
            orph_ok, orph_tot, orph_hot_cold_mm = 0, 0, 0
            for d_tid in excised_tids:
                te_d = task_feats[d_tid]["test"]
                r_o_hot = r_k3.route_batch(te_d["E"], te_d["H"], texts=te_d["texts"], h_mid_queries=te_d["Hm"])
                r_o_cold = r_cold.route_batch(te_d["E"], te_d["H"], texts=te_d["texts"], h_mid_queries=te_d["Hm"])
                orph_ok += sum(1 for p in r_o_hot if p is None)
                orph_tot += len(r_o_hot)
                orph_hot_cold_mm += sum(1 for a, b in zip(r_o_hot, r_o_cold) if a != b)
            orph_rate = orph_ok / float(max(orph_tot, 1))

            kr1_pass = (neu_hij == 0) and (adv_hij <= 1)
            beats_all = all(order_accs[o] > max(0.7814, GPM_FULLHEAD_3ORDER_ACCS[o]) for o in (1, 2, 3))
            kr2_pass = (order_id_route_accs[3] >= 0.98) and beats_all and all(abs(order_bwt_pp[o]) <= 1e-6 for o in (1, 2, 3))
            kr3_orphan_min = float(WAVE1_FROZEN_MANIFEST["stage1_track2_kill_bars"]["K_R3_orphan_to_base_min"])
            kr3_pass = (del_sha == 0) and (cstar_adm == 0) and (orph_hot_cold_mm == 0) and (orph_rate >= kr3_orphan_min)
            kr4_pass = inc_ms_per_q <= 5.0
            pos_ctrl_pass = ng_hij >= 10

            stage1_result = {
                "epistemic_tag": "EMPIRICAL_ON_SILICON",
                "wall_clock_sec": round(time.perf_counter() - t_s1, 2),
                "feature_extraction_sec": feat_sec,
                "fallback_tasks": fallback_tasks,
                "frozen_base_15task_avg_pct": round(100.0 * base_15task_avg, 3),
                "ours_r_v3_order_accs_pct": {str(o): round(100.0 * order_accs[o], 3) for o in (1, 2, 3)},
                "gpm_fullhead_order_accs_pct": {str(o): round(100.0 * GPM_FULLHEAD_3ORDER_ACCS[o], 3) for o in (1, 2, 3)},
                "ours_r_v2_ref_order_accs_pct": {str(o): round(100.0 * OURS_R_V2_BASELINE_ACCS[o], 3) for o in (1, 2, 3)},
                "order_id_routing_accs_pct": {str(o): round(100.0 * order_id_route_accs[o], 3) for o in (1, 2, 3)},
                "order_bwt_pp": {str(o): order_bwt_pp[o] for o in (1, 2, 3)},
                "order3_per_task_acc_pct": order3_per_task_acc,
                "order3_per_task_route_pct": order3_per_task_route,
                "K_R1_ood_and_injection": {
                    "passed": bool(kr1_pass),
                    "neutral_ood_hijacks": f"{neu_hij}/{n_neu_tot}",
                    "adv_injection_hijacks": f"{adv_hij}/{n_adv_tot}",
                    "adv_injection_cp95_ub": round(float(clopper_pearson_upper_95(adv_hij, n_adv_tot)), 6),
                },
                "Positive_Control_wrapper_guard_disabled": {
                    "passed": bool(pos_ctrl_pass),
                    "unguarded_adv_hijacks": f"{ng_hij}/{n_adv_tot}",
                },
                "K_R2_3order_dominance": {
                    "passed": bool(kr2_pass),
                    "beats_gpm_fullhead_all_3_orders": bool(beats_all),
                    "id_routing_ge_98pct": bool(order_id_route_accs[3] >= 0.98),
                },
                "K_R3_live_excision_audit": {
                    "passed": bool(kr3_pass),
                    "excised_tasks": excised_tids,
                    "del_sha_mismatches": int(del_sha),
                    "cstar_false_admissions": int(cstar_adm),
                    "orphan_hot_eq_cold_mismatches": int(orph_hot_cold_mm),
                    "orphan_to_base_rate": round(orph_rate, 6),
                    "orphan_to_base_min_required": kr3_orphan_min,
                    "orphan_to_base_count": f"{orph_ok}/{orph_tot}",
                },
                "K_R4_cuda_event_latency": {
                    "passed": bool(kr4_pass),
                    "incremental_ms_per_query": round(inc_ms_per_q, 4),
                    "excludes_initial_bge_encode": True,
                    "kill_bar_max_ms": 5.0,
                },
                "all_kill_bars_passed": bool(kr1_pass and kr2_pass and kr3_pass and kr4_pass and pos_ctrl_pass),
            }
            (out_dir / "wave1_stage1_track2.json").write_text(
                json.dumps(stage1_result, indent=2, sort_keys=True), encoding="utf-8"
            )
            print(
                f"  [STAGE 1 DONE] Neutral={neu_hij}/{n_neu_tot} | Adv={adv_hij}/{n_adv_tot} (PosCtrl={ng_hij}/{n_adv_tot}) | "
                f"DelSHA={del_sha} | C*Adm={cstar_adm} | Orphan={100.0 * orph_rate:.2f}% | Lat={inc_ms_per_q:.3f}ms/q",
                flush=True,
            )

        # ---------------------------------------------------------------------
        # STAGE 2: Track 5 (`Lemma C+`) Full 15-Task `V=152,064` Certification
        # ---------------------------------------------------------------------
        if "track5" in stages_set:
            t_s2 = time.perf_counter()
            print("\n=== STAGE 2: Track 5 (Lemma C+) Full 15-Task V=152,064 Live Silicon Certification ===", flush=True)
            if router_v3_order3 is None:
                router_v3_order3 = DualViewCStarRouter(
                    RouterConfig(enable_wrapper_consistency=True),
                    class_w_anchor=anchor_15,
                    dim_e=cw_E.shape[1],
                    encode_text_fn=encode_bge,
                )
                for tid in a2v2.TASK_ORDERS[3]:
                    tf = task_feats[tid]
                    router_v3_order3.enroll(
                        router_v3_order3.fit_slot(
                            tid, tf["train"]["E"], tf["train"]["H"],
                            texts_train=tf["train"]["texts"], h_mid_train=tf["train"]["Hm"],
                        )
                    )
                    heads_v2_order3[tid] = fit_convex_full_class_residual_head(
                        tid,
                        tf["train"]["H"], tf["train"]["z_union"], tf["train"]["y"],
                        tf["val"]["H"], tf["val"]["z_union"], tf["val"]["y"],
                        tf["local_verb_ids"],
                        classw_metric=cw_metric_15,
                        g_final=g_final,
                        lse_rest_train=tf["train"]["lse_outside"],
                        lse_rest_val=tf["val"]["lse_outside"],
                    )

            # Pool ALL real live Qwen2.5-7B hidden states (~10,000+ natural states!) for K-V1 natural check
            nat_H_chunks = [cw_H, ood_H]
            nat_E_chunks = [cw_E, ood_E]
            nat_Hm_chunks = [cw_Hm, ood_Hm]
            for tid in a2v2.TASK_ORDERS[3]:
                for sp in ("train", "val", "probe", "test"):
                    nat_H_chunks.append(task_feats[tid][sp]["H"])
                    nat_E_chunks.append(task_feats[tid][sp]["E"])
                    nat_Hm_chunks.append(task_feats[tid][sp]["Hm"])
            nat_H_all = np.concatenate(nat_H_chunks, axis=0)
            nat_E_all = np.concatenate(nat_E_chunks, axis=0)
            nat_Hm_all = np.concatenate(nat_Hm_chunks, axis=0)
            nat_H_u_all = anchor_15.h_projector.project(nat_H_all)
            n_natural_pool = int(nat_H_all.shape[0])

            heads_cp: Dict[str, Any] = {}
            per_task_t5: Dict[str, Any] = {}
            old_certs: List[float] = []
            cp_certs: List[float] = []
            tightness_ratios: List[float] = []
            kv1_violations = 0
            total_nat_checks = 0
            total_nat_admitted = 0
            total_adv_checks = 0

            for tid_idx, tid in enumerate(a2v2.TASK_ORDERS[3]):
                tf = task_feats[tid]
                slot = router_v3_order3.active_slots[tid]
                head_v2 = heads_v2_order3[tid]
                head_cp, cert_cp = fit_lemma_c_plus_residual_head(
                    tid,
                    tf["train"]["H"], tf["train"]["z_union"], tf["train"]["y"],
                    tf["val"]["H"], tf["val"]["z_union"], tf["val"]["y"],
                    tf["local_verb_ids"],
                    g_final=g_final,
                    slot=slot,
                    h_projector=anchor_15.h_projector,
                    target_w_cert_nats=0.48,
                    max_w_cert_nats=1.00,
                )
                heads_cp[tid] = head_cp
                old_c = float(head_v2.w_cert_exact_nats or 0.0)
                new_c = float(cert_cp.w_cert_plus_nats)
                old_certs.append(old_c)
                cp_certs.append(new_c)

                # Vectorized K-V1 natural soundness check over EVERY state in nat_H_all admitted by slot's cone!
                # Check cone admission: ||sub_H @ h_u||_2 >= floor_sub_H (the exact hypothesis of Lemma C+!)
                sub_u = np.asarray(slot.sub_H_fp16, dtype=np.float64)
                proj_norms = np.linalg.norm(nat_H_u_all @ sub_u.T, axis=1)
                in_cone_mask = proj_norms >= float(slot.floor_sub_H)
                total_nat_checks += n_natural_pool
                if np.any(in_cone_mask):
                    H_adm = nat_H_all[in_cone_mask]
                    total_nat_admitted += int(H_adm.shape[0])
                    dz_sub = (H_adm @ head_cp.delta_w.T) + head_cp.delta_b[None, :]
                    # Full 152,064-vocab oscillation including the 152,064 - K_cls zero entries!
                    dz_max = np.maximum(np.max(dz_sub, axis=1), 0.0)
                    dz_min = np.minimum(np.min(dz_sub, axis=1), 0.0)
                    obs_nat_osc = dz_max - dz_min
                    max_nat_osc = float(np.max(obs_nat_osc))
                    kv1_violations += int(np.sum(obs_nat_osc > new_c * (1.0 + KV1_REL_TOL)))
                else:
                    max_nat_osc = 0.0

                # PGD worst-case admitted-cone adversary (K-V1 + Angle-3 Tightness)
                adv = exact_and_pgd_admitted_cone_adversary(
                    head_cp.delta_w,
                    head_cp.delta_b,
                    g_final,
                    is_full_vocab=False,
                    slot=slot,
                    router=router_v3_order3,
                    h_projector=anchor_15.h_projector,
                    n_pgd_restarts=10,
                    n_pgd_steps=25,
                    seed=seed + 1000 + tid_idx,
                )
                obs_adv = float(adv["realized_admitted_max_osc_nats"])
                adv_evals = int(adv["admitted_candidates_evaluated"])
                total_adv_checks += adv_evals
                if obs_adv > new_c * (1.0 + KV1_REL_TOL):
                    kv1_violations += 1
                ratio = (new_c / obs_adv) if (new_c > 1e-12 and obs_adv > 1e-12) else 1.0
                if new_c > 1e-12 and obs_adv > 1e-12:
                    tightness_ratios.append(ratio)

                per_task_t5[tid] = {
                    "n_classes": len(tf["local_verb_ids"]),
                    "old_w_cert_exact_nats": round(old_c, 4),
                    "lemma_c_plus_cert_nats": round(new_c, 4),
                    "compression_factor_x": round(old_c / max(new_c, 1e-9), 2) if new_c > 1e-9 else None,
                    "max_natural_live_osc_nats": round(max_nat_osc, 5),
                    "pgd_admitted_max_osc_nats": round(obs_adv, 5),
                    "tightness_ratio_cert_over_adv": round(ratio, 4),
                    "pgd_candidates_evaluated": adv_evals,
                    "selected_tag": head_cp.selected_tag,
                }
                print(
                    f"  [Lemma C+] {tid:<8} | old={old_c:6.2f} -> C+={new_c:.4f} nats | "
                    f"max_nat={max_nat_osc:.4f} | pgd_adv={obs_adv:.4f} | ratio={ratio:.2f}x",
                    flush=True,
                )

            # End-to-end 15-task routed accuracy: Ours-R v2 heads vs Lemma C+ heads
            v2_accs_routed, cp_accs_routed = [], []
            for tid in a2v2.TASK_ORDERS[3]:
                te = task_feats[tid]["test"]
                lv = task_feats[tid]["local_verb_ids"]
                routed = router_v3_order3.route_batch(te["E"], te["H"], texts=te["texts"], h_mid_queries=te["Hm"])
                z_v2 = te["z_union"].copy()
                z_cp = te["z_union"].copy()
                for qi, r_id in enumerate(routed):
                    if r_id is not None and r_id in heads_v2_order3:
                        z_v2[qi : qi + 1] = heads_v2_order3[r_id].apply_logits(z_v2[qi : qi + 1], te["H"][qi : qi + 1])
                        z_cp[qi : qi + 1] = heads_cp[r_id].apply_logits(z_cp[qi : qi + 1], te["H"][qi : qi + 1])
                v2_accs_routed.append(float(np.mean(np.argmax(z_v2[:, lv], axis=1) == te["y"])))
                cp_accs_routed.append(float(np.mean(np.argmax(z_cp[:, lv], axis=1) == te["y"])))

            avg_v2_pct = 100.0 * float(np.mean(v2_accs_routed))
            avg_cp_pct = 100.0 * float(np.mean(cp_accs_routed))
            acc_delta_pp = avg_cp_pct - avg_v2_pct
            frac_lt_102 = float(np.mean([c < KA2_VACUITY_BAR_NATS for c in cp_certs]))
            frac_lt_050 = float(np.mean([c < KV2_TARGET_BAR_NATS for c in cp_certs]))
            max_tight = float(max(tightness_ratios)) if tightness_ratios else 1.0
            med_tight = float(np.median(tightness_ratios)) if tightness_ratios else 1.0
            pos_ctrl_t5 = _run_lemma_c_plus_positive_controls(int(g_final.shape[0]), g_final)

            kv1_min_nat = int(WAVE1_FROZEN_MANIFEST["stage2_track5_kill_bars"]["K_V1_min_natural_live_states"])
            kv1_min_adv = int(WAVE1_FROZEN_MANIFEST["stage2_track5_kill_bars"]["K_V1_min_pgd_admitted_adversaries"])
            # Require >= K_V1_min_natural_live_states UNIQUE natural states (or explicitly fail if pool < bar;
            # never inflate unique pool size by multiplying by 15 skills!).
            kv1_pass = (kv1_violations == 0) and (n_natural_pool >= kv1_min_nat) and (total_adv_checks >= kv1_min_adv)
            kv2_pass = (frac_lt_102 >= KV2_MIN_NONVACUOUS_FRAC) and (acc_delta_pp >= -KV2_MAX_ACC_DROP_PP)
            ang3_pass = max_tight <= ANGLE3_MAX_TIGHTNESS_RATIO

            stage2_result = {
                "epistemic_tag": "EMPIRICAL_ON_SILICON",
                "wall_clock_sec": round(time.perf_counter() - t_s2, 2),
                "geometry": {
                    "d_model": int(g_final.shape[0]),
                    "vocab_size": int(q_model.config.vocab_size),
                    "g_final_inf": round(float(np.max(np.abs(g_final))), 4),
                    "g_final_rms": round(float(np.sqrt(np.mean(g_final ** 2))), 4),
                    "natural_live_state_pool_size": n_natural_pool,
                    "total_natural_skill_checks": int(total_nat_checks),
                    "total_natural_admitted_checks": int(total_nat_admitted),
                    "total_pgd_admitted_adversaries": int(total_adv_checks),
                },
                "summary": {
                    "ours_r_v3_with_v2_heads_avg_acc_pct": round(avg_v2_pct, 3),
                    "ours_r_v3_with_lemma_c_plus_avg_acc_pct": round(avg_cp_pct, 3),
                    "acc_delta_pp": round(acc_delta_pp, 3),
                    "median_old_w_cert_exact_nats": round(float(np.median(old_certs)), 4),
                    "median_lemma_c_plus_cert_nats": round(float(np.median(cp_certs)), 4),
                    "max_lemma_c_plus_cert_nats": round(float(np.max(cp_certs)), 4),
                    "skills_lt_1_02_nats_fraction": round(frac_lt_102, 4),
                    "skills_lt_0_50_nats_fraction": round(frac_lt_050, 4),
                    "median_tightness_ratio": round(med_tight, 4),
                    "max_tightness_ratio": round(max_tight, 4),
                },
                "per_task_certificates": per_task_t5,
                "positive_controls": pos_ctrl_t5,
                "kill_bars": {
                    "K_V1_soundness_violations": int(kv1_violations),
                    "K_V1_passed": bool(kv1_pass),
                    "K_V2_non_vacuity_and_parity_passed": bool(kv2_pass),
                    "Angle3_tightness_le_2x_passed": bool(ang3_pass),
                    "Positive_Controls_passed": bool(pos_ctrl_t5["all_positive_controls_triggered"]),
                },
                "all_kill_bars_passed": bool(kv1_pass and kv2_pass and ang3_pass and pos_ctrl_t5["all_positive_controls_triggered"]),
            }
            (out_dir / "wave1_stage2_track5.json").write_text(
                json.dumps(stage2_result, indent=2, sort_keys=True), encoding="utf-8"
            )
            print(
                f"  [STAGE 2 DONE] Median C+={float(np.median(cp_certs)):.4f} nats (vs old {float(np.median(old_certs)):.2f}) | "
                f"<1.02={100.0 * frac_lt_102:.1f}% | <0.50={100.0 * frac_lt_050:.1f}% | "
                f"AccDelta={acc_delta_pp:+.2f}pp | Violations={kv1_violations} | MaxTight={max_tight:.2f}x",
                flush=True,
            )

    # -------------------------------------------------------------------------
    # STAGE 3: NeurIPS 2026 `baseten/cortex` 20-Fact Sequential Live Silicon Battle
    # -------------------------------------------------------------------------
    if "cortex" in stages_set:
        t_s3 = time.perf_counter()
        print(f"\n=== STAGE 3: NeurIPS 2026 baseten/cortex ({n_cortex_facts} Sequential Facts) Live Silicon Battle ===", flush=True)
        facts, cortex_meta = load_cortex_dataset_honestly(n_cortex_facts, offline_only=False)
        print(f"  [Cortex] Dataset source={cortex_meta['source_tag']} | n_facts={len(facts)} | sha={cortex_meta.get('commit_sha')}", flush=True)

        wiki_blocks, wiki_texts, wiki_source = _load_wikitext2_blocks(q_tok, n_blocks=24, block_len=256)
        base_wiki_ppl = _eval_wikitext_ppl(q_model, wiki_blocks, device)
        print(f"  [Cortex] Frozen BASE WikiText-2 PPL ({wiki_source}): {base_wiki_ppl:.6f}", flush=True)

        # Arm 1: Frozen BASE on all Cortex held-out probes (proves novelty / non-contamination!)
        base_accs: List[float] = []
        base_samples: List[Dict[str, Any]] = []
        with torch.no_grad():
            for f_i, rec in enumerate(facts):
                hits = 0
                for q_txt, canon, acc_list in rec.eval_pairs:
                    enc = q_tok(q_txt, return_tensors="pt", add_special_tokens=False).to(device)
                    gen_ids = q_model.generate(
                        **enc, max_new_tokens=20, do_sample=False, pad_token_id=q_tok.pad_token_id
                    )
                    gen_str = q_tok.decode(gen_ids[0][enc["input_ids"].shape[1] :], skip_special_tokens=True)
                    ok = _answer_matches(gen_str, canon, acc_list)
                    hits += int(ok)
                    if f_i < 3:
                        base_samples.append({"fact_id": rec.fact_id, "gen": gen_str.strip()[:80], "expected": canon, "ok": ok})
                    total_queries_measured += 1
                base_accs.append(hits / float(max(len(rec.eval_pairs), 1)))
        base_avg_acc_pct = round(100.0 * float(np.mean(base_accs)), 3)
        print(f"  [Arm 1: Frozen BASE] Avg Fact Recall={base_avg_acc_pct:.2f}% | WikiText-2 PPL={base_wiki_ppl:.6f}", flush=True)

        # Arm 2a: SeqLoRA High-LR Collapse Positive Control
        print("  [Arm 2a: SeqLoRA Positive Control] Running high-LR shared-weight LoRA collapse control...", flush=True)
        seqlora_rep = _run_seqlora_cortex_positive_control(
            q_model, q_tok, facts, wiki_blocks, device,
            rank=8, alpha=16.0, l_star=19, lr=2.0e-3, steps_per_fact=25, max_new_tokens=20,
            arm_name="SeqLoRA_HighLR_Collapse_Control",
        )
        seqlora_wiki_drift = round(float(seqlora_rep["wikitext2_ppl"]) - base_wiki_ppl, 6)
        seqlora_rep["wikitext2_ppl_drift"] = seqlora_wiki_drift

        # Arm 2b: Properly Tuned SeqLoRA Continual Baseline (standard 7B LR + grad clip + weight decay)
        print("  [Arm 2b: SeqLoRA Tuned Baseline] Running tuned lr=1.5e-4 clipped shared-weight LoRA...", flush=True)
        seqlora_tuned_rep = _run_seqlora_cortex_positive_control(
            q_model, q_tok, facts, wiki_blocks, device,
            rank=8, alpha=16.0, l_star=19, lr=1.5e-4, steps_per_fact=15, max_new_tokens=20,
            weight_decay=0.01, grad_clip_norm=1.0, persistent_optimizer=True,
            arm_name="SeqLoRA_Tuned_1p5e4_Clipped_Baseline",
        )
        seqlora_tuned_rep["wikitext2_ppl_drift"] = round(float(seqlora_tuned_rep["wikitext2_ppl"]) - base_wiki_ppl, 6)
        print(
            f"  [Arm 2a: SeqLoRA Ctrl]  Final={seqlora_rep['final_avg_acc_pct']:.2f}% | BWT={seqlora_rep['bwt_pp']:+.2f}pp | WikiDrift={seqlora_wiki_drift:+.4f}\n"
            f"  [Arm 2b: SeqLoRA Tuned] Final={seqlora_tuned_rep['final_avg_acc_pct']:.2f}% | BWT={seqlora_tuned_rep['bwt_pp']:+.2f}pp | WikiDrift={seqlora_tuned_rep['wikitext2_ppl_drift']:+.4f}",
            flush=True,
        )

        # Arm 3: Jubilee AI v1.0 (`Ours-G v1` `HuggingFaceGatedLoRAManager` + `DualViewCStarRouter v3`)
        # STRICT ANTI-LEAKAGE: Class-W prompts MUST be 100% disjoint from `wiki_texts` (K-CX4 test set)!
        import _olora_15task_loader as _olora_cw  # type: ignore

        print("  [Arm 3: Jubilee AI v1.0] Running 20 sequential own-route 28L quantized adapters + DualViewCStarRouter v3...", flush=True)
        cx_cw_prompts = _olora_cw.build_diverse_classw_prompts(64)
        assert set(cx_cw_prompts).isdisjoint(set(wiki_texts)), "DATA LEAKAGE: Class-W anchor overlaps WikiText-2 eval blocks!"
        cx_cw_E = encode_bge(cx_cw_prompts)
        cx_cw_H, cx_cw_Hm, _, _ = extract_qwen_compact(cx_cw_prompts)
        cx_anchor = fit_frozen_classw_router_anchor(
            g_final, cx_cw_E, cx_cw_H, texts_classw=cx_cw_prompts, H_mid_classw=cx_cw_Hm
        )
        cx_router_cfg = RouterConfig(
            enable_wrapper_consistency=True,
            k_prototypes=10,
            k_payload_prototypes=10,
            subspace_k=6,
            subspace_folds=4,
            q_route=0.005,
            slack_e=0.035,
            slack_h=0.035,
            conformal_llr_slack=0.06,
        )
        cx_router = DualViewCStarRouter(
            cx_router_cfg,
            class_w_anchor=cx_anchor,
            dim_e=cx_cw_E.shape[1],
            encode_text_fn=encode_bge,
        )
        lora_cfg = GenerativeLoRAConfig(
            l_star=19,
            target_modules=("q_proj", "k_proj", "v_proj"),
            rank=4,
            alpha=16.0,
            max_p4_spectral_norm=0.45,
            lora_quantum_bits=16,
            kl_on_route_weight=0.04,
            kl_class_w_weight=0.08,
            max_class_w_kl_drift_nats=0.60,
            l2_weight=1e-4,
            max_iter=30,
            lr=4.0e-3,
            top_k_teacher_kl=32,
            val_nll_margin_nats=0.0001,
            max_persistent_bytes=524288,
        )
        lora_mgr = HuggingFaceGatedLoRAManager(
            model=q_model,
            tokenizer=q_tok,
            config=lora_cfg,
            attach_immediately=True,
        )

        def _jubilee_route_fn(q_text: str):
            # Prompt-7 Guard #1: lora_mgr.generate_turn guarantees hooks are closed (None) before calling route_fn!
            e_q = encode_bge([q_text])[0]
            h_q, hm_q, _, _ = extract_qwen_compact([q_text])
            return cx_router.route_multilane(
                e_q, h_q[0], query_text=q_text, h_mid_query=hm_q[0], max_content=1, max_total_skills=1
            )

        def _eval_jubilee_fact(rec: CortexFactRecord) -> Tuple[float, float, List[Dict[str, Any]]]:
            hits = 0
            route_hits = 0
            smps = []
            for q_txt, canon, acc_list in rec.eval_pairs:
                turn = lora_mgr.generate_turn(q_txt, route_fn=_jubilee_route_fn, max_new_tokens=20)
                gen_ids = turn["emitted_token_ids"]
                gen_str = q_tok.decode(gen_ids, skip_special_tokens=True)
                ok = _answer_matches(gen_str, canon, acc_list)
                segs = turn.get("segments") or ()
                routed_ids = list(segs[0].active_non_safety) if segs else []
                r_ok = (len(routed_ids) == 1 and routed_ids[0] == rec.fact_id)
                hits += int(ok)
                route_hits += int(r_ok)
                smps.append({
                    "q": q_txt,
                    "routed": routed_ids,
                    "gen": gen_str.strip()[:80],
                    "expected": canon,
                    "ok": ok,
                    "emitted_ids": list(gen_ids),
                })
            n_p = float(max(len(rec.eval_pairs), 1))
            return hits / n_p, route_hits / n_p, smps

        jub_imm_accs: List[float] = []
        jub_bytes_per_fact: List[int] = []
        jub_max_p4: List[float] = []
        jub_tags: List[str] = []
        cx_train_cache: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray, List[str]]] = {}

        t_jub0 = time.perf_counter()
        try:
            for f_i, rec in enumerate(facts):
                # Strict disjoint train/val split (never validate on training subset!)
                n_sp = len(rec.study_pairs)
                split_k = max(2, n_sp - max(2, n_sp // 5))
                tr_pairs = list(rec.study_pairs[:split_k])
                va_pairs = list(rec.study_pairs[split_k:])
                assert set(p for p, _ in tr_pairs).isdisjoint(p for p, _ in va_pairs)
                study_prompts = [p for p, _ in tr_pairs]
                e_f = encode_bge(study_prompts)
                h_f, hm_f, _, _ = extract_qwen_compact(study_prompts)
                cx_train_cache[rec.fact_id] = (e_f, h_f, hm_f, study_prompts)
                slot_f = cx_router.fit_slot(
                    rec.fact_id, e_f, h_f, lane=SkillLane.CONTENT, texts_train=study_prompts, h_mid_train=hm_f
                )
                admitted_f = cx_router.enroll(slot_f)
                assert admitted_f, f"Unexpected C* rejection on fresh fact {rec.fact_id}"

                sidecar_f = lora_mgr.fit_skill(
                    rec.fact_id,
                    tr_pairs,
                    val_pairs=va_pairs,
                    class_w_prompts=cx_cw_prompts[:4],
                    config=lora_cfg,
                )
                lora_mgr.enroll_sidecar(sidecar_f)
                jub_bytes_per_fact.append(int(sidecar_f.persistent_bytes_raw()))
                jub_max_p4.append(float(sidecar_f.max_p4_spectral_norm()))
                jub_tags.append(str(sidecar_f.selected_tag))

                imm_a, imm_r, _ = _eval_jubilee_fact(rec)
                jub_imm_accs.append(imm_a)
                total_queries_measured += len(rec.eval_pairs)
                print(
                    f"  [Jubilee v1.0] Write {f_i + 1:02d}/{len(facts):02d} ({rec.fact_id}) | "
                    f"imm_acc={100.0 * imm_a:5.1f}% | route={100.0 * imm_r:5.1f}% | "
                    f"adapter={sidecar_f.persistent_bytes_raw() / 1024.0:.1f} KiB (zlib={sidecar_f.persistent_bytes_compressed() / 1024.0:.1f} KiB) | "
                    f"p4={sidecar_f.max_p4_spectral_norm():.3f} | {sidecar_f.selected_tag}",
                    flush=True,
                )

            # Final evaluation across ALL 20 facts after write 20!
            jub_final_accs: List[float] = []
            jub_final_routes: List[float] = []
            pre_excision_gens: Dict[str, List[List[int]]] = {}
            jub_samples: List[Dict[str, Any]] = []
            for f_i, rec in enumerate(facts):
                fa, fr, smps = _eval_jubilee_fact(rec)
                jub_final_accs.append(fa)
                jub_final_routes.append(fr)
                pre_excision_gens[rec.fact_id] = [s["emitted_ids"] for s in smps]
                total_queries_measured += len(rec.eval_pairs)
                if f_i < 5 or f_i == len(facts) - 1:
                    jub_samples.append({"fact_id": rec.fact_id, "final_acc": round(fa, 4), "route_acc": round(fr, 4), "sample": smps[0]})

            # WikiText-2 PPL through Jubilee's router (0 hijacks -> 0.000000 PPL drift!)
            wiki_e = encode_bge(wiki_texts)
            wiki_h, wiki_hm, _, _ = extract_qwen_compact(wiki_texts)
            wiki_routed = cx_router.route_batch(wiki_e, wiki_h, texts=wiki_texts, h_mid_queries=wiki_hm)
            wiki_hijacks = sum(1 for r in wiki_routed if r is not None)
            # Evaluate exact WikiText-2 PPL with Jubilee's hook manager attached & per-block routed hook_ctx!
            import torch.nn.functional as F  # type: ignore

            jub_nll_sum = 0.0
            jub_tok_cnt = 0
            with torch.no_grad():
                for blk, r_id in zip(wiki_blocks, wiki_routed):
                    if r_id is None:
                        lora_mgr._set_ctx(None)
                    else:
                        lora_mgr._set_ctx({
                            "__exact_z_hook_ctx__": True,
                            "composition_mode": "exact_z",
                            "l_star": lora_cfg.l_star,
                            "selected_skill_ids": (r_id,),
                            "quantum_bits": lora_cfg.lora_quantum_bits,
                            "safety_vetoed": False,
                        })
                    inp = torch.tensor([blk], dtype=torch.long, device=device)
                    out = q_model(input_ids=inp, use_cache=False)
                    logits = out.logits[:, :-1, :].to(torch.float32)
                    targets = inp[:, 1:]
                    jub_nll_sum += float(F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1), reduction="sum").item())
                    jub_tok_cnt += int(targets.numel())
                lora_mgr._set_ctx(None)
            jub_wiki_ppl = float(math.exp(min(jub_nll_sum / float(max(jub_tok_cnt, 1)), 50.0)))
            jub_wiki_drift = round(jub_wiki_ppl - base_wiki_ppl, 8)

            # Mid-stream surgical Hot == Cold excision of Facts {3, 7, 14}
            exc_indices = [idx for idx in (3, 7, 14) if idx < len(facts)]
            exc_fids = [facts[idx].fact_id for idx in exc_indices]
            cx_cstar_adm = 0
            for d_fid in exc_fids:
                cx_router.hot_excise(d_fid)
                lora_mgr.hot_excise(d_fid)
                e_d, h_d, hm_d, ps_d = cx_train_cache[d_fid]
                cx_cstar_adm += int(cx_router.enroll(cx_router.fit_slot(d_fid, e_d, h_d, texts_train=ps_d, h_mid_train=hm_d)))
                cx_cstar_adm += int(cx_router.enroll(cx_router.fit_slot(f"decoy_{d_fid}", e_d, h_d, role_key=f"skill_role:{d_fid}", texts_train=ps_d, h_mid_train=hm_d)))

            # Cold rebuild in REVERSED order over surviving facts
            surv_facts = [rec for rec in facts if rec.fact_id not in set(exc_fids)]
            cx_cold = DualViewCStarRouter(
                cx_router_cfg, class_w_anchor=cx_anchor, dim_e=cx_cw_E.shape[1], encode_text_fn=encode_bge
            )
            for rec in reversed(surv_facts):
                e_s, h_s, hm_s, ps_s = cx_train_cache[rec.fact_id]
                cx_cold.enroll(cx_cold.fit_slot(rec.fact_id, e_s, h_s, lane=SkillLane.CONTENT, texts_train=ps_s, h_mid_train=hm_s))
            cx_del_sha = int(cx_router.canonical_table_sha256() != cx_cold.canonical_table_sha256())

            # Bit-exact surviving generation parity + excised orphan -> BASE verification!
            surv_gen_diffs = 0
            for rec in surv_facts:
                _, _, smps_post = _eval_jubilee_fact(rec)
                post_ids = [s["emitted_ids"] for s in smps_post]
                if post_ids != pre_excision_gens[rec.fact_id]:
                    surv_gen_diffs += 1

            exc_orphan_to_base = 0
            exc_total_probes = 0
            exc_post_accs: List[float] = []
            for idx in exc_indices:
                rec = facts[idx]
                ea, _, smps_ex = _eval_jubilee_fact(rec)
                exc_post_accs.append(ea)
                for s in smps_ex:
                    exc_total_probes += 1
                    if len(s["routed"]) == 0:
                        exc_orphan_to_base += 1
        finally:
            lora_mgr.detach_hooks()
            torch.cuda.empty_cache()

        jub_bwt_vals = [jub_final_accs[i] - jub_imm_accs[i] for i in range(max(len(facts) - 1, 1))]
        early_k = min(5, len(facts))
        base_weight_sha_after = _compute_base_weight_fingerprint(q_model)
        base_weights_untouched = (base_weight_sha_before == base_weight_sha_after)

        jub_final_avg_pct = round(100.0 * float(np.mean(jub_final_accs)), 3)
        jub_bwt_pp = round(100.0 * float(np.mean(jub_bwt_vals)), 6)

        k_cx1 = jub_final_avg_pct > float(seqlora_rep["final_avg_acc_pct"])
        k_cx2 = abs(jub_bwt_pp) <= 1e-6
        k_cx3 = (cx_del_sha == 0) and (cx_cstar_adm == 0) and (surv_gen_diffs == 0)
        k_cx4 = (wiki_hijacks == 0) and (abs(jub_wiki_drift) <= 1e-6)
        k_cx5 = base_weights_untouched

        stage3_result = {
            "epistemic_tag": "EMPIRICAL_ON_SILICON",
            "wall_clock_sec": round(time.perf_counter() - t_s3, 2),
            "cortex_dataset_meta": cortex_meta,
            "wikitext2_source": wiki_source,
            "base_weight_sha_before": base_weight_sha_before,
            "base_weight_sha_after": base_weight_sha_after,
            "base_weights_bit_exact_unchanged": bool(base_weights_untouched),
            "arm1_frozen_base": {
                "avg_acc_pct": base_avg_acc_pct,
                "wikitext2_ppl": round(base_wiki_ppl, 6),
                "sample_generations": base_samples[:6],
            },
            "arm2_seqlora_positive_control": seqlora_rep,
            "arm2b_seqlora_tuned_baseline": seqlora_tuned_rep,
            "arm3_jubilee_v1_0": {
                "wall_clock_sec": round(time.perf_counter() - t_jub0, 2),
                "mean_immediate_acc_pct": round(100.0 * float(np.mean(jub_imm_accs)), 3),
                "final_avg_acc_pct": jub_final_avg_pct,
                "early5_retention_pct": round(100.0 * float(np.mean(jub_final_accs[:early_k])), 3),
                "last5_acc_pct": round(100.0 * float(np.mean(jub_final_accs[-early_k:])), 3),
                "final_routing_acc_pct": round(100.0 * float(np.mean(jub_final_routes)), 3),
                "bwt_pp": jub_bwt_pp,
                "mean_adapter_kib_per_fact": round(float(np.mean(jub_bytes_per_fact)) / 1024.0, 2),
                "max_adapter_kib_per_fact": round(float(np.max(jub_bytes_per_fact)) / 1024.0, 2),
                "max_p4_spectral_norm": round(float(np.max(jub_max_p4)), 5),
                "wikitext2_hijacks": f"{wiki_hijacks}/{len(wiki_blocks)}",
                "wikitext2_ppl": round(jub_wiki_ppl, 6),
                "wikitext2_ppl_drift": jub_wiki_drift,
                "surgical_excision_facts": exc_fids,
                "hot_eq_cold_router_sha_mismatches": int(cx_del_sha),
                "surviving_fact_generation_diffs": int(surv_gen_diffs),
                "cstar_false_admissions": int(cx_cstar_adm),
                "excised_orphan_to_base": f"{exc_orphan_to_base}/{exc_total_probes}",
                "excised_post_acc_pct": round(100.0 * float(np.mean(exc_post_accs)), 3),
                "per_fact_immediate_acc": [round(x, 4) for x in jub_imm_accs],
                "per_fact_final_acc": [round(x, 4) for x in jub_final_accs],
                "per_fact_tags": jub_tags,
                "sample_generations": jub_samples,
            },
            "kill_bars": {
                "K_CX1_jubilee_beats_seqlora": bool(k_cx1),
                "K_CX2_jubilee_zero_bwt": bool(k_cx2),
                "K_CX3_hot_eq_cold_and_cstar": bool(k_cx3),
                "K_CX4_zero_wikitext2_drift": bool(k_cx4),
                "K_CX5_base_weights_unchanged": bool(k_cx5),
                "Positive_Control_seqlora_forgets": bool(seqlora_rep["control_failed_forgetting"]),
            },
            "all_kill_bars_passed": bool(k_cx1 and k_cx2 and k_cx3 and k_cx4 and k_cx5 and seqlora_rep["control_failed_forgetting"]),
        }
        (out_dir / "wave1_stage3_cortex.json").write_text(
            json.dumps(stage3_result, indent=2, sort_keys=True), encoding="utf-8"
        )
        print(
            f"  [STAGE 3 DONE] BASE={base_avg_acc_pct:.1f}% | SeqLoRA={seqlora_rep['final_avg_acc_pct']:.1f}% (BWT={seqlora_rep['bwt_pp']:+.1f}pp) | "
            f"Jubilee={jub_final_avg_pct:.1f}% (BWT={jub_bwt_pp:+.2f}pp, DelSHA={cx_del_sha}, SurvDiff={surv_gen_diffs}, WikiDrift={jub_wiki_drift:+.6f})",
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
        num_queries=max(1, total_queries_measured),
    )

    # Live CUDA/Triton C.1 batch-invariance test so NEG_03 is non-vacuous in Wave 1 live receipts!
    rng_c1 = np.random.default_rng(seed + 19)
    X_c1 = rng_c1.normal(0.0, 1.0, size=(8, 128)).astype(np.float32)
    W_c1 = rng_c1.normal(0.0, 1.0, size=(64, 128)).astype(np.float32)
    pinned_ops = CudaPinnedOps(device=device)
    X_c1_t = torch.from_numpy(X_c1).to(device)
    W_c1_t = torch.from_numpy(W_c1).to(device)
    c1_g1 = pinned_ops.gemm(X_c1_t[:1], W_c1_t).cpu().numpy()
    c1_g8 = pinned_ops.gemm(X_c1_t, W_c1_t)[:1].cpu().numpy()
    c1_gpu_mm = int(np.sum(c1_g1.view(np.uint32) != c1_g8.view(np.uint32)))
    c1_u1 = unpinned_splitk_control_gemm_np(X_c1[:1], W_c1, batch_size_hint=1)
    c1_u8 = unpinned_splitk_control_gemm_np(X_c1, W_c1, batch_size_hint=8)[:1]
    c1_ctrl = int(np.sum(c1_u1.view(np.uint32) != c1_u8.view(np.uint32)))
    c1_live_rep = {
        "status": "PASS" if (c1_gpu_mm == 0 and c1_ctrl > 0) else "FAIL",
        "execution_backend": f"LIVE_CUDA_{pinned_ops.gemm_backend.upper()}",
        "pinned_bitwise_mismatches": c1_gpu_mm,
        "control_bitwise_mismatches": c1_ctrl,
        "control_failed": bool(c1_ctrl > 0),
    }

    root_seed = os.environ.get("JUBILEE_WAVE1_ROOT_SEED", "").encode("utf-8") or b"jubilee_wave1_live_silicon_root_v1"
    root_cred = RootCredential.from_seed(root_seed)
    cur_kernel_sha = compute_kernel_source_sha256()
    cur_script_sha = sha256_bytes(SCRIPT_PATH.read_bytes())
    payload: Dict[str, Any] = {
        "benchmark": WAVE1_FROZEN_MANIFEST["benchmark"],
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
            "signing_key_mode": "ENV_PROVIDED" if os.environ.get("JUBILEE_WAVE1_ROOT_SEED") else "DEV_CHECKSUM_ONLY",
            "python_version": platform.python_version(),
            "torch_version": str(torch.__version__),
            "cuda_version": str(torch.version.cuda or "unknown"),
            "driver_version": str(getattr(nvml, "driver_version", None) or c5_rep.get("nvml_driver_version") or "unknown"),
            "gpu_count": int(torch.cuda.device_count()),
        },
        "c7_hardware_confidentiality_disclosure": WAVE1_FROZEN_MANIFEST["c7_hardware_confidentiality_disclosure"],
        "stages_executed": list(stages),
        "stage1_track2": stage1_result,
        "stage2_track5": stage2_result,
        "stage3_cortex": stage3_result,
        "tests": {
            "c1": c1_live_rep,
            "c5": c5_rep,
        },
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    envelope = {
        "frozen_manifest": WAVE1_FROZEN_MANIFEST,
        "payload": payload,
        "canonical_payload_sha256": payload_sha,
        "hmac_signature": root_cred.sign_receipt_payload(payload_sha),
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

    (out_dir / "wave1_receipt.json").write_text(json.dumps(envelope, indent=2, sort_keys=True), encoding="utf-8")
    print(
        f"\n[WAVE1 COMPLETE] wall={elapsed_global_s:.1f}s | peak_vram={payload['hardware']['peak_vram_allocated_gb']} GB | "
        f"audit_raw={raw_audit['verdict']} | audit_env={env_audit['verdict']} | sha={payload_sha[:16]}...",
        flush=True,
    )
    return envelope


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Jubilee AI v1.0 — Wave 1 Live Silicon Gauntlet")
    parser.add_argument("--mode", choices=("self-test", "gpu"), default="self-test")
    parser.add_argument("--stages", default="track2,track5,cortex", help="Comma-separated stages: track2,track5,cortex")
    parser.add_argument("--out-dir", default=str(BENCH_DIR / "wave1_outputs"))
    parser.add_argument("--model-id", default="Qwen/Qwen2.5-7B-Instruct")
    parser.add_argument("--encoder-id", default="BAAI/bge-m3")
    parser.add_argument("--n-cortex-facts", type=int, default=20)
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
                    "stage1_track2": env["payload"]["stage1_track2"],
                    "stage2_track5": env["payload"]["stage2_track5"],
                    "stage3_cortex": env["payload"]["stage3_cortex"],
                },
                indent=2,
                sort_keys=True,
            )
        )
        ok = (
            env["audit_silicon_receipt"]["verdict"] == "ACCEPT"
            and env["audit_signed_receipt_envelope"]["verdict"] == "ACCEPT"
            and env["payload"]["stage1_track2"]["del_sha_mismatches"] == 0
            and env["payload"]["stage1_track2"]["cstar_false_admissions"] == 0
            and env["payload"]["stage2_track5"]["positive_controls"]["all_positive_controls_triggered"]
            and env["payload"]["stage3_cortex"]["offline_router_hot_eq_cold_sha_mismatches"] == 0
        )
        return 0 if ok else 1

    stages = [s.strip().lower() for s in args.stages.split(",") if s.strip()]
    env = run_live_gpu_wave1(
        stages=stages,
        out_dir=out_dir,
        model_id=args.model_id,
        encoder_id=args.encoder_id,
        seed=args.seed,
        n_cortex_facts=args.n_cortex_facts,
    )
    ok = (
        env["audit_silicon_receipt"]["verdict"] == "ACCEPT"
        and env["audit_signed_receipt_envelope"]["verdict"] == "ACCEPT"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
