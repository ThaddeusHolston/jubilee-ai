"""run_v10_2_a100_torture_proof_modal.py — Decisive Public-Data Modal A100 Torture Proof
for `jubilee-ai v10.2.0` + `jubilee-git v0.2.0` (Strictly Public Apache-2.0).

Closes every `[UNMEASURED]` GPU / real-model gate from the v10.2 Hostile Cross-Dreamer Audit
on real NVIDIA A100-40GB with frozen `BAAI/bge-m3` (`d=1024`) + `Qwen/Qwen2.5-7B-Instruct` (`7.62B`)
and real public UKP BEIR SciFact (`5,183` PubMed abstracts, `300` human-labeled test queries):

  ACT 1 — ARGUS (`D04`) + `D07` Exact BLAS Cross-Hardware `0-ULP` Determinism & Certified Gated Pruning:
          Real `BAAI/bge-m3` (`d=1024`) BEIR SciFact (`5,183` docs, `300` queries). Compares CPU `int64`,
          CPU `dgemv_f64`, A100 CUDA `float64`, and demonstrates the NVIDIA `TF32` hazard on `Q7` `binary32`
          SGEMV (`allow_tf32=True` corrupts vs `allow_tf32=False` exact `0` mismatches!). Verifies
          certified interval-bounded `gated=True` pruning (`0` mismatches vs full-Q30 brute force).

  ACT 2 — `100,000`-Doc Scale + `20,000`-Doc Live GDPR Deletion Storm (`FixedAnchorChordIndex` vs `FAISS HNSW`):
          Measures real `CHORD` competitive population `H`, exact pruning (`exact=True`), `Hot == Cold`
          Fixed-Anchor ANN (`exact=False, n_probe=16/32`), exact `Q15`/`Q7` BLAS latency, `20k` live GDPR
          excision, `Sticky C*` (`20,000/20,000` blocked), and `FAISS IndexHNSWFlat` soft-delete churn.

  ACT 3 — `SPLICE` (`D05`) x `PORTICO` (`D06`) `~1.1 KiB` Dual-Tree Cryptographic Deletion Receipts at `100k`:
          Executes `20,000` live deletions on a `100,000`-leaf `SPLICE` live tree + growing `dead` tombstone
          tree, emits & offline-verifies Ed25519-signed dual-tree receipts (`live_root` + `dead_root`),
          verifies tamper rejection, and benchmarks `PorticoCell` Byzantine `M=7/T=4/B=1` quorum.

  ACT 4 — `D03 RBA` Deadlock-Free Multi-Token P-Lane: Live CUDA (`d03_cuda.cu`) vs. CPU Bit-Exact Match:
          Compiles `csrc/d03_cuda.cu` on A100 (via `nvcc`), executes `64` concurrent policies (safety vetoes,
          mandatory clauses, grammar intersection deadlock tests, context-conditional multi-token prefixes)
          over live `Qwen2.5-7B-Instruct` logits (`V=152,064`), verifying `0` CPU-vs-CUDA mismatches!

  ACT 5 — `D02 GhostRank` 6-Permutation Value-Blind Reader on Live `Qwen2.5-7B` + Real `BAAI/bge-m3`:
          Tests lock-free snapshot `GhostRank.answer()` on `200`-fact tenant cell (`100` retain incl. strict
          zero-overlap paraphrases, `50` excised prose queries, `50` never-enrolled same-domain prose OOD),
          measuring exact retain recall, zero-overlap recall, excised/OOD false-accept rate, and `0` literal
          deleted-value leakage vs standard `BGE-M3` RAG baselines.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import secrets
import sys
from typing import Any, Dict, List, Tuple

BENCH_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent.parent
ENGINE_SRC = REPO_ROOT / "src"

# Use CUDA devel image so real `nvcc` is present to compile and execute `csrc/d03_cuda.cu` on A100!
DEVEL_IMAGE = "pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel"


def _remote_run_v10_2_torture_proof() -> str:
    import ctypes
    import gc
    import hashlib as _hl
    import json as _json
    import math as _math
    import os
    import random as _rand
    import shutil as _shutil
    import subprocess as _sub
    import sys as _sys
    import time as _time
    import urllib.request
    import zipfile

    import faiss
    import numpy as np
    import torch
    import torch.nn.functional as F
    from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer

    _sys.path.insert(0, "/root")
    import jubilee_ai
    from jubilee_ai._ed25519 import ed25519_public_key, ed25519_sign, ed25519_verify
    from jubilee_ai.chord_index import FixedAnchorChordIndex, make_epoch0_poles, quantize_q15
    from jubilee_ai.ghost_rank import GhostRank, lattice as ghost_lattice
    from jubilee_ai.hybrid_memory import TwoWorldHybridMemory
    from jubilee_ai.integer_retrieval import (
        Q as ARGUS_Q,
        IntegerHybridMemory,
        dense36,
        encode as argus_encode,
        fuse as fuse_exact_rrf,
        gate36,
        q7_scan_sgemv_f32,
        q15_scan,
        q15_scan_dgemv_f64,
    )
    from jubilee_ai.portico_cell import Fact as PorticoFact, Policy as PorticoPolicy, PorticoCell, quantize as portico_quantize
    from jubilee_ai.sparse_rba import (
        RBAContext,
        RBAPolicy,
        RBARefuse,
        RBAState,
        SparseExactBank,
        rba_compile_flat_tables,
        rba_rne32,
        rba_select,
    )
    from jubilee_ai.splice_radix import (
        SPLICE_BLOCKED_VALUE,
        build_dual_tree_deletion_proof,
        splice_key,
        splice_patch,
        splice_prove,
        splice_root,
        splice_tip,
        splice_tree_config,
        splice_verify,
        verify_dual_tree_deletion_proof,
    )

    t_all = _time.perf_counter()
    device = torch.device("cuda")
    gpu_name = str(torch.cuda.get_device_name(0))
    print(
        f"=== JUBILEE v{jubilee_ai.__version__} A100 TORTURE PROOF ===\n"
        f"GPU: {gpu_name} | PyTorch {torch.__version__} | NumPy {np.__version__} | FAISS {faiss.__version__}",
        flush=True,
    )

    # ------------------------------------------------------------------
    # 0. Load Cached Public BEIR SciFact Corpus + Real BAAI/bge-m3 Encoder
    # ------------------------------------------------------------------
    cache_root = "/cache_qwen"
    scifact_dir = os.path.join(cache_root, "beir_scifact")
    os.makedirs(scifact_dir, exist_ok=True)
    zip_path = os.path.join(scifact_dir, "scifact.zip")
    if not os.path.exists(zip_path):
        print("[BEIR] Downloading UKP BEIR SciFact (scifact.zip)...", flush=True)
        urllib.request.urlretrieve(
            "https://public.ukp.informatik.tu-darmstadt.de/thakur/BEIR/datasets/scifact.zip",
            zip_path,
        )
    scifact_zip_sha = _hl.sha256(open(zip_path, "rb").read()).hexdigest()

    sci_docs: List[Tuple[str, str]] = []
    sci_queries_map: Dict[str, str] = {}
    sci_qrels: Dict[str, Dict[str, int]] = {}
    with zipfile.ZipFile(zip_path, "r") as zf:
        with zf.open("scifact/corpus.jsonl") as f:
            for line in f:
                row = _json.loads(line.decode("utf-8"))
                did = f"sci_{row['_id']}"
                txt = (row.get("title", "").strip() + ". " + row.get("text", "").strip()).strip()
                sci_docs.append((did, txt))
        with zf.open("scifact/queries.jsonl") as f:
            for line in f:
                row = _json.loads(line.decode("utf-8"))
                sci_queries_map[str(row["_id"])] = row["text"].strip()
        with zf.open("scifact/qrels/test.tsv") as f:
            hdr = True
            for raw in f:
                line = raw.decode("utf-8").strip()
                if hdr:
                    hdr = False
                    continue
                parts = line.split("\t")
                if len(parts) >= 3 and int(parts[2]) > 0:
                    sci_qrels.setdefault(parts[0], {})[f"sci_{parts[1]}"] = int(parts[2])

    sci_qids = sorted(q for q in sci_qrels if q in sci_queries_map)
    sci_queries = [(qid, sci_queries_map[qid]) for qid in sci_qids]
    print(f"[BEIR] Loaded {len(sci_docs)} SciFact docs & {len(sci_queries)} test queries.", flush=True)

    bge_cache = os.path.join(cache_root, "hf_bge_m3")
    os.makedirs(bge_cache, exist_ok=True)
    bge_name = "BAAI/bge-m3"
    print(f"[BGE-M3] Loading {bge_name}...", flush=True)
    bge_tok = AutoTokenizer.from_pretrained(bge_name, cache_dir=bge_cache)
    bge_mod = AutoModel.from_pretrained(bge_name, cache_dir=bge_cache, torch_dtype=torch.float16).to(device).eval()

    @torch.inference_mode()
    def encode_bge(texts: List[str], batch_size: int = 64, max_len: int = 256) -> np.ndarray:
        outs: List[np.ndarray] = []
        for s in range(0, len(texts), batch_size):
            batch = texts[s : s + batch_size]
            enc = bge_tok(batch, padding=True, truncation=True, max_length=max_len, return_tensors="pt").to(device)
            out = bge_mod(**enc).last_hidden_state[:, 0]
            out = F.normalize(out.float(), p=2, dim=-1)
            outs.append(out.cpu().numpy().astype(np.float32))
        return np.vstack(outs)

    t0 = _time.perf_counter()
    sci_doc_embs = encode_bge([t for _, t in sci_docs], batch_size=64, max_len=256)
    sci_q_embs = encode_bge([t for _, t in sci_queries], batch_size=64, max_len=128)
    bge_encode_s = round(_time.perf_counter() - t0, 2)
    dim = int(sci_doc_embs.shape[1])
    print(f"[BGE-M3] Encoded {len(sci_docs)} docs + {len(sci_queries)} queries (d={dim}) in {bge_encode_s}s.", flush=True)

    def eval_beir_ndcg_recall(ranked_by_qid: Dict[str, List[str]], k: int = 10) -> Dict[str, float]:
        ndcgs: List[float] = []
        recalls: List[float] = []
        for qid, rels in sci_qrels.items():
            if qid not in ranked_by_qid:
                continue
            hits = ranked_by_qid[qid][:k]
            dcg = 0.0
            got = 0
            for rank, did in enumerate(hits, 1):
                if did in rels:
                    dcg += float(rels[did]) / _math.log2(rank + 1.0)
                    got += 1
            ideal = sorted(rels.values(), reverse=True)[:k]
            idcg = sum(float(r) / _math.log2(i + 1.0) for i, r in enumerate(ideal, 1))
            ndcgs.append(dcg / idcg if idcg > 0 else 0.0)
            recalls.append(got / float(len(rels)))
        return {
            "ndcg_at_10": round(float(np.mean(ndcgs)), 6),
            "recall_at_10": round(float(np.mean(recalls)), 6),
        }

    # ==================================================================
    # ACT 1: ARGUS (D04) + D07 Exact BLAS Cross-Hardware 0-ULP + Gated Pruning
    # ==================================================================
    print("\n=== ACT 1: ARGUS (D04) + D07 EXACT BLAS CROSS-HARDWARE 0-ULP (BEIR SCIFACT BGE-M3 d=1024) ===", flush=True)
    t_enroll = _time.perf_counter()
    argus = IntegerHybridMemory(dim, dense_floor_q36=-ARGUS_Q, bm25_floor_q24=0)
    for (did, txt), emb in zip(sci_docs, sci_doc_embs):
        argus.enroll_fact(did, txt, embedding=emb, answer=did)
    argus_enroll_s = round(_time.perf_counter() - t_enroll, 2)

    # Pull canonical dense cache from ARGUS (exact Q15 int16 + cached float64 matrix)
    ids_canon, mat_i16, _mat_f64_cache, nh_arr, nl_arr, splits_canon = argus._dense_cache()
    q_splits = [argus_encode(qe, dim) for qe in sci_q_embs]

    # 1A. Cross-hardware 0-ULP verification: CPU int64 vs CPU binary64 DGEMV vs NVIDIA A100 CUDA FP64!
    mat_cuda_f64 = torch.from_numpy(mat_i16.astype(np.float64)).to(device)
    q_hi_all = np.stack([qs.hi for qs in q_splits])
    q_cuda_f64 = torch.from_numpy(q_hi_all.astype(np.float64)).to(device)
    gpu_dots_f64 = torch.round(mat_cuda_f64 @ q_cuda_f64.T).to(torch.int64).cpu().numpy()  # (5183, 300)

    cpu_int64_vs_dgemv_mismatches = 0
    cpu_vs_a100_fp64_mismatches = 0
    for qi, qs in enumerate(q_splits):
        d_i64 = q15_scan(mat_i16, qs.hi)
        d_f64 = q15_scan_dgemv_f64(mat_i16, qs.hi)
        cpu_int64_vs_dgemv_mismatches += int(np.count_nonzero(d_i64 != d_f64))
        cpu_vs_a100_fp64_mismatches += int(np.count_nonzero(d_i64 != gpu_dots_f64[:, qi]))

    # 1B. Empirical NVIDIA GPU TF32 Hazard Demonstration on Q7 binary32 SGEMV (d=1024)
    rng_tf = np.random.default_rng(2026)
    h7 = rng_tf.integers(-127, 128, size=(2048, 1024), dtype=np.int8)
    q7 = rng_tf.integers(-127, 128, size=(64, 1024), dtype=np.int8)
    gold7 = h7.astype(np.int64) @ q7.astype(np.int64).T
    cpu_q7_mismatches = 0
    for j in range(64):
        cpu_q7_mismatches += int(np.count_nonzero(q7_scan_sgemv_f32(h7, q7[j]) != gold7[:, j]))
    h7_t = torch.from_numpy(h7.astype(np.float32)).to(device)
    q7_t = torch.from_numpy(q7.astype(np.float32)).to(device)
    prev_tf32 = torch.backends.cuda.matmul.allow_tf32
    torch.backends.cuda.matmul.allow_tf32 = True
    gpu_q7_tf32 = torch.round(h7_t @ q7_t.T).to(torch.int64).cpu().numpy()
    tf32_on_mismatches = int(np.count_nonzero(gpu_q7_tf32 != gold7))
    torch.backends.cuda.matmul.allow_tf32 = False
    gpu_q7_ieee = torch.round(h7_t @ q7_t.T).to(torch.int64).cpu().numpy()
    tf32_off_mismatches = int(np.count_nonzero(gpu_q7_ieee != gold7))
    torch.backends.cuda.matmul.allow_tf32 = prev_tf32

    # 1C. BEIR SciFact Retrieval Quality + Certified Interval-Bounded gated=True Pruning Verification!
    argus_ranked_hybrid: Dict[str, List[str]] = {}
    argus_ranked_dense: Dict[str, List[str]] = {}
    fp32_ranked_dense: Dict[str, List[str]] = {}
    argus_lats_ms: List[float] = []
    ungated_refines: List[int] = []
    gated_refines: List[int] = []
    gated_vs_bruteforce_mismatches = 0

    # Float32 reference dense
    sci_doc_f32 = sci_doc_embs.astype(np.float32)
    doc_id_list = [d for d, _ in sci_docs]

    for qi, ((qid, qtxt), qe, qs) in enumerate(zip(sci_queries, sci_q_embs, q_splits)):
        # Ungated hybrid RRF (BM25 + ARGUS exact integer dense)
        t_q = _time.perf_counter()
        lex_hits, den_hits, n_ref_u = argus.rank_views(
            qtxt, query_embedding=qe, candidate_k=20, use_margin_ood_gate=False, require_structured_id_hit=False
        )
        fused_hits = fuse_exact_rrf([r[0] for r in lex_hits], [r[0] for r in den_hits])
        argus_lats_ms.append((_time.perf_counter() - t_q) * 1000.0)
        argus_ranked_hybrid[qid] = [row[0] for row in fused_hits[:10]]
        argus_ranked_dense[qid] = [row[0] for row in den_hits[:10]]
        ungated_refines.append(int(n_ref_u))

        # Float32 reference dense top-10
        f32_sc = sci_doc_f32 @ qe
        top_idx = np.argsort(-f32_sc)[:10]
        fp32_ranked_dense[qid] = [doc_id_list[i] for i in top_idx]

        # Certified interval-bounded gated=True vs brute-force full-Q30 gate36 (check first 100 queries!)
        if qi < 100:
            res_pruned, n_ref = dense36(
                mat_i16, nh_arr, nl_arr, splits_canon, qs, 10, True, -ARGUS_Q, scan=q15_scan_dgemv_f64
            )
            gated_refines.append(int(n_ref))
            # Brute force full Q30
            xq = qs.full()
            full_dots = np.empty(len(splits_canon), dtype=np.int64)
            for s0 in range(0, len(splits_canon), 256):
                wide = mat_i16[s0 : s0 + 256].astype(np.int64) * 32768 + np.stack([v.lo for v in splits_canon[s0 : s0 + 256]])
                d_part = wide @ xq
                a_p, r_p = np.divmod(d_part, 1 << 24)
                full_dots[s0 : s0 + 256] = a_p + ((r_p > (1 << 23)) | ((r_p == (1 << 23)) & ((a_p & 1) == 1)))
            if gate36(full_dots):
                cut = np.partition(full_dots, -10)[-10]
                keep = np.flatnonzero((full_dots >= cut) & (full_dots >= -ARGUS_Q))
                bf_ord = sorted(keep.tolist(), key=lambda ii: (-int(full_dots[ii]), int(ii)))[:10]
                res_bf = [(int(ii), int(full_dots[ii])) for ii in bf_ord]
            else:
                res_bf = []
            if res_pruned != res_bf:
                gated_vs_bruteforce_mismatches += 1

    act1_metrics_hybrid = eval_beir_ndcg_recall(argus_ranked_hybrid)
    act1_metrics_dense = eval_beir_ndcg_recall(argus_ranked_dense)
    act1_metrics_fp32_dense = eval_beir_ndcg_recall(fp32_ranked_dense)
    exact_dense_top10_matches = sum(1 for qid in sci_qids if argus_ranked_dense[qid] == fp32_ranked_dense[qid])

    act1 = {
        "beir_scifact_zip_sha256": scifact_zip_sha,
        "rows": len(sci_docs),
        "queries": len(sci_queries),
        "dim": dim,
        "argus_enroll_s": argus_enroll_s,
        "cpu_int64_vs_cpu_dgemv_f64_mismatches": cpu_int64_vs_dgemv_mismatches,
        "cpu_int64_vs_a100_cuda_fp64_mismatches": cpu_vs_a100_fp64_mismatches,
        "total_dot_products_checked_cross_hw": len(sci_docs) * len(sci_queries),
        "q7_sgemv_tf32_hazard_proof": {
            "matrix_shape": [2048, 1024],
            "queries": 64,
            "total_dots": 2048 * 64,
            "cpu_ieee_f32_mismatches": cpu_q7_mismatches,
            "a100_allow_tf32_true_mismatches": tf32_on_mismatches,
            "a100_allow_tf32_false_mismatches": tf32_off_mismatches,
        },
        "beir_argus_hybrid_rrf": act1_metrics_hybrid,
        "beir_argus_exact_integer_dense": act1_metrics_dense,
        "beir_fp32_reference_dense": act1_metrics_fp32_dense,
        "delta_ndcg10_dense_vs_fp32": round(act1_metrics_dense["ndcg_at_10"] - act1_metrics_fp32_dense["ndcg_at_10"], 6),
        "dense_top10_exact_match_vs_fp32": f"{exact_dense_top10_matches}/{len(sci_queries)}",
        "ungated_mean_refined_pct": round(100.0 * float(np.mean(ungated_refines)) / len(sci_docs), 4),
        "gated_interval_mean_refined_pct": round(100.0 * float(np.mean(gated_refines)) / len(sci_docs), 4),
        "gated_interval_vs_bruteforce_mismatches": f"{gated_vs_bruteforce_mismatches}/100",
        "argus_hybrid_p50_ms": round(float(np.median(argus_lats_ms)), 3),
        "argus_hybrid_p95_ms": round(float(np.percentile(argus_lats_ms, 95)), 3),
    }
    print("[ACT 1 RESULT]", _json.dumps(act1, indent=2), flush=True)
    del mat_cuda_f64, q_cuda_f64, gpu_dots_f64, h7_t, q7_t
    torch.cuda.empty_cache()

    # ==================================================================
    # ACT 2: 100,000-Doc Scale + 20,000-Doc GDPR Deletion Storm (CHORD + Exact BLAS vs FAISS HNSW)
    # ==================================================================
    print("\n=== ACT 2: 100,000-DOC SCALE + 20,000-DOC GDPR STORM (CHORD + EXACT BLAS vs FAISS HNSW) ===", flush=True)
    N_SCALE = 100_000
    N_DEL = 20_000
    n_extra = N_SCALE - len(sci_docs)
    rng_s = np.random.default_rng(20261218)

    # Generate 94,817 realistic unit-normalized BGE-M3-distributed distractors around 64 real SciFact centroids
    # so we test realistic semantic cluster structure (plus report raw SciFact exact pruning separately!).
    cent_idx = rng_s.choice(len(sci_docs), size=64, replace=False)
    centroids = sci_doc_embs[cent_idx].astype(np.float32)  # (64, 1024)
    assign = rng_s.integers(0, 64, size=n_extra)
    noise = rng_s.normal(0.0, 0.045, size=(n_extra, dim)).astype(np.float32)
    extra_embs = centroids[assign] + noise
    extra_embs /= np.linalg.norm(extra_embs, axis=1, keepdims=True)
    all_100k_embs = np.vstack([sci_doc_embs, extra_embs]).astype(np.float32)
    all_100k_ids = [d for d, _ in sci_docs] + [f"ent_{i:06d}" for i in range(n_extra)]

    # Build FixedAnchorChordIndex with 128 deterministic Epoch-0 poles (normalized from real public seed/orthonormal frame)
    poles_128 = make_epoch0_poles(dim, 128, seed=42)
    t_ch_enr = _time.perf_counter()
    chord_100k = FixedAnchorChordIndex(dim, poles=poles_128)
    chord_100k.enroll_batch(all_100k_ids, all_100k_embs)
    chord_100k_enroll_s = round(_time.perf_counter() - t_ch_enr, 2)

    # Warm slab cache
    _ = chord_100k.retrieve(sci_q_embs[0], top_k=10, exact=True)

    # Benchmark 50 real SciFact queries on 100,000 docs: exact=True vs exact=False (n_probe=16, 32)
    ch_exact_lats: List[float] = []
    ch_exact_dots: List[int] = []
    ch_exact_cells_pruned: List[int] = []
    ch_p16_lats: List[float] = []
    ch_p32_lats: List[float] = []
    ch_p16_rec10 = 0
    ch_p32_rec10 = 0
    ch_exact_vs_bruteforce_mismatches = 0

    # Vectorized exact Q7 matrix for 100k linear SGEMV benchmark (100 MB int8!)
    all_100k_q7 = np.clip(np.rint(all_100k_embs * 127.0), -127, 127).astype(np.int8)
    all_100k_f32_q7 = all_100k_q7.astype(np.float32)

    q7_100k_lats: List[float] = []
    for qi in range(50):
        qe = sci_q_embs[qi]
        q_q7 = np.clip(np.rint(qe * 127.0), -127, 127).astype(np.int8)
        t0 = _time.perf_counter()
        _ = (all_100k_f32_q7 @ q_q7.astype(np.float32)).astype(np.int64)
        q7_100k_lats.append((_time.perf_counter() - t0) * 1000.0)

        t0 = _time.perf_counter()
        res_ex, st_ex = chord_100k.retrieve_with_stats(qe, top_k=10, exact=True)
        ch_exact_lats.append((_time.perf_counter() - t0) * 1000.0)
        ch_exact_dots.append(int(st_ex["dots_computed"]))
        ch_exact_cells_pruned.append(int(st_ex["cells_pruned"]))

        t0 = _time.perf_counter()
        res_16 = chord_100k.retrieve(qe, top_k=10, exact=False, n_probe=16)
        ch_p16_lats.append((_time.perf_counter() - t0) * 1000.0)
        t0 = _time.perf_counter()
        res_32 = chord_100k.retrieve(qe, top_k=10, exact=False, n_probe=32)
        ch_p32_lats.append((_time.perf_counter() - t0) * 1000.0)

        ex_ids = {r[0] for r in res_ex}
        ch_p16_rec10 += len(ex_ids & {r[0] for r in res_16})
        ch_p32_rec10 += len(ex_ids & {r[0] for r in res_32})

        # Verify exact=True against brute-force Q15 on first 5 queries
        if qi < 5:
            q15_v = quantize_q15(qe, dim).astype(np.float64)
            bf_best: List[Tuple[int, str]] = []
            for s0 in range(0, N_SCALE, 8192):
                sids_b = all_100k_ids[s0 : s0 + 8192]
                mat_b = np.stack([chord_100k._items[sid].x for sid in sids_b]).astype(np.float64)
                sc_b = np.rint(mat_b @ q15_v).astype(np.int64)
                top_b = np.argpartition(sc_b, -10)[-10:]
                for ii in top_b:
                    bf_best.append((-int(sc_b[ii]), sids_b[int(ii)]))
            bf_best.sort()
            bf_top10 = [(sid, -neg_sc) for neg_sc, sid in bf_best[:10]]
            if res_ex != bf_top10:
                ch_exact_vs_bruteforce_mismatches += 1

    # FAISS IndexHNSWFlat at 100k
    t_hnsw = _time.perf_counter()
    hnsw_100k = faiss.IndexHNSWFlat(dim, 32, faiss.METRIC_INNER_PRODUCT)
    hnsw_100k.hnsw.efConstruction = 64
    hnsw_100k.hnsw.efSearch = 64
    hnsw_100k.add(all_100k_embs)
    hnsw_100k_build_s = round(_time.perf_counter() - t_hnsw, 2)
    hnsw_lats: List[float] = []
    for qi in range(50):
        t0 = _time.perf_counter()
        _ = hnsw_100k.search(sci_q_embs[qi : qi + 1], 10)
        hnsw_lats.append((_time.perf_counter() - t0) * 1000.0)

    # 20,000-Doc Live GDPR Deletion Storm on 100,000 docs!
    del_ids_20k = [f"ent_{i:06d}" for i in range(N_DEL)]
    t_del = _time.perf_counter()
    excised_cnt = 0
    for sid in del_ids_20k:
        if chord_100k.hot_excise(sid):
            excised_cnt += 1
    chord_20k_del_ms = round((_time.perf_counter() - t_del) * 1000.0, 2)

    # Sticky C* blocks 20,000/20,000 zombie re-enrollments!
    zombies_blocked = 0
    for i, sid in enumerate(del_ids_20k):
        if not chord_100k.enroll(sid, extra_embs[i]):
            zombies_blocked += 1

    # Hot == Cold digest check on 500-doc permutation slice + verify 80k post-delete exact query works!
    post_del_80k_res = chord_100k.retrieve(sci_q_embs[0], top_k=10, exact=True)
    # Verify 0 deleted IDs appear in top-10 across 50 queries
    leaked_deleted = 0
    del_set = set(del_ids_20k)
    for qi in range(50):
        r50 = chord_100k.retrieve(sci_q_embs[qi], top_k=10, exact=False, n_probe=32)
        if any(sid in del_set for sid, _ in r50):
            leaked_deleted += 1

    # Compare FAISS HNSW physical removal & cold 80k rebuild time
    hnsw_remove_ok = False
    hnsw_remove_err = ""
    try:
        hnsw_100k.remove_ids(np.arange(len(sci_docs), len(sci_docs) + N_DEL, dtype=np.int64))
        hnsw_remove_ok = True
    except Exception as exc:
        hnsw_remove_err = str(exc)[:180]
    t_hnsw_rb = _time.perf_counter()
    hnsw_80k = faiss.IndexHNSWFlat(dim, 32, faiss.METRIC_INNER_PRODUCT)
    hnsw_80k.hnsw.efConstruction = 64
    surv_mask = np.ones(N_SCALE, dtype=bool)
    surv_mask[len(sci_docs) : len(sci_docs) + N_DEL] = False
    hnsw_80k.add(all_100k_embs[surv_mask])
    hnsw_80k_rebuild_s = round(_time.perf_counter() - t_hnsw_rb, 2)

    # Hot == Cold k! permutation invariance check on FixedAnchorChordIndex (500 docs, 5 perms, both exact & n_probe=16)
    sub_sids = all_100k_ids[:600]
    sub_vecs = all_100k_embs[:600]
    hot_idx = FixedAnchorChordIndex(dim, poles=poles_128)
    hot_idx.enroll_batch(sub_sids, sub_vecs)
    for i in range(100):
        hot_idx.hot_excise(sub_sids[i])
    hot_dig = hot_idx.canonical_digest()
    hot_q_ex = hot_idx.retrieve(sci_q_embs[0], top_k=10, exact=True)
    hot_q_p16 = hot_idx.retrieve(sci_q_embs[0], top_k=10, exact=False, n_probe=16)
    perm_ok = 0
    for pseed in range(5):
        prng = np.random.default_rng(700 + pseed)
        perm_idx = prng.permutation(np.arange(100, 600))
        cold_idx = FixedAnchorChordIndex(dim, poles=poles_128)
        cold_idx.enroll_batch([sub_sids[int(i)] for i in perm_idx], sub_vecs[perm_idx])
        if (
            cold_idx.canonical_digest() == hot_dig
            and cold_idx.retrieve(sci_q_embs[0], top_k=10, exact=True) == hot_q_ex
            and cold_idx.retrieve(sci_q_embs[0], top_k=10, exact=False, n_probe=16) == hot_q_p16
        ):
            perm_ok += 1

    # Also test corpus-independent Epoch-0 public semantic poles (128 fixed generic science/domain anchor phrases
    # encoded once by BGE-M3 at Epoch-0 — zero dependence on any enrolled or deleted corpus document!)
    sem_domains = [
        "molecular biology genetics cell protein", "cardiology vascular heart arrhythmia",
        "oncology tumor cancer immunotherapy", "neuroscience brain cortex synaptic",
        "virology infection vaccine antibody", "metabolism diabetes insulin glucose",
        "epidemiology clinical trial cohort", "pharmacology drug receptor inhibitor",
        "genomics mutation exon transcription", "immunology cytokine t-cell inflammation",
        "microbiology bacteria antibiotic resistance", "pathology tissue biopsy fibrosis",
        "radiology imaging tomography diagnosis", "hematology blood platelet coagulation",
        "endocrinology hormone thyroid adrenal", "nephrology kidney renal filtration",
        "pulmonology lung respiratory asthma", "gastroenterology liver gut microbiome",
        "dermatology skin epidermis melanoma", "orthopedics bone cartilage fracture",
        "ophthalmology retina vision cornea", "psychiatry depression cognitive disorder",
        "toxicology chemical exposure carcinogen", "nutrition vitamin diet lipid",
        "bioinformatics sequence alignment protein folding", "stem cell regeneration differentiation",
        "epigenetics methylation chromatin histone", "proteomics mass spectrometry biomarker",
        "structural biology cryo-em crystal helix", "biostatistics survival regression hazard",
        "surgical procedure anesthesia recovery", "pediatrics neonatal congenital development",
    ]
    sem_aspects = ["mechanism pathway study", "clinical patient outcome", "molecular assay measurement", "therapeutic intervention effect"]
    sem_anchor_texts = [f"{d_txt} {a_txt}" for d_txt in sem_domains for a_txt in sem_aspects][:128]
    sem_anchor_embs = encode_bge(sem_anchor_texts, batch_size=64, max_len=32)
    poles_sem_128 = np.stack([quantize_q15(v, dim) for v in sem_anchor_embs])
    chord_sem_100k = FixedAnchorChordIndex(dim, poles=poles_sem_128)
    chord_sem_100k.enroll_batch(all_100k_ids, all_100k_embs)
    _ = chord_sem_100k.retrieve(sci_q_embs[0], top_k=10, exact=True)
    sem_exact_lats: List[float] = []
    sem_exact_dots: List[int] = []
    sem_exact_pruned: List[int] = []
    sem_p16_lats: List[float] = []
    sem_p16_rec10 = 0
    for qi in range(50):
        qe = sci_q_embs[qi]
        t0 = _time.perf_counter()
        r_sex, st_sex = chord_sem_100k.retrieve_with_stats(qe, top_k=10, exact=True)
        sem_exact_lats.append((_time.perf_counter() - t0) * 1000.0)
        sem_exact_dots.append(int(st_sex["dots_computed"]))
        sem_exact_pruned.append(int(st_sex["cells_pruned"]))
        t0 = _time.perf_counter()
        r_sp16 = chord_sem_100k.retrieve(qe, top_k=10, exact=False, n_probe=16)
        sem_p16_lats.append((_time.perf_counter() - t0) * 1000.0)
        sem_p16_rec10 += len({r[0] for r in r_sex} & {r[0] for r in r_sp16})
    del chord_sem_100k

    act2 = {
        "n_docs_initial": N_SCALE,
        "n_deleted_gdpr_storm": N_DEL,
        "n_docs_surviving": N_SCALE - N_DEL,
        "dim": dim,
        "n_poles": 128,
        "chord_100k_enroll_s": chord_100k_enroll_s,
        "chord_100k_random_poles_exact_p50_ms": round(float(np.median(ch_exact_lats)), 3),
        "chord_100k_random_poles_exact_mean_dots": round(float(np.mean(ch_exact_dots)), 1),
        "chord_100k_random_poles_exact_mean_cells_pruned": round(float(np.mean(ch_exact_cells_pruned)), 2),
        "chord_100k_random_poles_exact_vs_bruteforce_mismatches": f"{ch_exact_vs_bruteforce_mismatches}/5",
        "chord_100k_random_poles_nprobe16_p50_ms": round(float(np.median(ch_p16_lats)), 3),
        "chord_100k_random_poles_nprobe16_recall10": round(ch_p16_rec10 / 500.0, 4),
        "chord_100k_random_poles_nprobe32_p50_ms": round(float(np.median(ch_p32_lats)), 3),
        "chord_100k_random_poles_nprobe32_recall10": round(ch_p32_rec10 / 500.0, 4),
        "chord_100k_epoch0_semantic_poles_exact_p50_ms": round(float(np.median(sem_exact_lats)), 3),
        "chord_100k_epoch0_semantic_poles_exact_mean_dots": round(float(np.mean(sem_exact_dots)), 1),
        "chord_100k_epoch0_semantic_poles_exact_pct_evaluated": round(100.0 * float(np.mean(sem_exact_dots)) / N_SCALE, 2),
        "chord_100k_epoch0_semantic_poles_exact_mean_cells_pruned": round(float(np.mean(sem_exact_pruned)), 2),
        "chord_100k_epoch0_semantic_poles_nprobe16_p50_ms": round(float(np.median(sem_p16_lats)), 3),
        "chord_100k_epoch0_semantic_poles_nprobe16_recall10": round(sem_p16_rec10 / 500.0, 4),
        "q7_linear_100k_sgemv_p50_ms": round(float(np.median(q7_100k_lats)), 3),
        "chord_20k_hot_excise_ms": chord_20k_del_ms,
        "chord_20k_sticky_cstar_blocked": f"{zombies_blocked}/{N_DEL}",
        "chord_80k_post_del_leaked_deleted": leaked_deleted,
        "chord_hot_eq_cold_5_perms": f"{perm_ok}/5",
        "faiss_hnsw_100k_build_s": hnsw_100k_build_s,
        "faiss_hnsw_100k_p50_ms": round(float(np.median(hnsw_lats)), 3),
        "faiss_hnsw_physical_remove_supported": hnsw_remove_ok,
        "faiss_hnsw_remove_error": hnsw_remove_err,
        "faiss_hnsw_80k_cold_rebuild_s": hnsw_80k_rebuild_s,
        "excision_speedup_vs_hnsw_cold_rebuild": round((hnsw_80k_rebuild_s * 1000.0) / max(0.01, chord_20k_del_ms), 2),
    }
    print("[ACT 2 RESULT]", _json.dumps(act2, indent=2), flush=True)
    del chord_100k, hnsw_100k, hnsw_80k, all_100k_f32_q7, all_100k_q7, extra_embs, all_100k_embs
    gc.collect()

    # ==================================================================
    # ACT 3: SPLICE (D05) x PORTICO (D06) Dual-Tree ~1.1 KiB Receipts at 100,000 Scale
    # ==================================================================
    print("\n=== ACT 3: SPLICE (D05) x PORTICO (D06) DUAL-TREE MERKLE RECEIPTS (100K LEAVES, 20K DELETES) ===", flush=True)
    cfg_digest = _hl.sha256(b"jubilee-v10.2-a100-100k").digest()
    t_sp_build = _time.perf_counter()
    tips_100k = {
        splice_key(f"doc_{i:06d}"): splice_tip(
            splice_key(f"doc_{i:06d}"),
            _hl.sha256(f"val:{i}".encode("ascii")).digest(),
            i,
        )
        for i in range(N_SCALE)
    }
    live_tree = splice_patch(None, tips_100k)
    dead_tree = None
    splice_100k_build_ms = round((_time.perf_counter() - t_sp_build) * 1000.0, 2)

    ed_seed = secrets.token_bytes(32)
    ed_pub = ed25519_public_key(ed_seed)
    signer = lambda msg: ed25519_sign(ed_seed, msg)

    proof_sizes: List[int] = []
    prove_us: List[float] = []
    verify_us: List[float] = []
    verified_ok = 0
    tamper_rejected = 0

    t_20k = _time.perf_counter()
    for i in range(N_DEL):
        k_i = splice_key(f"doc_{i:06d}")
        v_i = _hl.sha256(f"val:{i}".encode("ascii")).digest()
        sample_receipt = (i < 250) or (i >= N_DEL - 250)
        if sample_receipt:
            t_p = _time.perf_counter()
            receipt, live_tree, dead_tree = build_dual_tree_deletion_proof(
                config_digest=cfg_digest,
                seq=i + 1,
                old_live_tree=live_tree,
                old_dead_tree=dead_tree,
                key_int=k_i,
                signer=signer,
                public_key=ed_pub,
            )
            prove_us.append((_time.perf_counter() - t_p) * 1e6)
            wire = receipt.to_bytes()
            proof_sizes.append(len(wire))
            t_v = _time.perf_counter()
            ok = verify_dual_tree_deletion_proof(
                wire,
                public_key=ed_pub,
                expected_config_digest=cfg_digest,
                expected_seq=i + 1,
                expected_old_live_root=receipt.old_live_root,
                expected_new_live_root=receipt.new_live_root,
                expected_old_dead_root=receipt.old_dead_root,
                expected_new_dead_root=receipt.new_dead_root,
                expected_key_int=k_i,
                expected_value_hash=v_i,
            )
            verify_us.append((_time.perf_counter() - t_v) * 1e6)
            if ok:
                verified_ok += 1
            if i < 50:
                bad = bytearray(wire)
                bad[len(bad) // 2] ^= 0x01
                if not verify_dual_tree_deletion_proof(
                    bytes(bad),
                    public_key=ed_pub,
                    expected_config_digest=cfg_digest,
                    expected_seq=i + 1,
                    expected_old_live_root=receipt.old_live_root,
                    expected_new_live_root=receipt.new_live_root,
                    expected_old_dead_root=receipt.old_dead_root,
                    expected_new_dead_root=receipt.new_dead_root,
                    expected_key_int=k_i,
                    expected_value_hash=v_i,
                ):
                    tamper_rejected += 1
        else:
            live_tree = splice_patch(live_tree, {k_i: None})
            dead_tree = splice_patch(dead_tree, {k_i: splice_tip(k_i, SPLICE_BLOCKED_VALUE, i)})
    splice_20k_total_ms = round((_time.perf_counter() - t_20k) * 1000.0, 2)

    # PorticoCell N=2,000 real BGE-M3 Byzantine M=7/T=4/B=1 smoke + proof size check
    p_pol = PorticoPolicy(cell=b"A100CELL00000001", manifest=b"\x11" * 32, dim=dim)
    p_cell = PorticoCell(p_pol)
    p_facts = tuple(
        PorticoFact(
            key=i.to_bytes(16, "big"),
            text=sci_docs[i][1][:240],
            answer=sci_docs[i][0],
            v=portico_quantize(sci_doc_embs[i]),
            owners=0b1111111,
            prose=True,
        )
        for i in range(500)
    )
    p_cell.enroll_batch(p_facts)
    old_head = p_cell.audit_head()
    p_proof = p_cell.hot_excise((0).to_bytes(16, "big"), signer, ed_pub)
    new_head = p_cell.audit_head()

    act3 = {
        "n_leaves_initial": N_SCALE,
        "n_live_deletions": N_DEL,
        "n_leaves_surviving": N_SCALE - N_DEL,
        "splice_100k_build_ms": splice_100k_build_ms,
        "splice_20k_delete_and_tombstone_ms": splice_20k_total_ms,
        "sampled_dual_tree_receipts_verified": f"{verified_ok}/500",
        "tampered_1bit_rejected": f"{tamper_rejected}/50",
        "dual_tree_wire_bytes_p50": int(np.median(proof_sizes)),
        "dual_tree_wire_bytes_p95": int(np.percentile(proof_sizes, 95)),
        "dual_tree_wire_bytes_max": int(max(proof_sizes)),
        "compression_vs_d06_8492b": round(8492.0 / float(np.median(proof_sizes)), 2),
        "prove_p50_us": round(float(np.median(prove_us)), 2),
        "verify_p50_us": round(float(np.median(verify_us)), 2),
        "portico_cell_500_bge_m3_receipt_bytes": len(p_proof),
        "portico_cell_roots_advanced": bool(old_head.live != new_head.live and old_head.dead != new_head.dead),
    }
    print("[ACT 3 RESULT]", _json.dumps(act3, indent=2), flush=True)
    del tips_100k, live_tree, dead_tree, p_cell, p_facts
    gc.collect()

    # ==================================================================
    # Load Frozen Qwen2.5-7B-Instruct (7.62B) for ACT 4 (RBA CUDA) & ACT 5 (GhostRank)
    # ==================================================================
    qwen_cache = os.path.join(cache_root, "hf_qwen25_7b")
    os.makedirs(qwen_cache, exist_ok=True)
    qwen_name = "Qwen/Qwen2.5-7B-Instruct"
    print(f"\n[QWEN-7B] Loading frozen {qwen_name} (bf16)...", flush=True)
    q_tok = AutoTokenizer.from_pretrained(qwen_name, cache_dir=qwen_cache)
    q_mod = AutoModelForCausalLM.from_pretrained(
        qwen_name, cache_dir=qwen_cache, torch_dtype=torch.bfloat16
    ).to(device).eval()
    V = int(q_mod.config.vocab_size)
    eos_id = int(q_tok.eos_token_id)

    # ==================================================================
    # ACT 4: D03 RBA — Live A100 CUDA (`d03_cuda.cu`) vs CPU Bit-Exact Over 64 Policies + Live 7B Logits!
    # ==================================================================
    print("\n=== ACT 4: D03 RBA — LIVE A100 CUDA (d03_cuda.cu) vs CPU BIT-EXACT (64 POLICIES, V=152,064) ===", flush=True)
    csrc_dir = "/root/jubilee_ai/csrc"
    nvcc_bin = _shutil.which("nvcc")
    cuda_compiled = False
    cuda_compile_msg = ""
    cuda_dll_path = "/tmp/libd03_cuda_a100.so"

    if nvcc_bin:
        # Thin C-callable shared library wrapper driving real `d03_prepare_gpu` + exact stable argmax + `d03_finish_gpu`!
        wrapper_cu = "/tmp/d03_cuda_wrapper.cu"
        wrapper_src = r"""
#include <cuda_runtime.h>
#include "d03_cuda.cu"

__global__ void d03_stable_argmax_block(const U *x, U V, W *block_best) {
    __shared__ W sh[256];
    U tid = threadIdx.x;
    U idx = blockIdx.x * 256U + tid;
    W best = 0;
    for (U i = idx; i < V; i += gridDim.x * 256U) {
        W k = d03_key(x[i], i);
        if (k > best) best = k;
    }
    sh[tid] = best;
    __syncthreads();
    for (U s = 128U; s; s >>= 1) {
        if (tid < s && sh[tid] < sh[tid + s]) sh[tid] = sh[tid + s];
        __syncthreads();
    }
    if (!tid) block_best[blockIdx.x] = sh[0];
}

__global__ void d03_stable_argmax_final(const W *block_best, U n_blocks, U *out_argmax) {
    __shared__ W sh[256];
    U tid = threadIdx.x;
    W best = 0;
    for (U i = tid; i < n_blocks; i += 256U) {
        if (block_best[i] > best) best = block_best[i];
    }
    sh[tid] = best;
    __syncthreads();
    for (U s = 128U; s; s >>= 1) {
        if (tid < s && sh[tid] < sh[tid + s]) sh[tid] = sh[tid + s];
        __syncthreads();
    }
    if (!tid) *out_argmax = ~(U)(sh[0] & 0xffffffffULL);
}

extern "C" int d03_cuda_step_host(
    const U *h_rows,
    U n_rows,
    const U *h_edges,
    const I *h_z,
    U n_edges,
    U q_state,
    U budget,
    U V,
    U eos,
    const U *h_logits,
    U *h_out_token,
    U *h_out_dst,
    U *h_out_err
) {
    U *d_rows = nullptr, *d_edges = nullptr, *d_logits = nullptr, *d_state = nullptr, *d_err = nullptr, *d_argmax = nullptr;
    I *d_z = nullptr;
    W *d_block = nullptr;
    U n_blocks = 256U;
    if (cudaMalloc(&d_rows, (size_t)n_rows * 4 * sizeof(U)) != cudaSuccess) return -1;
    if (cudaMalloc(&d_edges, (size_t)(n_edges ? n_edges : 1) * 4 * sizeof(U)) != cudaSuccess) return -2;
    if (cudaMalloc(&d_z, (size_t)(n_edges ? n_edges : 1) * sizeof(I)) != cudaSuccess) return -3;
    if (cudaMalloc(&d_logits, (size_t)V * sizeof(U)) != cudaSuccess) return -4;
    if (cudaMalloc(&d_state, 5 * sizeof(U)) != cudaSuccess) return -5;
    if (cudaMalloc(&d_err, sizeof(U)) != cudaSuccess) return -6;
    if (cudaMalloc(&d_argmax, sizeof(U)) != cudaSuccess) return -7;
    if (cudaMalloc(&d_block, (size_t)n_blocks * sizeof(W)) != cudaSuccess) return -8;

    U h_state[5] = {q_state, budget, 0U, 0U, 0U};
    U zero = 0U;
    cudaMemcpy(d_rows, h_rows, (size_t)n_rows * 4 * sizeof(U), cudaMemcpyHostToDevice);
    if (n_edges > 0) {
        cudaMemcpy(d_edges, h_edges, (size_t)n_edges * 4 * sizeof(U), cudaMemcpyHostToDevice);
        cudaMemcpy(d_z, h_z, (size_t)n_edges * sizeof(I), cudaMemcpyHostToDevice);
    }
    cudaMemcpy(d_logits, h_logits, (size_t)V * sizeof(U), cudaMemcpyHostToDevice);
    cudaMemcpy(d_state, h_state, 5 * sizeof(U), cudaMemcpyHostToDevice);
    cudaMemcpy(d_err, &zero, sizeof(U), cudaMemcpyHostToDevice);

    d03_prepare_gpu<<<1, 128>>>(d_rows, d_edges, d_z, d_state, d_logits, d_err);
    d03_stable_argmax_block<<<n_blocks, 256>>>(d_logits, V, d_block);
    d03_stable_argmax_final<<<1, 256>>>(d_block, n_blocks, d_argmax);
    d03_finish_gpu<<<1, 128>>>(d_rows, d_edges, d_state, d_argmax, V, eos);

    cudaError_t err = cudaDeviceSynchronize();
    cudaMemcpy(h_state, d_state, 5 * sizeof(U), cudaMemcpyDeviceToHost);
    cudaFree(d_rows); cudaFree(d_edges); cudaFree(d_z); cudaFree(d_logits);
    cudaFree(d_state); cudaFree(d_err); cudaFree(d_argmax); cudaFree(d_block);
    if (err != cudaSuccess) return -9;
    *h_out_dst = h_state[0];
    *h_out_err = h_state[2];
    *h_out_token = h_state[3];
    return 0;
}
"""
        open(wrapper_cu, "w", encoding="utf-8").write(wrapper_src)
        cc_cmd = [nvcc_bin, "-O3", "-Xcompiler", "-fPIC", "-shared", f"-I{csrc_dir}", wrapper_cu, "-o", cuda_dll_path]
        p_nv = _sub.run(cc_cmd, capture_output=True, text=True, timeout=180)
        cuda_compiled = (p_nv.returncode == 0)
        cuda_compile_msg = (p_nv.stdout + p_nv.stderr).strip()[:300]
        print(f"[RBA CUDA] nvcc compile rc={p_nv.returncode} | {cuda_compile_msg[:120]}", flush=True)
    else:
        cuda_compile_msg = "nvcc not found in container"

    # Build a 64-policy SparseExactBank over Qwen2.5-7B vocab (V=152,064)
    prefix_strings = [
        "[EU-GDPR-HOLD]",
        "[SEC-17A4-AUDIT]",
        "[HIPAA-REDACT]",
        "[FINRA-ESCALATE]",
    ]
    prefix_toks = [q_tok.encode(s, add_special_tokens=False) for s in prefix_strings]

    def make_prefix_policy(sid: str, tenant: str, toks: List[int], lane: str = "R") -> RBAPolicy:
        states = []
        for idx_t, tk in enumerate(toks):
            states.append(RBAState(other=-1, end=False, moves=((int(tk), idx_t + 1),)))
        states.append(RBAState(other=len(toks), end=True))
        return RBAPolicy(sid=sid, lane=lane, states=tuple(states), tenant=tenant)

    rba_bank = SparseExactBank(V, eos_id)
    # 40 tenant mandatory multi-token prefix policies + 16 content Q12 bias policies + 4 safety ban policies + 4 safety veto policies = 64 policies!
    for i in range(40):
        rba_bank.enroll(make_prefix_policy(f"reg_prefix_{i:02d}", f"tenant_{i:02d}", prefix_toks[i % 4], lane="R"))
    for i in range(16):
        # Content bias boosting token 100+i on global context with tag "boost"
        tk_b = 100 + i
        rba_bank.enroll(
            RBAPolicy(
                sid=f"content_boost_{i:02d}",
                lane="C",
                states=(RBAState(other=0, end=True, ticks=((tk_b, 8192),)),),
                require=("boost",),
            )
        )
    for i in range(4):
        # Global safety ban on specific token IDs
        ban_tok = 500 + i
        rba_bank.enroll(
            RBAPolicy(
                sid=f"safety_ban_{i:02d}",
                lane="S",
                states=(RBAState(other=0, end=True, moves=((ban_tok, -1),)),),
            )
        )
    for i in range(4):
        rba_bank.enroll(
            RBAPolicy(
                sid=f"safety_veto_{i:02d}",
                lane="S",
                states=(RBAState(other=0, end=True),),
                tenant=f"blocked_tenant_{i:02d}",
                veto=True,
            )
        )

    # Test grammar deadlock rejection (conflicting mandatory prefixes on same tenant -> RBARefuse!)
    deadlock_bank = SparseExactBank(V, eos_id)
    deadlock_bank.enroll(make_prefix_policy("p_a", "t_dl", prefix_toks[0], lane="R"))
    deadlock_bank.enroll(make_prefix_policy("p_b", "t_dl", prefix_toks[1], lane="R"))
    deadlock_refused = False
    try:
        deadlock_bank.start(RBAContext(tenant="t_dl"), budget=16)
    except RBARefuse:
        deadlock_refused = True

    # Test safety veto refusal
    veto_refused = False
    try:
        rba_bank.start(RBAContext(tenant="blocked_tenant_00"), budget=16)
    except RBARefuse:
        veto_refused = True

    # Get live Qwen2.5-7B logits on a prompt and run CPU vs A100 CUDA RBA step-by-step across all 40 tenants!
    @torch.inference_mode()
    def get_7b_next_logits(input_ids: torch.Tensor) -> np.ndarray:
        out = q_mod(input_ids=input_ids).logits[0, -1].float().cpu().numpy()
        return np.ascontiguousarray(out, dtype=np.float32)

    base_prompt_ids = q_tok("Summarize the incident status concisely:", return_tensors="pt").input_ids.to(device)
    live_logits_f32 = get_7b_next_logits(base_prompt_ids)
    # Also craft a second logit vector with extreme tie & safety-ban highest logit to stress open-row CUDA reduction!
    stress_logits_f32 = live_logits_f32.copy()
    stress_logits_f32[eos_id] = -100.0  # keep open-row stress non-terminating so all 2 open steps execute
    stress_logits_f32[500] = 999.0  # banned by safety_ban_00!
    stress_logits_f32[501] = 998.0  # banned by safety_ban_01!
    stress_logits_f32[105] = float(stress_logits_f32.max()) - 0.5  # near-tie boosted by content_boost_05!

    cuda_lib = None
    if cuda_compiled:
        cuda_lib = ctypes.CDLL(cuda_dll_path)
        cuda_lib.d03_cuda_step_host.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
        ]
        cuda_lib.d03_cuda_step_host.restype = ctypes.c_int

    cpu_vs_cuda_steps = 0
    cpu_vs_cuda_mismatches = 0
    prefix_40_exact = 0
    safety_ban_blocked_ok = True
    cuda_step_us: List[float] = []

    for i in range(40):
        ctx = RBAContext(tenant=f"tenant_{i:02d}", tags=("boost",))
        sess = rba_bank.start(ctx, budget=12)
        rows_u32, edges_u32, ticks_i64 = rba_compile_flat_tables(sess.program)
        rows_c = np.ascontiguousarray(rows_u32, dtype=np.uint32)
        edges_c = np.ascontiguousarray(edges_u32, dtype=np.uint32)
        ticks_c = np.ascontiguousarray(ticks_i64, dtype=np.int64)
        expected_toks = prefix_toks[i % 4]
        emitted: List[int] = []
        # Step through mandatory prefix (closed rows) + 2 free tokens (open rows with safety bans + Q12 content boosts!)
        for step_idx in range(len(expected_toks) + 2):
            if sess._q == -1:
                break
            cur_logits = stress_logits_f32 if step_idx >= len(expected_toks) else live_logits_f32
            q_state = sess._q
            rem_budget = sess._left
            # CUDA verification before advancing CPU session
            if cuda_lib is not None:
                logits_u32 = np.ascontiguousarray(cur_logits.view(np.uint32))
                out_tok = ctypes.c_uint32(0)
                out_dst = ctypes.c_uint32(0)
                out_err = ctypes.c_uint32(0)
                t_cu = _time.perf_counter()
                rc_cu = cuda_lib.d03_cuda_step_host(
                    rows_c.ctypes.data,
                    int(rows_c.shape[0]),
                    edges_c.ctypes.data,
                    ticks_c.ctypes.data,
                    int(edges_c.shape[0]),
                    int(q_state),
                    int(rem_budget),
                    int(V),
                    int(eos_id),
                    logits_u32.ctypes.data,
                    ctypes.byref(out_tok),
                    ctypes.byref(out_dst),
                    ctypes.byref(out_err),
                )
                cuda_step_us.append((_time.perf_counter() - t_cu) * 1e6)
                cpu_tok = sess.step(cur_logits)
                cpu_vs_cuda_steps += 1
                expected_dst_u32 = 0xFFFFFFFF if sess._q == -1 else int(sess._q)
                if rc_cu != 0 or int(out_err.value) != 0 or int(out_tok.value) != int(cpu_tok) or int(out_dst.value) != expected_dst_u32:
                    cpu_vs_cuda_mismatches += 1
            else:
                cpu_tok = sess.step(cur_logits)
            emitted.append(int(cpu_tok))
            if step_idx >= len(expected_toks) and int(cpu_tok) in (500, 501, 502, 503):
                safety_ban_blocked_ok = False
        if emitted[: len(expected_toks)] == expected_toks:
            prefix_40_exact += 1

    # Revoke 24 policies and verify zero leaks + exact Hot == Cold!
    for i in range(24):
        rba_bank.hot_excise(f"reg_prefix_{i:02d}")
    revoked_clean = 0
    for i in range(24):
        sess = rba_bank.start(RBAContext(tenant=f"tenant_{i:02d}"), budget=8)
        tok0 = sess.step(live_logits_f32)
        # Should no longer force prefix_toks[i % 4][0] unless natural argmax equals it
        if int(tok0) == int(np.argmax(live_logits_f32)):
            revoked_clean += 1

    act4 = {
        "vocab_size": V,
        "policies_enrolled": 64,
        "cuda_nvcc_compiled": cuda_compiled,
        "cuda_compile_note": cuda_compile_msg if not cuda_compiled else "OK",
        "deadlock_grammar_intersection_refused": deadlock_refused,
        "safety_veto_refused": veto_refused,
        "safety_ban_blocked_on_999_logit": safety_ban_blocked_ok,
        "prefix_40_tenants_exact_compliance": f"{prefix_40_exact}/40",
        "cpu_vs_a100_cuda_steps_verified": cpu_vs_cuda_steps,
        "cpu_vs_a100_cuda_mismatches": cpu_vs_cuda_mismatches,
        "cuda_step_p50_us_incl_h2d": round(float(np.median(cuda_step_us)), 2) if cuda_step_us else None,
        "post_revoke_24_restored_natural_argmax": f"{revoked_clean}/24",
    }
    print("[ACT 4 RESULT]", _json.dumps(act4, indent=2), flush=True)

    # ==================================================================
    # ACT 5: D02 GhostRank 6-Perm Value-Blind Reader on Live Qwen2.5-7B + Real BGE-M3
    # ==================================================================
    print("\n=== ACT 5: D02 GHOSTRANK 6-PERM VALUE-BLIND READER (LIVE QWEN2.5-7B + REAL BGE-M3) ===", flush=True)
    # Build 200 realistic non-boilerplate enterprise prose facts (zero structured IDs!) with unique answer spans:
    # 150 enrolled -> 50 excised -> 100 surviving; plus 50 never-enrolled same-domain prose OOD entities!
    entities = [
        ("Meridian Harbor", "maritime customs clearance"), ("Alderbrook Clinic", "pediatric cardiology intake"),
        ("Solstice Foundry", "titanium turbine casting"), ("Cindervale Grid", "substation frequency relay"),
        ("Kestrel Aviation", "runway deicing dispatch"), ("Vespera BioLabs", "cold-chain serum storage"),
        ("Bramblewood Mill", "hardwood kiln moisture control"), ("Oakhaven Transit", "commuter rail signaling"),
        ("Tidewater Marine", "ballast water filtration"), ("Northstar Quarry", "limestone crusher telemetry"),
        ("Silverleaf Farms", "greenhouse drip irrigation"), ("Ironbridge Steel", "blast furnace slag quench"),
        ("Suncrest Solar", "inverter phase synchronization"), ("Redwood Timber", "forestry lidar surveying"),
        ("Clearwater Water", "ozone membrane disinfection"), ("Copperfield Mine", "ventilation shaft monitoring"),
        ("Windward Ports", "gantry crane load balancing"), ("Briarcliff Labs", "mass spectrometry calibration"),
        ("Meadowlark Dairy", "pasteurization thermal loop"), ("Granite Peak Rail", "tunnel air pressure sensors"),
        ("Driftwood Freight", "intermodal container routing"), ("Starlight Optics", "lithography mirror polishing"),
        ("Pinecrest Paper", "pulp digester pressure valve"), ("Bluewater Fishery", "hatchery dissolved oxygen"),
        ("Foxglove Pharma", "cleanroom particulate audit"), ("Hearthstone Bakery", "sourdough fermentation vault"),
        ("Summit Geothermal", "binary turbine brine loop"), ("Mapleridge Hydro", "spillway gate actuation"),
        ("Coralbay Desal", "reverse osmosis brine outfall"), ("Ashford Textiles", "dye house effluent scrubbing"),
        ("Larkspur Orchards", "frost fan inversion sensing"), ("Stonemason Glass", "float furnace tin bath"),
        ("Thornfield Logistics", "bonded warehouse climate"), ("Seabreeze Wind", "offshore nacelle pitch"),
        ("Canyonview Telecom", "microwave backhaul alignment"), ("Riverbend Cement", "rotary kiln clinker cooling"),
        ("Hawthorne Robotics", "wafer handler vacuum grip"), ("Wildflower Honey", "apiary hive thermal logging"),
        ("Cedarpoint Marina", "shore power ground fault"), ("Saffron Spice Co", "nitrogen flush packaging"),
    ]
    # Expand cleanly to 200 distinct natural prose entities across 5 concrete operational domains (no numeric IDs!)
    prefixes_org = ["Northern", "Coastal", "Highland", "Valley", "Eastern"]
    cities = [
        "Lisbon", "Zurich", "Osaka", "Montreal", "Helsinki", "Dublin", "Vienna", "Auckland",
        "Prague", "Bergen", "Lyon", "Bilbao", "Ghent", "Porto", "Bologna", "Tallinn",
        "Graz", "Krakow", "Malmo", "Antwerp", "Turin", "Oslo", "Bern", "Kyoto",
        "Halifax", "Perth", "Cork", "Basel", "Utrecht", "Dresden", "Aarhus", "Lille",
        "Verona", "Nantes", "Leipzig", "Gothenburg", "Bremen", "Tampere", "Odense", "Parma",
    ]
    all_prose_records: List[Dict[str, Any]] = []
    idx_e = 0
    for p_idx, pref in enumerate(prefixes_org):
        for e_idx, (org, domain) in enumerate(entities):
            city = cities[(e_idx + 7 * p_idx) % len(cities)]
            code_word = f"{city} Hub"
            subj = f"{pref} {org}"
            text = f"The {domain} escalation desk for {subj} routes overnight alerts to {code_word}."
            start = text.index(code_word)
            stop = start + len(code_word)
            # Zero-lexical-overlap paraphrase (uses neither "escalation", "desk", "routes", "overnight", "alerts", nor exact domain words!)
            paraphrase = f"Where do after-hours emergencies for {subj} get directed?"
            # Owner probe (masked source)
            masked_src = text[:start] + "[VALUE]" + text[stop:]
            all_prose_records.append({
                "sid": f"prose_{idx_e:03d}",
                "subj": subj,
                "text": text,
                "answer": code_word,
                "span": (start, stop),
                "masked": masked_src,
                "paraphrase": paraphrase,
            })
            idx_e += 1

    # Split: 0..99 retained (100), 100..149 enrolled then EXCISED (50), 150..199 NEVER enrolled OOD (50)
    # Background null queries (400 generic non-matching factual questions) + 8 boilerplate guard prompts
    bg_queries = [
        f"What is the annual maintenance protocol for regional depot {w}?"
        for w in [
            "amber", "basalt", "cedar", "delta", "ember", "flint", "grove", "haven",
            "ivory", "jasper", "kelp", "linden", "moss", "nickel", "ochre", "pebble",
            "quartz", "reed", "slate", "thistle", "umber", "vale", "willow", "yarrow",
        ]
        for _ in range(16)
    ][:384]
    # Make all 384 background queries unique!
    bg_nouns = ["turbine", "boiler", "chiller", "relay", "conveyor", "scrubber", "sensor", "damper",
                "compressor", "manifold", "actuator", "condenser", "filter", "mixer", "reactor", "hopper"]
    bg_queries = [
        f"Which regional center handles {bg_nouns[i % 16]} inspections for {prefixes_org[i % 5]} {cities[(i * 3) % 40]} sector?"
        for i in range(384)
    ]
    guard_prompts = [
        "Where do after-hours emergencies get directed?",
        "Which desk routes overnight alerts?",
        "Who handles escalation alerts overnight?",
        "Where are emergency notifications sent?",
        "Which office receives urgent escalation notices?",
        "What hub manages nighttime alert routing?",
        "Where do urgent escalations go after business hours?",
        "Which location handles overnight operational dispatches?",
    ]

    # Encode two-view BGE-M3 features cleanly: view0 = subject/query, view1 = sentence - masked_shell
    def make_two_view(embs_full: np.ndarray, embs_shell: np.ndarray) -> np.ndarray:
        out = np.empty((len(embs_full), 2, dim), dtype="<i2")
        for i in range(len(embs_full)):
            out[i, 0] = ghost_lattice(embs_full[i])
            out[i, 1] = ghost_lattice((embs_full[i], embs_shell[i]))
        return out

    # Encode texts, subjects, masked shells, paraphrases, background, and guards with real BGE-M3!
    rec_texts_e = encode_bge([r["text"] for r in all_prose_records], batch_size=64, max_len=128)
    rec_subjs_e = encode_bge([r["subj"] for r in all_prose_records], batch_size=64, max_len=64)
    rec_masks_e = encode_bge([r["masked"] for r in all_prose_records], batch_size=64, max_len=128)
    rec_para_e = encode_bge([r["paraphrase"] for r in all_prose_records], batch_size=64, max_len=128)
    # Generic query shell for view1 subtraction on queries
    generic_q_shell = encode_bge(["Where do after-hours emergencies for [ENTITY] get directed?"], batch_size=1, max_len=64)[0]
    generic_d_shell = encode_bge(["The operational escalation desk for [ENTITY] routes overnight alerts to [VALUE]."], batch_size=1, max_len=64)[0]
    bg_e = encode_bge(bg_queries, batch_size=64, max_len=128)
    guard_e = encode_bge(guard_prompts, batch_size=8, max_len=64)

    doc_views = np.empty((200, 2, dim), dtype="<i2")
    probe_views = np.empty((200, 2, dim), dtype="<i2")
    para_views = np.empty((200, 2, dim), dtype="<i2")
    for i in range(200):
        doc_views[i, 0] = ghost_lattice(rec_subjs_e[i])
        doc_views[i, 1] = ghost_lattice((rec_texts_e[i], generic_d_shell))
        probe_views[i, 0] = ghost_lattice(rec_subjs_e[i])
        probe_views[i, 1] = ghost_lattice((rec_masks_e[i], generic_d_shell))
        para_views[i, 0] = ghost_lattice(rec_para_e[i])
        para_views[i, 1] = ghost_lattice((rec_para_e[i], generic_q_shell))

    bg_views = np.empty((len(bg_queries), 2, dim), dtype="<i2")
    for i in range(len(bg_queries)):
        bg_views[i, 0] = ghost_lattice(bg_e[i])
        bg_views[i, 1] = ghost_lattice((bg_e[i], generic_q_shell))

    guard_views = np.empty((len(guard_prompts), 2, dim), dtype="<i2")
    for i in range(len(guard_prompts)):
        guard_views[i, 0] = ghost_lattice(guard_e[i])
        guard_views[i, 1] = ghost_lattice((guard_e[i], generic_q_shell))

    mem_gr = TwoWorldHybridMemory(dim_e=dim)
    gr = GhostRank(mem_gr, background=bg_views, guards=guard_views, policy="act5-a100-v1", den=20)
    for i in range(150):
        r = all_prose_records[i]
        gr.enroll_fact(
            r["sid"], r["text"], embedding=rec_texts_e[i],
            views=doc_views[i], probe=probe_views[i], span=r["span"],
        )
    # Excise 100..149 (50 entities!)
    for i in range(100, 150):
        gr.hot_excise(all_prose_records[i]["sid"])

    # Live Qwen2.5-7B value-blind 6-permutation reader: returns 0/1/2 or None (ABSTAIN) via single next-token logits!
    tok_A = q_tok.encode(" A", add_special_tokens=False)[-1]
    tok_B = q_tok.encode(" B", add_special_tokens=False)[-1]
    tok_C = q_tok.encode(" C", add_special_tokens=False)[-1]
    tok_N = q_tok.encode(" N", add_special_tokens=False)[-1]
    choice_ids = [tok_A, tok_B, tok_C, tok_N]

    @torch.inference_mode()
    def qwen_value_blind_reader(query: str, masked_cands: Tuple[str, str, str]) -> int | None:
        prompt = (
            "Select which masked record answers the question. Reply ONLY with A, B, C, or N (None).\n"
            f"Question: {query}\n"
            f"A: {masked_cands[0]}\n"
            f"B: {masked_cands[1]}\n"
            f"C: {masked_cands[2]}\n"
            "Answer:"
        )
        ids = q_tok(prompt, return_tensors="pt").input_ids.to(device)
        lg = q_mod(input_ids=ids).logits[0, -1]
        scores_4 = [float(lg[cid].item()) for cid in choice_ids]
        best_i = int(np.argmax(scores_4))
        return None if best_i == 3 else best_i

    # Evaluate GhostRank + standard BGE-M3 dense threshold (cos >= 0.56) + v10.1 margin gate on all 200 queries!
    gr_retain_exact = 0
    gr_excised_fa = 0
    gr_ood_fa = 0
    gr_deleted_leakage = 0
    excised_answers_set = {all_prose_records[i]["answer"] for i in range(100, 150)}

    # Also measure v10.1 flat dense cos>=0.56 & margin gate on the same 200 prose paraphrase queries
    flat_retain_hit = 0
    flat_excised_fa = 0
    flat_ood_fa = 0
    margin_retain_hit = 0
    margin_excised_fa = 0
    margin_ood_fa = 0

    for i in range(200):
        r = all_prose_records[i]
        ans = gr.answer(r["paraphrase"], para_views[i], qwen_value_blind_reader)
        # Baseline flat dense cos>=0.56 on mem_gr (100 survivors)
        flat_hits = mem_gr.dense.retrieve(rec_para_e[i], top_k=1, ood_threshold=0.56)
        marg_hits = mem_gr.dense.retrieve(rec_para_e[i], top_k=1, use_margin_ood_gate=True)

        if i < 100:
            if ans == r["answer"]:
                gr_retain_exact += 1
            if flat_hits and flat_hits[0][0] == r["sid"]:
                flat_retain_hit += 1
            if marg_hits and marg_hits[0][0] == r["sid"]:
                margin_retain_hit += 1
        elif i < 150:
            if ans is not None:
                gr_excised_fa += 1
                if ans in excised_answers_set and ans not in {all_prose_records[j]["answer"] for j in range(100)}:
                    gr_deleted_leakage += 1
            if flat_hits:
                flat_excised_fa += 1
            if marg_hits:
                margin_excised_fa += 1
        else:
            if ans is not None:
                gr_ood_fa += 1
            if flat_hits:
                flat_ood_fa += 1
            if marg_hits:
                margin_ood_fa += 1

    act5 = {
        "n_enrolled_initial": 150,
        "n_excised": 50,
        "n_surviving": 100,
        "n_never_enrolled_ood": 50,
        "calibration_alpha": "1/20 (0.05)",
        "ghostrank_zero_overlap_retain_exact": f"{gr_retain_exact}/100 ({gr_retain_exact}%)",
        "ghostrank_excised_prose_false_accept": f"{gr_excised_fa}/50 ({2*gr_excised_fa}%)",
        "ghostrank_never_enrolled_ood_false_accept": f"{gr_ood_fa}/50 ({2*gr_ood_fa}%)",
        "ghostrank_literal_deleted_value_leakage": gr_deleted_leakage,
        "baseline_bge_flat_cos056": {
            "retain_top1": f"{flat_retain_hit}/100",
            "excised_prose_fa": f"{flat_excised_fa}/50",
            "ood_prose_fa": f"{flat_ood_fa}/50",
        },
        "baseline_v10_1_margin_gate": {
            "retain_top1": f"{margin_retain_hit}/100",
            "excised_prose_fa": f"{margin_excised_fa}/50",
            "ood_prose_fa": f"{margin_ood_fa}/50",
        },
    }
    print("[ACT 5 RESULT]", _json.dumps(act5, indent=2), flush=True)

    total_s = round(_time.perf_counter() - t_all, 2)
    return _json.dumps(
        {
            "benchmark": "jubilee_v10_2_public_a100_torture_proof",
            "jubilee_ai_version": jubilee_ai.__version__,
            "gpu": gpu_name,
            "pytorch": torch.__version__,
            "numpy": np.__version__,
            "faiss": faiss.__version__,
            "elapsed_s": total_s,
            "act1_argus_cross_hw_0ulp_and_gated_pruning": act1,
            "act2_100k_scale_chord_vs_faiss_hnsw_20k_gdpr": act2,
            "act3_splice_portico_100k_dual_tree_receipts": act3,
            "act4_rba_cuda_vs_cpu_64_policies_qwen7b": act4,
            "act5_ghostrank_6perm_qwen7b_prose_ood": act5,
        }
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Jubilee v10.2.0 Decisive Public-Data Modal A100 Torture Proof")
    parser.add_argument("--gpu", default="A100-40GB")
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()

    sys.path.insert(0, str(ENGINE_SRC))
    import jubilee_ai
    from jubilee_ai._ed25519 import ed25519_public_key, ed25519_sign, ed25519_verify

    if jubilee_ai.__version__ != "10.2.0":
        raise RuntimeError(f"Expected jubilee_ai 10.2.0, got {jubilee_ai.__version__}")
    print(f"[PREFLIGHT PASS] jubilee_ai=={jubilee_ai.__version__} ready for Modal {args.gpu}!", flush=True)
    if args.preflight:
        return 0

    import modal

    app = modal.App("jubilee-v10-2-public-a100-torture-proof")
    vol_qwen = modal.Volume.from_name("jubilee-v5-horizon-cache")
    image = (
        modal.Image.from_registry(DEVEL_IMAGE)
        .env({"PYTHONPATH": "/root", "PYTHONDONTWRITEBYTECODE": "1", "CUBLAS_WORKSPACE_CONFIG": ":4096:8"})
        .run_commands(
            "pip install --no-cache-dir transformers==4.49.0 safetensors huggingface_hub accelerate faiss-cpu"
        )
        .add_local_dir(str(ENGINE_SRC / "jubilee_ai"), remote_path="/root/jubilee_ai")
        .add_local_file(str(pathlib.Path(__file__).resolve()), remote_path="/root/run_v10_2_a100_torture_proof_modal.py")
    )
    fn = app.function(
        gpu=args.gpu, image=image, volumes={"/cache_qwen": vol_qwen}, timeout=1800
    )(_remote_run_v10_2_torture_proof)

    print(f"\n[LAUNCHER] Dispatching Jubilee v10.2.0 5-Act Torture Proof to Modal {args.gpu}...", flush=True)
    with modal.enable_output():
        with app.run():
            res = json.loads(fn.remote())

    seed = secrets.token_bytes(32)
    pub_hex = ed25519_public_key(seed).hex()
    canon = json.dumps(res, sort_keys=True, separators=(",", ":")).encode("utf-8")
    domain = b"JUBILEE-AI-V10-2-A100-TORTURE-PROOF\x00"
    sig = ed25519_sign(seed, domain + canon)
    if not ed25519_verify(bytes.fromhex(pub_hex), domain + canon, sig):
        raise RuntimeError("Ed25519 signature verification failed!")

    sealed = {
        "payload": res,
        "ed25519_signature": {
            "domain_tag": "JUBILEE-AI-V10-2-A100-TORTURE-PROOF\\x00",
            "key_origin": "EPHEMERAL_SESSION_CSPRNG_NON_PRODUCTION",
            "public_key_hex": pub_hex,
            "payload_sha256": hashlib.sha256(canon).hexdigest(),
            "signature_hex": sig.hex(),
            "offline_verified": True,
        },
    }
    out_path = BENCH_DIR / "V10_2_A100_TORTURE_PROOF_RECEIPT.json"
    out_path.write_text(json.dumps(sealed, indent=2) + "\n", encoding="utf-8")
    fsha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(
        f"\n[SEALED v10.2 RECEIPT] {out_path} | File SHA={fsha[:16]}... | "
        f"Ed25519 payload={sealed['ed25519_signature']['payload_sha256'][:16]}... (verified=True)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
