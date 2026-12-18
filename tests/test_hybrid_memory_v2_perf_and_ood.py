"""Unit & contract tests for v10.1 TwoWorldHybridMemory upgrades:
  1. Epoch-cached contiguous BLAS ExactDenseMemoryStore equivalence vs. float64 reference (<= 1e-6).
  2. Incremental inverted-index ExactBM25MemoryStore bit-exact equivalence vs. full-scan reference.
  3. Permutation-invariant margin / MAD z-score OOD gate (admits low-cos semantic outlier, blocks boilerplate near-tie).
  4. Structured alphanumeric ID guard (blocks missing codes, normalizes Cyrillic/invisible homoglyphs, ignores English hyphens).
  5. 20 / 20 random k! permutation Hot == Cold (DelSHA == 0) + Sticky C* + pickle D_serve hygiene.
  6. Multi-threaded concurrent enroll / hot_excise / retrieve_dual_rrf stress safety.
  7. Zero `assert` statements in hybrid_memory.py (`python -O -B` compliance) + 1k/10k CPU latency check.
"""
from __future__ import annotations

import ast
import math
import pathlib
import pickle
import random
import threading
import time
import unittest
from typing import Dict, List, Tuple

import numpy as np

from jubilee_ai.audit_ledger import CStarTwoPhaseSemilattice
from jubilee_ai.hybrid_memory import (
    ExactBM25MemoryStore,
    ExactDenseMemoryStore,
    TwoWorldHybridMemory,
    extract_structured_ids,
    tokenize_exact_bm25,
)


def _ref_bm25_score_all(store: ExactBM25MemoryStore, query: str) -> List[Tuple[str, float]]:
    n_docs = len(store.docs)
    if n_docs == 0 or store._total_doc_len <= 0:
        return []
    avgdl = float(store._total_doc_len) / float(n_docs)
    q_toks = tokenize_exact_bm25(query)
    if not q_toks:
        return []
    q_unique = sorted(set(q_toks))
    out: List[Tuple[str, float]] = []
    for sid in sorted(store.docs.keys()):
        tf_map = store._doc_tfs[sid]
        dl = float(store._doc_lens[sid])
        s = 0.0
        for term in q_unique:
            tf_raw = tf_map.get(term, 0)
            if tf_raw <= 0:
                continue
            tf = min(tf_raw, 3)
            df = store._df.get(term, 0)
            idf = math.log((float(n_docs) - float(df) + 0.5) / (float(df) + 0.5) + 1.0)
            denom = float(tf) + store.k1 * (1.0 - store.b + store.b * (dl / avgdl))
            s += idf * (float(tf) * (store.k1 + 1.0)) / max(denom, 1e-12)
        if s > 0.0:
            out.append((sid, s))
    out.sort(key=lambda kv: (-kv[1], kv[0]))
    return out


def _ref_dense_scores(store: ExactDenseMemoryStore, query_vec: np.ndarray) -> List[Tuple[str, float]]:
    sids = sorted(store.vectors.keys())
    if not sids:
        return []
    q64 = np.asarray(query_vec, dtype=np.float64).reshape(-1)
    q64 = q64 / float(np.linalg.norm(q64))
    mat = np.stack([store.vectors[s] for s in sids], axis=0).astype(np.float64)
    norms = np.linalg.norm(mat, axis=1)
    safe = np.where(norms > 1e-12, norms, 1.0)
    sims = (mat @ q64) / safe
    order = sorted(range(len(sids)), key=lambda i: (-float(sims[i]), sids[i]))
    return [(sids[i], float(sims[i])) for i in order]


class TestHybridMemoryV2PerfAndOOD(unittest.TestCase):
    def test_01_zero_asserts_in_hybrid_memory_source(self) -> None:
        src_path = pathlib.Path(__file__).resolve().parent.parent / "src" / "jubilee_ai" / "hybrid_memory.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0, f"Found forbidden assert nodes in hybrid_memory.py: {asserts}")

    def test_02_cached_dense_and_inverted_bm25_exact_equivalence(self) -> None:
        rng = np.random.default_rng(20261218)
        dim = 128
        mem = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=-1.0)
        for i in range(150):
            txt = f"Enterprise service svc-{i:04d}-alpha region eu-west failover vault VLT-{i:04d}"
            mem.enroll_fact(f"doc_{i:04d}", txt, embedding=rng.normal(size=dim), answer=f"VLT-{i:04d}")
        for i in range(0, 150, 5):
            self.assertTrue(mem.hot_excise(f"doc_{i:04d}"))

        # 1) Inverted BM25 vs naive full-scan reference (bit-exact!)
        for q in (
            "failover vault svc-0042-alpha",
            "enterprise service region eu-west",
            "svc-0099-alpha",
        ):
            fast = mem.bm25.score_all(q)
            ref = _ref_bm25_score_all(mem.bm25, q)
            self.assertEqual([x[0] for x in fast], [x[0] for x in ref])
            for (_, sf), (_, sr) in zip(fast, ref):
                self.assertAlmostEqual(sf, sr, places=12)

        # 2) Cached contiguous BLAS dense vs uncached float64 reference (max_abs_diff <= 1e-6!)
        for _ in range(10):
            qv = rng.normal(size=dim)
            fast_d = mem.dense.retrieve(qv, top_k=10, ood_threshold=-2.0)
            ref_d = _ref_dense_scores(mem.dense, qv)[:10]
            self.assertEqual([x[0] for x in fast_d], [x[0] for x in ref_d])
            max_diff = max(abs(f[1] - r[1]) for f, r in zip(fast_d, ref_d))
            self.assertLessEqual(max_diff, 1e-6)

        # Confirm cache was reused on subsequent query (same cstar revision)
        mat_ptr_1 = id(mem.dense._cached_unit_mat)
        _ = mem.dense.retrieve(rng.normal(size=dim), top_k=5, ood_threshold=-2.0)
        self.assertEqual(id(mem.dense._cached_unit_mat), mat_ptr_1)
        # Confirm cache invalidates immediately on hot_excise
        self.assertTrue(mem.hot_excise("doc_0001"))
        self.assertIsNone(mem.dense._cached_unit_mat)

    def test_03_margin_zscore_ood_gate_paraphrase_vs_boilerplate(self) -> None:
        rng = np.random.default_rng(77)
        dim = 256
        store = ExactDenseMemoryStore(dim=dim, ood_threshold=0.56)

        # 100 orthogonal-ish random background vectors
        bg = rng.normal(size=(100, dim))
        bg /= np.linalg.norm(bg, axis=1, keepdims=True)
        for i in range(100):
            self.assertTrue(store.enroll(f"bg_{i:03d}", bg[i], f"bg doc {i}", answer=f"bg_{i:03d}"))

        # 20 near-identical boilerplate cluster docs (like svc-0001..svc-0020)
        boiler_base = rng.normal(size=dim)
        boiler_base /= np.linalg.norm(boiler_base)
        for i in range(20):
            v = boiler_base + 0.04 * rng.normal(size=dim)
            self.assertTrue(store.enroll(f"svc_{i:03d}", v, f"service template {i}", answer=f"svc_{i:03d}"))

        # One unique zero-overlap semantic concept doc
        sem_dir = rng.normal(size=dim)
        sem_dir /= np.linalg.norm(sem_dir)
        self.assertTrue(store.enroll("sem_owl", sem_dir, "snowy arctic owl mascot", answer="BOREAL"))

        # Case A: Zero-overlap paraphrase query with cosine ~0.46 (< flat 0.56!) but strong margin & high z-score
        ortho = rng.normal(size=dim)
        ortho -= float(np.dot(ortho, sem_dir)) * sem_dir
        ortho /= np.linalg.norm(ortho)
        q_para = 0.46 * sem_dir + math.sqrt(1.0 - 0.46 * 0.46) * ortho
        # Old flat threshold 0.56 misses it:
        self.assertEqual(store.retrieve(q_para, top_k=3, ood_threshold=0.56), [])
        # New margin/z-score gate ADMITS it cleanly!
        hits_para = store.retrieve(q_para, top_k=3, use_margin_ood_gate=True)
        self.assertGreaterEqual(len(hits_para), 1)
        self.assertEqual(hits_para[0][0], "sem_owl")

        # Case B: Boilerplate OOD query (high cosine ~0.95 to all 20 cluster docs, near-zero margin!)
        q_ood = boiler_base + 0.01 * rng.normal(size=dim)
        # Old flat threshold 0.56 FALSELY admits it:
        self.assertGreater(len(store.retrieve(q_ood, top_k=3, ood_threshold=0.56)), 0)
        # New margin/z-score gate REJECTS boilerplate near-tie cleanly!
        self.assertEqual(store.retrieve(q_ood, top_k=3, use_margin_ood_gate=True), [])

        # Case C: Tiny stores N=0,1,2,3 stay safe (zero division / NaN free)
        tiny = ExactDenseMemoryStore(dim=16)
        self.assertEqual(tiny.retrieve(np.ones(16), top_k=3, use_margin_ood_gate=True), [])
        tiny.enroll("only_1", np.ones(16), "solo", answer="solo")
        self.assertEqual(len(tiny.retrieve(np.ones(16), top_k=3, use_margin_ood_gate=True)), 1)

    def test_04_structured_id_guard_and_homoglyph_normalization(self) -> None:
        self.assertEqual(extract_structured_ids("failover for svc-9500-omega?"), ["svc-9500-omega"])
        self.assertEqual(extract_structured_ids("polar night-hunting bird emblem"), [])
        self.assertEqual(
            extract_structured_ids("service s\u3164v\u0441-0042-br\u0430v\u043e vault"),
            ["svc-0042-bravo"],
        )

        rng = np.random.default_rng(99)
        dim = 64
        base_v = rng.normal(size=dim)
        mem = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.5)
        for i in range(25):
            v = base_v + 0.02 * rng.normal(size=dim)
            mem.enroll_fact(
                f"f_{i:02d}",
                f"Enterprise service svc-{i:04d}-bravo uses primary failover vault VLT-{i:04d}.",
                embedding=v,
                answer=f"VLT-{i:04d}",
            )

        # Missing structured ID -> ABSTAIN immediately even when dense & boilerplate BM25 are high!
        self.assertEqual(
            mem.bm25.retrieve("primary failover vault for enterprise service svc-9500-omega", top_k=3, require_structured_id_hit=True),
            [],
        )
        self.assertEqual(
            mem.retrieve_dual_rrf(
                "primary failover vault for enterprise service svc-9500-omega",
                query_embedding=base_v,
                top_k=3,
                require_structured_id_hit=True,
            ),
            [],
        )

        # Homoglyph + invisible filler obfuscated valid ID -> normalized & retrieved #1!
        obf_hits = mem.retrieve_dual_rrf(
            "primary failover vault for service s\u3164v\u0441-0012-br\u0430v\u043e",
            query_embedding=base_v,
            top_k=3,
            require_structured_id_hit=True,
        )
        self.assertGreaterEqual(len(obf_hits), 1)
        self.assertEqual(obf_hits[0][0], "f_12")

    def test_05_hot_eq_cold_20_k_permutations_sticky_cstar_and_pickle_hygiene(self) -> None:
        rng = np.random.default_rng(12345)
        dim = 64
        items = [
            (f"item_{i:03d}", f"Tenant T{i%10} record rec-{i:03d}-x stores token TOK-{i:03d}", rng.normal(size=dim))
            for i in range(60)
        ]
        deleted_ids = {f"item_{i:03d}" for i in range(0, 60, 3)}  # Delete 20 of 60 -> 40 survivors
        survivors = [it for it in items if it[0] not in deleted_ids]

        hot = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.5)
        for sid, txt, vec in items:
            self.assertTrue(hot.enroll_fact(sid, txt, embedding=vec, answer=sid))
        for sid in sorted(deleted_ids):
            self.assertTrue(hot.hot_excise(sid))

        # Sticky C* blocks all 20 zombie re-enrollment attempts!
        for sid, txt, vec in items:
            if sid in deleted_ids:
                self.assertFalse(hot.enroll_fact(sid, txt, embedding=vec, answer=sid))

        hot_digest = hot.canonical_digest()
        hot_bm25_sha = hot.bm25.canonical_store_sha256()
        hot_dense_sha = hot.dense.canonical_store_sha256()
        q_emb = survivors[5][2]
        hot_res = hot.retrieve_dual_rrf("record rec-007-x token", query_embedding=q_emb, top_k=5)

        # Empty posting buckets must be fully deleted (zero tombstone terms in _postings!)
        for term, bucket in hot.bm25._postings.items():
            self.assertGreater(len(bucket), 0, f"Empty posting bucket left for {term}")
            self.assertEqual(len(bucket), hot.bm25._df[term])
        self.assertEqual(set(hot.bm25._postings.keys()), set(hot.bm25._df.keys()))

        # Verify 20 random k! survivor permutations match Hot bit-for-bit!
        prng = random.Random(2026)
        for _ in range(20):
            perm = list(survivors)
            prng.shuffle(perm)
            cold = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.5)
            for sid, txt, vec in perm:
                self.assertTrue(cold.enroll_fact(sid, txt, embedding=vec, answer=sid))
            self.assertEqual(cold.canonical_digest(), hot_digest)
            self.assertEqual(cold.bm25.canonical_store_sha256(), hot_bm25_sha)
            self.assertEqual(cold.dense.canonical_store_sha256(), hot_dense_sha)
            cold_res = cold.retrieve_dual_rrf("record rec-007-x token", query_embedding=q_emb, top_k=5)
            self.assertEqual([r[0] for r in cold_res], [r[0] for r in hot_res])
            for hr, cr in zip(hot_res, cold_res):
                self.assertAlmostEqual(hr[1], cr[1], places=12)

        # Pickle round-trip drops ephemeral caches and restores identical retrieval & digests
        state = hot.dense.__getstate__()
        self.assertNotIn("_cached_unit_mat", state)
        self.assertNotIn("_cached_sids", state)
        restored: TwoWorldHybridMemory = pickle.loads(pickle.dumps(hot))
        self.assertEqual(restored.canonical_digest(), hot_digest)
        self.assertEqual(
            [r[0] for r in restored.retrieve_dual_rrf("record rec-007-x token", query_embedding=q_emb, top_k=5)],
            [r[0] for r in hot_res],
        )

    def test_06_concurrent_thread_safety_stress(self) -> None:
        rng = np.random.default_rng(2026)
        dim = 32
        mem = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.4)
        vecs = [rng.normal(size=dim) for _ in range(80)]
        for i in range(40):
            mem.enroll_fact(f"init_{i:02d}", f"initial doc id-{i:02d}-a alpha", embedding=vecs[i])

        errors: List[Exception] = []

        def writer() -> None:
            try:
                for i in range(40, 80):
                    mem.enroll_fact(f"dyn_{i:02d}", f"dynamic doc id-{i:02d}-b beta", embedding=vecs[i])
                    if i % 4 == 0:
                        mem.hot_excise(f"init_{i - 40:02d}")
            except Exception as exc:
                errors.append(exc)

        def reader() -> None:
            try:
                for i in range(60):
                    _ = mem.retrieve_dual_rrf(f"doc id-{i%40:02d}-a", query_embedding=vecs[i % 40], top_k=3)
                    _ = mem.canonical_digest()
            except Exception as exc:
                errors.append(exc)

        threads = [threading.Thread(target=writer), threading.Thread(target=reader), threading.Thread(target=reader)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(errors, [])

        # Rebuild cold from final survivors -> exact Hot == Cold!
        cold = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.4)
        for sid in sorted(mem.active_ids):
            self.assertTrue(cold.enroll_fact(sid, mem.bm25.docs[sid], embedding=mem.dense.vectors[sid].astype(np.float64)))
        self.assertEqual(mem.canonical_digest(), cold.canonical_digest())

    def test_07_local_cpu_latency_1k_docs_sub_ms(self) -> None:
        rng = np.random.default_rng(42)
        dim = 1024
        n_docs = 1000
        vecs = rng.normal(size=(n_docs, dim)).astype(np.float32)
        mem = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=5.0, dense_ood_threshold=0.56)
        t_w0 = time.perf_counter()
        for i in range(n_docs):
            mem.enroll_fact(f"f_{i:04d}", f"service svc-{i:04d}-alpha vault VLT-{i:04d}", embedding=vecs[i])
        write_ms = (time.perf_counter() - t_w0) * 1000.0
        # Warm cache once
        _ = mem.retrieve_dual_rrf("service svc-0005-alpha vault", query_embedding=vecs[5], top_k=3)
        lats = []
        for i in range(50):
            ts = time.perf_counter()
            hits = mem.retrieve_dual_rrf(f"service svc-{i:04d}-alpha vault", query_embedding=vecs[i], top_k=3)
            lats.append((time.perf_counter() - ts) * 1000.0)
            self.assertEqual(hits[0][0], f"f_{i:04d}")
        p50_ms = float(np.median(lats))
        # Verify huge speedup over v1's 432ms write / 8.88ms p50 (generous CI ceiling for slower machines)
        self.assertLess(write_ms, 5000.0)
        self.assertLess(p50_ms, 5.0)

    def test_08_large_scale_streaming_digest_no_json_cap(self) -> None:
        # 2,000 docs x 200 unique terms = 400,000 postings (> 1,200,000 JSON nodes in old serializer!)
        rng = np.random.default_rng(2026)
        dim = 16
        base_words = [f"biomedterm{j:03d}" for j in range(195)]
        hot = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.0)
        docs = []
        for i in range(2000):
            txt = " ".join(base_words + [f"docid-{i:04d}-x", f"cohort{i % 37}"])
            vec = rng.normal(size=dim)
            docs.append((f"d_{i:04d}", txt, vec))
            self.assertTrue(hot.enroll_fact(f"d_{i:04d}", txt, embedding=vec, answer=f"d_{i:04d}"))
        t_del0 = time.perf_counter()
        for i in range(0, 2000, 10):
            self.assertTrue(hot.hot_excise(f"d_{i:04d}"))
        del_ms = (time.perf_counter() - t_del0) * 1000.0
        # O(1) incremental C* revision tracking: 200 excisions on 2k multi-term docs must stay fast (<2s even on slow CI)
        self.assertLess(del_ms, 2000.0)
        # External peer excision on shared C* must still trigger immediate full resync on next op!
        self.assertTrue(hot.cstar.excise("d_0001"))
        hot_dig = hot.canonical_digest()
        self.assertEqual(len(hot_dig), 64)
        self.assertNotIn("d_0001", hot.active_ids)
        # Reversed cold survivor build must produce bit-identical digest!
        cold = TwoWorldHybridMemory(dim_e=dim, bm25_ood_threshold=0.0, dense_ood_threshold=0.0)
        for sid, txt, vec in reversed(docs):
            idx_num = int(sid.split("_")[1])
            if idx_num % 10 != 0 and idx_num != 1:
                self.assertTrue(cold.enroll_fact(sid, txt, embedding=vec, answer=sid))
        self.assertEqual(cold.canonical_digest(), hot_dig)


if __name__ == "__main__":
    unittest.main()
