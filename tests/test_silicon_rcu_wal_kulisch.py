"""Contract Tests: Plane 5 (Wall 5 Silicon) —
  - C.1 Pinned Split-K=1 GEMM + Pinned RMSNorm + Fixed-Chunk Attention vs Unpinned Split-K=4 Control
  - C.2 Exact 320-bit (10-Limb) Kulisch Superaccumulator + TBIK Depth-3 (TP in {1,2,4,8})
  - C.3 ForkKV Selective KV Replay (0-byte mismatch vs cold prefill, plus contaminated t0+1 control)
  - C.4 3-Slot Lock-Free RCU Swap Pool vs 2-Slot Deadlock Obstruction
  - C.5 NVML Energy Anchor honest `[UNMEASURED - ABSTAIN]`
  - C.6 400-Cut (`4 phases x 100 cuts`) Real-Filesystem Atomic WAL Crash-Cut Dichotomy
  - NEG_01..NEG_05 Fail-Closed Receipt Auditor (5/5 adversarial triggers rejected!)
"""

from __future__ import annotations

import itertools
import platform
import sys
import unittest
from pathlib import Path
from typing import List, Optional, Tuple

import numpy as np

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai.audit_ledger import sha256_bytes
from jubilee_ai.silicon import (
    ABSTAIN_TOKEN,
    ForkKVCache,
    NvmlEnergyMonitor,
    ThreeSlotRCUPool,
    audit_silicon_receipt,
    compute_kernel_source_sha256,
    fork_and_replay_kv,
    fp32_to_kulisch_np,
    kulisch_add_np,
    kulisch_sum_sequence_np,
    kulisch_to_fp32_np,
    pinned_fixed_chunk_attention_np,
    pinned_gemm_splitk1_np,
    pinned_rmsnorm_np,
    run_atomic_wal_crash_cuts,
    run_neg_audit_suite,
    simulate_rcu_stress,
    tbik_reduce_kulisch_np,
    unpinned_splitk_control_gemm_np,
)


class TestSiliconRcuWalKulisch(unittest.TestCase):
    def test_c1_batch_invariance_splitk1_gemm_rmsnorm_attention(self) -> None:
        rng = np.random.default_rng(111)
        x_b8 = rng.normal(0.0, 1.0, size=(8, 64)).astype(np.float32)
        w = rng.normal(0.0, 0.5, size=(32, 64)).astype(np.float32)
        rms_w = rng.uniform(0.8, 1.4, size=(64,)).astype(np.float32)

        # Pinned Split-K=1 GEMM: B=1 vs mixed B=8 -> 0 bitwise mismatches!
        g1 = pinned_gemm_splitk1_np(x_b8[:1], w)
        g8 = pinned_gemm_splitk1_np(x_b8, w)[:1]
        np.testing.assert_array_equal(g1.view(np.uint32), g8.view(np.uint32))

        # Pinned RMSNorm: B=1 vs mixed B=8 -> 0 bitwise mismatches!
        r1 = pinned_rmsnorm_np(x_b8[:1], rms_w)
        r8 = pinned_rmsnorm_np(x_b8, rms_w)[:1]
        np.testing.assert_array_equal(r1.view(np.uint32), r8.view(np.uint32))

        # Pinned Fixed-Chunk Attention: B=1 vs B=4 -> 0 bitwise mismatches!
        q = rng.normal(0.0, 1.0, size=(4, 4, 3, 16)).astype(np.float32)
        k = rng.normal(0.0, 1.0, size=(4, 2, 10, 16)).astype(np.float32)
        v = rng.normal(0.0, 1.0, size=(4, 2, 10, 16)).astype(np.float32)
        pos = np.tile(np.array([[7, 8, 9]], dtype=np.int64), (4, 1))
        a1 = pinned_fixed_chunk_attention_np(q[:1], k[:1], v[:1], pos[:1], block_kv=4)
        a4 = pinned_fixed_chunk_attention_np(q, k, v, pos, block_kv=4)[:1]
        np.testing.assert_array_equal(a1.view(np.uint32), a4.view(np.uint32))

        # Positive control: unpinned Split-K=4 (B=1) vs Split-K=1 (B=8) MUST mismatch!
        u1 = unpinned_splitk_control_gemm_np(x_b8[:1], w, batch_size_hint=1)
        u8 = unpinned_splitk_control_gemm_np(x_b8, w, batch_size_hint=8)[:1]
        ctrl_mm = int(np.sum(u1.view(np.uint32) != u8.view(np.uint32)))
        self.assertGreater(ctrl_mm, 0)

    def test_c2_kulisch_320bit_identities_and_tbik_tp1_to_tp8(self) -> None:
        # 1. Exact catastrophic cancellation: 1e20 + 1.0 + (-1e20) == 1.0 (FP32 naive gives 0.0!)
        naive_f32 = (np.float32(1e20) + np.float32(1.0)) + np.float32(-1e20)
        self.assertEqual(float(naive_f32), 0.0)
        exact = kulisch_sum_sequence_np(
            [np.array([1e20], np.float32), np.array([1.0], np.float32), np.array([-1e20], np.float32)]
        )
        self.assertEqual(float(exact[0]), 1.0)

        # 2. Exact IEEE-754 RNE tie-to-even halfway rounding
        # 1.0 + 2^-24 (even LSB=0 -> rounds to 1.0); (1.0 + 2^-23) + 2^-24 (odd LSB=1 -> rounds to 1.0 + 2^-22)
        half_ulp = np.array([2.0 ** -24], np.float32)
        even_base = np.array([1.0], np.float32)
        odd_base = np.array([1.0 + 2.0 ** -23], np.float32)
        r_even = kulisch_to_fp32_np(kulisch_add_np(fp32_to_kulisch_np(even_base), fp32_to_kulisch_np(half_ulp)))
        r_odd = kulisch_to_fp32_np(kulisch_add_np(fp32_to_kulisch_np(odd_base), fp32_to_kulisch_np(half_ulp)))
        self.assertEqual(float(r_even[0]), 1.0)
        self.assertEqual(float(r_odd[0]), 1.0 + 2.0 ** -22)

        # 3. 100% permutation invariance across all 6 permutations of 3 extreme-exponent arrays
        rng = np.random.default_rng(222)
        arrs = [
            rng.normal(0.0, 1e6, size=32).astype(np.float32),
            rng.normal(0.0, 1e-3, size=32).astype(np.float32),
            rng.normal(0.0, 1e6, size=32).astype(np.float32),
        ]
        ref = kulisch_sum_sequence_np(arrs)
        for perm in itertools.permutations(arrs):
            np.testing.assert_array_equal(kulisch_sum_sequence_np(perm).view(np.uint32), ref.view(np.uint32))

        # 4. TBIK depth-3 TP invariance across TP in {1, 2, 4, 8}: 0 bitwise mismatches vs TP=1!
        leaves = [rng.normal(0.0, 1.0, size=(64,)).astype(np.float32) for _ in range(8)]
        tp1 = tbik_reduce_kulisch_np(leaves, tp=1)
        for tp in (2, 4, 8):
            out = tbik_reduce_kulisch_np(leaves, tp=tp)
            np.testing.assert_array_equal(out.view(np.uint32), tp1.view(np.uint32))

    def test_c3_forkkv_selective_replay_zero_byte_mismatch(self) -> None:
        rng = np.random.default_rng(333)
        vocab, d, n_h, n_kv, hd = 32, 16, 4, 2, 4
        emb = rng.normal(0.0, 0.5, size=(vocab, d)).astype(np.float32)
        wq = rng.normal(0.0, 0.3, size=(d, d)).astype(np.float32)
        wk = rng.normal(0.0, 0.3, size=(n_kv * hd, d)).astype(np.float32)
        wv = rng.normal(0.0, 0.3, size=(n_kv * hd, d)).astype(np.float32)
        wo = rng.normal(0.0, 0.3, size=(vocab, d)).astype(np.float32)
        rms_w = np.ones(d, dtype=np.float32)

        def forward_step(
            toks: np.ndarray,
            past: Optional[List[Tuple[np.ndarray, np.ndarray]]],
            pos0: int,
        ) -> Tuple[np.ndarray, List[Tuple[np.ndarray, np.ndarray]]]:
            bsz, t_len = toks.shape
            x = pinned_rmsnorm_np(emb[toks], rms_w)
            q = pinned_gemm_splitk1_np(x, wq, out_bf16=True).reshape(bsz, t_len, n_h, hd).transpose(0, 2, 1, 3)
            k = pinned_gemm_splitk1_np(x, wk, out_bf16=True).reshape(bsz, t_len, n_kv, hd).transpose(0, 2, 1, 3)
            v = pinned_gemm_splitk1_np(x, wv, out_bf16=True).reshape(bsz, t_len, n_kv, hd).transpose(0, 2, 1, 3)
            if past is not None:
                k_all = np.concatenate([past[0][0], k], axis=2)
                v_all = np.concatenate([past[0][1], v], axis=2)
            else:
                k_all, v_all = k, v
            q_pos = np.arange(pos0, pos0 + t_len, dtype=np.int64)[None, :].repeat(bsz, axis=0)
            attn = pinned_fixed_chunk_attention_np(q, k_all, v_all, q_pos, block_kv=4, out_bf16=True)
            h = attn.transpose(0, 2, 1, 3).reshape(bsz, t_len, d)
            logits = pinned_gemm_splitk1_np(h, wo, out_bf16=False)
            return logits, [(k_all, v_all)]

        # Original dirty prompt (contaminated at t0=4) vs clean prompt after excision at t0=4
        prefix = np.array([[1, 2, 3, 4]], dtype=np.int64)
        dirty_suffix = np.array([[29, 30, 31, 5, 6]], dtype=np.int64)
        clean_suffix = np.array([[7, 8, 9, 5, 6]], dtype=np.int64)
        dirty_full = np.concatenate([prefix, dirty_suffix], axis=1)
        clean_full = np.concatenate([prefix, clean_suffix], axis=1)

        _, dirty_kv = forward_step(dirty_full, None, 0)
        dirty_cache = ForkKVCache(layers=dirty_kv, token_ids=dirty_full)

        # ForkKV selective replay from t0=4
        hot_logits, hot_cache = fork_and_replay_kv(dirty_cache, 4, clean_suffix, forward_step)
        # Cold full prefill on clean_full
        cold_logits, cold_kv = forward_step(clean_full, None, 0)
        cold_cache = ForkKVCache(layers=cold_kv, token_ids=clean_full)

        # 0-byte KV SHA-256 and 0-bit logit mismatch!
        self.assertEqual(hot_cache.sha256(), cold_cache.sha256())
        np.testing.assert_array_equal(
            hot_logits[:, -1, :].view(np.uint32), cold_logits[:, -1, :].view(np.uint32)
        )

        # Positive control: skipping contaminated boundary t0 (replaying from t0+1=5) MUST fail!
        bad_logits, bad_cache = fork_and_replay_kv(dirty_cache, 5, clean_suffix[:, 1:], forward_step)
        self.assertNotEqual(bad_cache.sha256(), cold_cache.sha256())
        self.assertGreater(
            int(np.sum(bad_logits[:, -1, :].view(np.uint32) != cold_logits[:, -1, :].view(np.uint32))), 0
        )

    def test_c4_3slot_rcu_vs_2slot_deadlock(self) -> None:
        # 1. Direct API test: stalled reader on epoch 0 -> 3-slot commits epoch 1 & 2 cleanly!
        pool3: ThreeSlotRCUPool[str] = ThreeSlotRCUPool("epoch_0", n_slots=3)
        stalled = pool3.acquire_reader()
        self.assertEqual(pool3.stage_and_commit("epoch_1"), 1)
        self.assertEqual(pool3.stage_and_commit("epoch_2"), 2)
        self.assertEqual(stalled.payload, "epoch_0")
        pool3.release_reader(stalled)

        # 2-slot pool MUST suffer restage obstruction on epoch 2 while epoch 0 is pinned!
        pool2: ThreeSlotRCUPool[str] = ThreeSlotRCUPool("epoch_0", n_slots=2)
        stalled2 = pool2.acquire_reader()
        self.assertEqual(pool2.stage_and_commit("epoch_1"), 1)
        with self.assertRaises(RuntimeError):
            pool2.stage_and_commit("epoch_2")
        pool2.release_reader(stalled2)

        # 2. Randomized interleaving stress test (1,500 runs each)
        s3 = simulate_rcu_stress(n_slots=3, n_interleavings=1500, seed=401)
        s2 = simulate_rcu_stress(n_slots=2, n_interleavings=1500, seed=402)
        self.assertEqual(s3["poisoned_reads"], 0)
        self.assertEqual(s3["mixed_epoch_reads"], 0)
        self.assertEqual(s3["restage_obstructions"], 0)
        self.assertGreater(s2["restage_obstructions"], 0)

    def test_c6_400_cut_atomic_wal_crash_dichotomy(self) -> None:
        # Exact 4 phases x 100 cuts = 400 real-filesystem crash cuts!
        res = run_atomic_wal_crash_cuts(cuts_per_phase=100, control_cuts=100, seed=601)
        self.assertEqual(res["total_cuts"], 400)
        self.assertEqual(res["torn_states"], 0)
        self.assertEqual(res["lost_committed_txns"], 0)
        self.assertEqual(res["uncommitted_leaks"], 0)
        self.assertGreater(res["control_torn_states"], 0)
        self.assertEqual(res["status"], "PASS")

    def test_c5_nvml_abstain_and_neg_01_to_05_fail_closed_auditor(self) -> None:
        nvml = NvmlEnergyMonitor(enabled=False)
        c5 = nvml.snapshot_report()
        self.assertEqual(c5["status"], "UNMEASURED_ABSTAIN")
        self.assertEqual(c5["j_per_verified_test_gross"], ABSTAIN_TOKEN)

        manifest_sha = sha256_bytes(b"silicon_test_manifest")
        base_payload = {
            "manifest_sha256": manifest_sha,
            "epistemic_tag": "OFFLINE_SELF_VERIFICATION_CPU",
            "environment_anchors": {
                "python_version": platform.python_version(),
                "kernel_source_sha256": compute_kernel_source_sha256(),
            },
            "tests": {
                "c1": {
                    "status": "PASS",
                    "pinned_bitwise_mismatches": 0,
                    "control_bitwise_mismatches": 42,
                    "control_failed": True,
                },
                "c5": c5,
            },
        }
        clean_res = audit_silicon_receipt(base_payload, manifest_sha)
        self.assertEqual(clean_res["verdict"], "ACCEPT")

        # All 5 negative triggers NEG_01..NEG_05 MUST fail closed!
        neg = run_neg_audit_suite(base_payload, manifest_sha)
        self.assertEqual(neg["status"], "PASS")
        self.assertEqual(neg["passed_count"], 5)


if __name__ == "__main__":
    unittest.main()
