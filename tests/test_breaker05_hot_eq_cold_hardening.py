"""Breaker 05 Regression Hardening Suite — `Hot == Cold`, Two-World Isolation, Atomicity & Sticky C*.

Locks in every fix discovered by Hostile Red-Team Breaker 05 across all 11 stateful classes:
  1. `FrozenCodebookBucketIndex` exact indexed extremum heap (0 dead heap residue, bit-exact pickle).
  2. `HierarchicalPQCodebookIndex` swap-with-last compaction, capacity shrink, atomic `enroll`, bit-exact pickle.
  3. `DualViewCStarRouter` all-excised `Hot == Cold` SHA parity, atomic `enroll`, `D_audit` pickle stripping.
  4. Sticky `C*` guard enforcement even when `check_cstar=False` across Router / CompBank / DeepBank /
     Kleisli / `HuggingFaceGatedLoRAManager`, plus `CStarTwoPhaseSemilattice.join` idempotence/commutativity
     and ghost pre-excise default-role tombstoning.
  5. Strict partial-exception atomicity across `ContinualLLM`, `EvidenceGate`, `TwoWorldLedger`,
     `LifelongSleepEngine`, `DualViewCStarRouter`, and `DeepCompositionalBankV2`.
  6. `k!` 24-permutation invariance including IEEE-754 `active_osc_cert_nats` parity and `DeepCompositionalBankV2`
     cache cleanup on excision.
  7. `ThreeSlotRCUPool` physical `0xDEADBEEFCAFEBABE` canary buffer overwrite, released-guard payload detach,
     and fail-closed `can_stage()` preflight under 2 pinned readers.
  8. `ContinualLLM.verify_hot_eq_cold` hook non-hijack, orphan `basis_codecs` GC, `PinnedCausalTransformerBackend`
     interoperability, `OursGContinualEngine` 0-survivor RCU payload & ForkKV replay parity, and
     `HuggingFaceGatedLoRAManager.fit_skill` private eval-sidecar isolation.
"""

from __future__ import annotations

import itertools
import pickle
import struct
import sys
import unittest
from pathlib import Path
from typing import Any, List, Tuple

import numpy as np

import os as _os
_SRC = str(Path(__file__).resolve().parents[1] / "src")
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and _SRC not in sys.path:
    sys.path.insert(0, _SRC)

from jubilee_ai import (
    CANARY_WORD_U64,
    ContinualLLM,
    CStarTwoPhaseSemilattice,
    DeepCompositionalBankV2,
    DualViewCStarRouter,
    ExactCompositionalBank,
    ExactCompositionalSkill,
    ExactQuantized28LayerLoRASidecar,
    ExactZGramLedger,
    ForkKVCache,
    FrozenCodebookBucketIndex,
    Gated28LayerLoRASidecar,
    GenerativeLoRAConfig,
    GenerativeRoutingMode,
    HierarchicalPQCodebookIndex,
    HopSkill,
    HuggingFaceGatedLoRAManager,
    KleisliMultiHopEngine,
    LifelongSleepEngine,
    OursGContinualEngine,
    PinnedCausalTransformerBackend,
    RevocabilityTier,
    RootCredential,
    RouterConfig,
    SkillLane,
    SyntheticDemoBackend,
    ThreeSlotRCUPool,
    TwoWorldLedger,
    compile_p4_certified_quantized_lora_module,
    compress_skill_artifact,
    fit_dual_view_skill_slot,
    fit_frozen_classw_frame,
    gesb_z_compose_frame_coords,
    quantize_delta_z,
)


def _make_demo_datasets() -> dict[str, Tuple[List[Tuple[str, str]], List[Tuple[str, str]], List[str]]]:
    return {
        "skill_A": (
            [
                ("movie review stellar acting wonderful cinematography rating", " Positive"),
                ("film plot boring terrible dialogue awful pacing", " Negative"),
                ("director delivered masterpiece brilliant acting score", " Positive"),
                ("worst movie boring script disappointing ending", " Negative"),
                ("cinema photography outstanding joyful brilliant film", " Positive"),
                ("unwatchable dull acting terrible cinema waste", " Negative"),
            ],
            [
                ("wonderful cinematography stellar acting masterpiece", " Positive"),
                ("terrible movie boring script awful dialogue", " Negative"),
            ],
            [" Positive", " Negative"],
        ),
        "skill_B": (
            [
                ("format output schema json payload structured fields", " JSON"),
                ("render plain unstructured raw text paragraph", " Plain"),
                ("serialize dictionary keys json payload schema", " JSON"),
                ("emit raw sentence unstructured plain prose", " Plain"),
                ("return valid json schema structured object", " JSON"),
                ("output plain narrative text without braces", " Plain"),
            ],
            [
                ("structured json payload schema output fields", " JSON"),
                ("plain raw text unstructured prose sentence", " Plain"),
            ],
            [" JSON", " Plain"],
        ),
        "skill_C": (
            [
                ("clinical patient renal dosage protocol prescription", " Clinical"),
                ("casual garden watering sunlight flower petals", " General"),
                ("hospital dosage adjustment hepatic patient chart", " Clinical"),
                ("park picnic afternoon breeze green grass", " General"),
                ("medical prescription clinical dosage schedule", " Clinical"),
                ("sunny backyard lawn flowers weekend walk", " General"),
            ],
            [
                ("patient clinical dosage renal protocol", " Clinical"),
                ("garden flowers sunlight casual walk", " General"),
            ],
            [" Clinical", " General"],
        ),
        "skill_D": (
            [
                ("compile rust borrow checker lifetime mutable reference", " Systems"),
                ("bake sourdough bread flour yeast oven crust", " Cooking"),
                ("kernel memory allocator page table spinlock", " Systems"),
                ("simmer tomato soup basil garlic olive oil", " Cooking"),
                ("assembly register pipeline cache coherence lock", " Systems"),
                ("whisk butter sugar vanilla cake batter", " Cooking"),
            ],
            [
                ("rust borrow checker mutable reference compiler", " Systems"),
                ("bake bread flour yeast warm oven", " Cooking"),
            ],
            [" Systems", " Cooking"],
        ),
    }


def _make_synthetic_slots(dim_e: int = 32, dim_h: int = 32, n: int = 4) -> List[Any]:
    cfg = RouterConfig.compact_64kib(k_prototypes=3, subspace_k=4, subspace_folds=2)
    slots = []
    for idx in range(n):
        rng = np.random.default_rng(1000 + idx)
        base_e = np.zeros(dim_e, dtype=np.float64)
        base_e[(idx * 5) % dim_e : (idx * 5) % dim_e + 4] = 1.0
        base_h = np.zeros(dim_h, dtype=np.float64)
        base_h[(idx * 5) % dim_h : (idx * 5) % dim_h + 4] = 1.0
        E = base_e[None, :] + 0.05 * rng.normal(size=(10, dim_e))
        H = base_h[None, :] + 0.05 * rng.normal(size=(10, dim_h))
        sid = f"skill_{chr(65 + idx)}"
        slots.append(
            fit_dual_view_skill_slot(
                skill_id=sid,
                e_train=E,
                h_train=H,
                lane=SkillLane.CONTENT,
                role_key=f"role:{sid}",
                config=cfg,
            )
        )
    return slots


class TestBreaker05HotEqColdHardening(unittest.TestCase):
    def test_01_frozen_bucket_index_zero_dead_heap_residue_and_bit_exact_pickle(self) -> None:
        slots = _make_synthetic_slots(dim_e=32, dim_h=32, n=4)
        hot = FrozenCodebookBucketIndex(dim_e=32, branching=3, depth=2, proj_dim=8, seed=123)
        for sl in slots:
            hot.enroll(sl)
        self.assertTrue(hot.excise("skill_B"))
        self.assertTrue(hot.excise("skill_D"))

        # Every indexed heap across every node must have ZERO dead entries immediately after excise!
        for node in hot._nodes:
            for heap in [node.max_theta, node.min_floor, node.max_perp, *node.box_lo, *node.box_hi]:
                self.assertEqual(len(heap._heap), len(heap._live))
                self.assertEqual(len(heap._pos), len(heap._live))
                for _v, k in heap._heap:
                    self.assertNotIn(k, ("skill_B", "skill_D"))

        cold = FrozenCodebookBucketIndex(dim_e=32, branching=3, depth=2, proj_dim=8, seed=123)
        cold.enroll(slots[2])  # skill_C
        cold.enroll(slots[0])  # skill_A

        p_hot = pickle.dumps(hot)
        p_cold = pickle.dumps(cold)
        self.assertNotIn(b"skill_B", p_hot)
        self.assertNotIn(b"skill_D", p_hot)
        self.assertEqual(p_hot, p_cold)
        self.assertEqual(hot.canonical_digest(), cold.canonical_digest())

    def test_02_hierarchical_pq_compaction_shrink_and_bit_exact_pickle(self) -> None:
        slots = _make_synthetic_slots(dim_e=32, dim_h=32, n=4)
        hot = HierarchicalPQCodebookIndex(dim_e=32, n_trees=2, sub_dim=4, stage1_proj_dim=16, seed=77)
        for sl in slots:
            hot.enroll(sl)
        self.assertTrue(hot.excise("skill_B"))
        self.assertTrue(hot.excise("skill_D"))
        self.assertEqual(hot._high_row, 2)
        self.assertEqual(hot._free_rows, [])

        cold = HierarchicalPQCodebookIndex(dim_e=32, n_trees=2, sub_dim=4, stage1_proj_dim=16, seed=77)
        cold.enroll(slots[2])
        cold.enroll(slots[0])
        self.assertEqual(pickle.dumps(hot), pickle.dumps(cold))

        # Peak-capacity growth (260 > 256 -> 512) must shrink back cleanly to 256 on full excision!
        pq_peak = HierarchicalPQCodebookIndex(dim_e=32, n_trees=2, sub_dim=4, stage1_proj_dim=16, seed=77)
        pq_fresh = HierarchicalPQCodebookIndex(dim_e=32, n_trees=2, sub_dim=4, stage1_proj_dim=16, seed=77)
        for i in range(260):
            s_i = fit_dual_view_skill_slot(
                skill_id=f"bulk_{i:04d}",
                e_train=np.random.default_rng(5000 + i).normal(size=(6, 32)),
                h_train=np.random.default_rng(6000 + i).normal(size=(6, 32)),
                config=RouterConfig.compact_64kib(k_prototypes=2, subspace_k=2, subspace_folds=2),
            )
            pq_peak.enroll(s_i)
        self.assertGreater(pq_peak._mu_s1_f32.shape[0], 256)
        for i in range(260):
            self.assertTrue(pq_peak.excise(f"bulk_{i:04d}"))
        self.assertEqual(pq_peak._mu_s1_f32.shape[0], 256)
        self.assertEqual(pq_peak._high_row, 0)
        self.assertEqual(pq_peak._free_rows, [])
        self.assertEqual(pickle.dumps(pq_peak), pickle.dumps(pq_fresh))

    def test_03_dual_view_router_all_excised_hot_eq_cold_and_pickle_tombstone_strip(self) -> None:
        slots = _make_synthetic_slots(dim_e=32, dim_h=32, n=4)
        for backend in ("brute_force", "exact_bnb", "hierarchical_pq"):
            cfg = RouterConfig.compact_64kib(
                enable_bucket_index=(backend != "brute_force"),
                index_backend=backend,
                bucket_branching=3,
                bucket_depth=2,
                bucket_proj_dim=8,
                pq_n_trees=2,
                pq_sub_dim=4,
                pq_stage1_dim=16,
            )
            # All-excised Hot == Cold even when dim_e=None at init
            r_hot_empty = DualViewCStarRouter(config=cfg)
            r_cold_empty = DualViewCStarRouter(config=cfg)
            self.assertTrue(r_hot_empty.enroll(slots[0]))
            self.assertTrue(r_hot_empty.hot_excise("skill_A"))
            self.assertEqual(r_hot_empty.canonical_table_sha256(), r_cold_empty.canonical_table_sha256())

            # Partial excision -> pickle strips D_audit tombstones and matches reversed Cold bit-for-bit!
            r_hot = DualViewCStarRouter(config=cfg, dim_e=32)
            for sl in slots:
                self.assertTrue(r_hot.enroll(sl))
            self.assertTrue(r_hot.hot_excise("skill_B"))
            self.assertTrue(r_hot.hot_excise("skill_D"))

            r_cold = DualViewCStarRouter(config=cfg, dim_e=32)
            self.assertTrue(r_cold.enroll(slots[2]))
            self.assertTrue(r_cold.enroll(slots[0]))

            p_hot = pickle.dumps(r_hot)
            p_cold = pickle.dumps(r_cold)
            self.assertNotIn(b"skill_B", p_hot)
            self.assertNotIn(b"skill_D", p_hot)
            self.assertEqual(p_hot, p_cold)

    def test_04_sticky_cstar_guards_and_semilattice_algebra(self) -> None:
        slots = _make_synthetic_slots(dim_e=32, dim_h=32, n=2)
        victim_slot = slots[0]
        decoy_slot = fit_dual_view_skill_slot(
            skill_id="decoy_X",
            e_train=np.random.default_rng(77).normal(size=(8, 32)),
            h_train=np.random.default_rng(78).normal(size=(8, 32)),
            role_key="role:skill_A",
            config=RouterConfig.compact_64kib(k_prototypes=2, subspace_k=2, subspace_folds=2),
        )

        # 1. DualViewCStarRouter blocks check_cstar=False resurrection of victim or decoy
        rtr = DualViewCStarRouter(config=RouterConfig.compact_64kib(enable_bucket_index=False))
        self.assertTrue(rtr.enroll(victim_slot))
        self.assertFalse(rtr.enroll(decoy_slot))
        self.assertTrue(rtr.hot_excise("skill_A"))
        self.assertFalse(rtr.enroll(victim_slot, check_cstar=False))
        self.assertFalse(rtr.enroll(decoy_slot, check_cstar=False))
        self.assertEqual(list(rtr.active_slots.keys()), [])

        # 2. ExactCompositionalBank blocks check_cstar=False resurrection
        cb = ExactCompositionalBank(vocab_size=8)
        sk_v = ExactCompositionalSkill("v", SkillLane.CONTENT, lambda _q: np.zeros(8, dtype=np.int64), lambda _q: True, role_key="r0")
        sk_d = ExactCompositionalSkill("d", SkillLane.CONTENT, lambda _q: np.zeros(8, dtype=np.int64), lambda _q: True, role_key="r0")
        self.assertTrue(cb.enroll(sk_v))
        self.assertFalse(cb.enroll(sk_d))
        self.assertTrue(cb.hot_excise("v"))
        self.assertFalse(cb.enroll(sk_v, check_cstar=False))
        self.assertFalse(cb.enroll(sk_d, check_cstar=False))

        # 3. DeepCompositionalBankV2 blocks check_cstar=False resurrection
        fr = fit_frozen_classw_frame(np.random.default_rng(9).normal(size=(12, 16)), r_principal=4, tail_block_size=4)
        db = DeepCompositionalBankV2([fr, fr])
        sc_v = Gated28LayerLoRASidecar("v", d_in=16, d_out=16, num_layers=2, rank=2, seed=1)
        sc_d = Gated28LayerLoRASidecar("d", d_in=16, d_out=16, num_layers=2, rank=2, seed=2)
        self.assertTrue(db.enroll_sidecar(sc_v, role_key="r0"))
        self.assertFalse(db.enroll_sidecar(sc_d, role_key="r0"))
        self.assertTrue(db.hot_excise("v"))
        self.assertFalse(db.enroll_sidecar(sc_v, role_key="r0", check_cstar=False))
        self.assertFalse(db.enroll_sidecar(sc_d, role_key="r0", check_cstar=False))

        # 4. KleisliMultiHopEngine blocks graduated & tombstoned even with check_cstar=False
        ke: KleisliMultiHopEngine[int] = KleisliMultiHopEngine()
        hv = HopSkill("v", 1, lambda _s: True, lambda _s: 1.0, lambda s: s + 1, role_key="r0")
        hd = HopSkill("d", 2, lambda _s: True, lambda _s: 1.0, lambda s: s + 1, role_key="r0")
        self.assertTrue(ke.enroll(hv))
        self.assertFalse(ke.enroll(hd))
        ke.hot_excise("v")
        self.assertFalse(ke.enroll(hv, check_cstar=False))
        self.assertFalse(ke.enroll(hd, check_cstar=False))

        # 5. CStarTwoPhaseSemilattice: graduation idempotence, join commutativity, ghost role tombstone
        cs = CStarTwoPhaseSemilattice()
        self.assertEqual(cs.enroll("m1", role_key="r_v1"), (True, "ADMITTED"))
        self.assertTrue(cs.graduate_to_class_w("m1"))
        self.assertEqual(cs.join(cs).to_dict(), cs.to_dict())
        self.assertEqual(cs.enroll("m1", role_key="r_v2"), (False, "REJECT_ALREADY_GRADUATED_SKILL"))

        cs_a, cs_b = CStarTwoPhaseSemilattice(), CStarTwoPhaseSemilattice()
        cs_a.enroll("shared", role_key="role_alpha")
        cs_b.enroll("shared", role_key="role_zeta")
        self.assertEqual(cs_a.join(cs_b).to_dict(), cs_b.join(cs_a).to_dict())

        # F1.2: Excising a never-enrolled ghost tombstones the ghost skill ID itself,
        # WITHOUT illegally tombstoning an unowned synthetic role `skill_role:ghost_id`!
        cs_ghost = CStarTwoPhaseSemilattice()
        cs_ghost.excise("ghost_id")
        self.assertEqual(cs_ghost.enroll("ghost_id", role_key="r_any"), (False, "REJECT_TOMBSTONED_SKILL"))
        self.assertEqual(cs_ghost.enroll("decoy_g", role_key="skill_role:ghost_id"), (True, "ADMITTED"))
        self.assertTrue(cs_ghost.validate_invariants())

    def test_05_partial_exception_atomicity_zero_zombies(self) -> None:
        ds = _make_demo_datasets()
        trA, vaA, verbsA = ds["skill_A"]
        m = ContinualLLM.create_offline_demo(seed=42)

        # 5a. Bad lora_sidecar num_layers -> 0 partial writes, retry succeeds!
        bad_lora = Gated28LayerLoRASidecar("skill_A", d_in=64, d_out=64, num_layers=10, rank=4, seed=1)
        with self.assertRaises(ValueError):
            m.learn_skill("skill_A", trA, vaA, verbalizers=verbsA, lora_sidecar=bad_lora, pinned_epoch_id=88)
        self.assertEqual(list(m.heads.keys()), [])
        self.assertEqual(list(m.router.active_slots.keys()), [])
        self.assertEqual(list(m.ledger.cstar.active_skills), [])
        self.assertEqual(len(m.ledger.events), 0)
        self.assertNotIn(88, m.basis_codecs)

        # 5b. Pillar 6 Commit-Before-Reveal: failing evidence_eval_fn BURNS the alpha slot (killing
        # FWER exception-rollback grinding!) while leaving router/heads/ledger completely unmutated!
        def _boom(_rng: np.random.Generator, _step: int) -> int:
            raise RuntimeError("boom_mid_eprocess")

        with self.assertRaises(RuntimeError):
            m.learn_skill("skill_A", trA, vaA, verbalizers=verbsA, evidence_eval_fn=_boom, proposer_id="p1")
        self.assertEqual(m.evidence_gate.meter._branch_slots, {0: 1})
        self.assertEqual(m.evidence_gate.meter.global_proposals, 1)
        self.assertEqual(m.evidence_gate.verdict_history[-1].stopped_reason, "REJECTED_ERROR")
        self.assertEqual(list(m.heads.keys()), [])
        self.assertEqual(list(m.router.active_slots.keys()), [])
        self.assertEqual(len(m.ledger.events), 0)

        # 5c. Valid retry succeeds cleanly!
        rep = m.learn_skill("skill_A", trA, vaA, verbalizers=verbsA, use_lora=True)
        self.assertTrue(rep.admitted)

        # 5d. learn_generative_skill on SyntheticDemoBackend must NOT flip deep_composition_mode
        self.assertEqual(m.deep_composition_mode, "gesb_z")
        with self.assertRaises(TypeError):
            m.learn_generative_skill("gen_bad", [("a", "b")])
        self.assertEqual(m.deep_composition_mode, "gesb_z")

        # 5e. TwoWorldLedger NaN metadata -> 0 mutations!
        led = TwoWorldLedger()
        with self.assertRaises(ValueError):
            led.enroll_skill("bad_meta", "a" * 64, metadata={"x": float("nan")})
        self.assertEqual(len(led.events), 0)
        self.assertEqual(len(led.cstar.active_skills), 0)
        self.assertEqual(led.live_payload_digests, {})

        # 5f. LifelongSleepEngine empty X_zgram -> 0 mutations!
        rng = np.random.default_rng(7)
        sleep = LifelongSleepEngine(
            d_zgram=4,
            trunk_weights=np.ones((4, 4), dtype=np.float64),
            g_final=np.ones(16, dtype=np.float64),
            init_cw_E=rng.normal(size=(12, 16)),
            init_cw_H=rng.normal(size=(12, 16)),
            init_zgram_datasets=[(rng.normal(size=(8, 4)), rng.normal(size=8))],
            anchor_eval_fn=lambda _th: (0.9, 0.1),
            m_E=8,
            m_H=8,
            r_E=2,
            r_H=2,
        )
        m_tmp = ContinualLLM.create_offline_demo(seed=7, d_model=16, d_emb=16, vocab_size=32, num_layers=2)
        sl_tmp = fit_dual_view_skill_slot("s_bad", rng.normal(size=(8, 16)), rng.normal(size=(8, 16)), config=m_tmp.router_config)
        m_tmp.learn_skill("s_bad", trA, vaA, verbalizers=verbsA)
        art = compress_skill_artifact(sl_tmp, m_tmp.heads["s_bad"], sleep.epochs[0].basis_codec)
        with self.assertRaises(ValueError):
            sleep.enroll_revocable_skill(art, np.zeros((0, 4)), np.zeros(0))
        self.assertEqual(list(sleep.active_artifacts.keys()), [])
        self.assertEqual(list(sleep.ledger.cstar.active_skills), [])

    def test_06_24_perm_exact_invariance_and_deep_bank_cache_cleanup(self) -> None:
        # Non-dyadic floats that drift in IEEE-754 naive left-to-right addition
        w_certs = {"skill_A": 0.1, "skill_B": 0.2, "skill_C": 0.3, "skill_D": 0.7}
        deltas = {
            sid: quantize_delta_z(np.random.default_rng(i + 1).normal(size=12))
            for i, sid in enumerate(sorted(w_certs))
        }
        osc_vals = set()
        logit_shas = set()
        base = np.zeros(12, dtype=np.float32)
        ref = np.full(12, -10.0, dtype=np.float32)
        for perm in itertools.permutations(sorted(w_certs)):
            cb = ExactCompositionalBank(vocab_size=12)
            for sid in perm:
                cb.enroll(
                    ExactCompositionalSkill(
                        sid,
                        SkillLane.CONTENT,
                        lambda _q, d=deltas[sid]: d,
                        lambda _q: True,
                        w_cert_nats=w_certs[sid],
                    )
                )
            _z, meta = cb.safe_serve(base, "q", ref)
            osc_vals.add(repr(meta["active_osc_cert_nats"]))
            logit_shas.add(meta["logits_sha256"])
        self.assertEqual(len(osc_vals), 1)
        self.assertEqual(len(logit_shas), 1)

        # DeepCompositionalBankV2 clears torch caches on hot_excise
        fr = fit_frozen_classw_frame(np.random.default_rng(11).normal(size=(12, 16)), r_principal=4, tail_block_size=4)
        db = DeepCompositionalBankV2([fr, fr])
        sc_a = Gated28LayerLoRASidecar("skill_A", d_in=16, d_out=16, num_layers=2, rank=2, seed=1)
        sc_b = Gated28LayerLoRASidecar("skill_B", d_in=16, d_out=16, num_layers=2, rank=2, seed=2)
        db.enroll_sidecar(sc_a)
        db.enroll_sidecar(sc_b)
        try:
            import torch  # type: ignore

            db.compose_layer_delta_torch(0, torch.randn(1, 16), "q")
            self.assertTrue(len(db._torch_frame_cache) > 0)
        except ImportError:
            pass
        db.hot_excise("skill_B")
        self.assertEqual(db._torch_frame_cache, {})
        self.assertEqual(db.active_skills["skill_A"]._torch_cache, {})

        # Commutative GESB-Z overflow check
        bids = np.zeros(8, dtype=np.int64)
        u = np.ones(8, dtype=np.float64) * 100.0
        r1, _, _ = gesb_z_compose_frame_coords([u, u, -u], bids, 1)
        r2, _, _ = gesb_z_compose_frame_coords([u, -u, u], bids, 1)
        np.testing.assert_array_equal(r1, r2)

    def test_07_rcu_physical_canary_scrub_and_two_pinned_readers_atomicity(self) -> None:
        buf0 = np.full(16, 3.141592653589793, dtype=np.float64)
        buf1 = np.full(16, 2.718281828459045, dtype=np.float64)
        pool: ThreeSlotRCUPool[np.ndarray] = ThreeSlotRCUPool(buf0, n_slots=3, grace_wait_timeout_s=0.0)
        guard0 = pool.acquire_reader()
        pool.stage_and_commit(buf1)
        # While pinned, buf0 is untouched
        self.assertAlmostEqual(float(buf0[0]), 3.141592653589793)
        pool.release_reader(guard0)
        # Guard payload detached and underlying buf0 physically overwritten with 0xDEADBEEFCAFEBABE!
        self.assertIsNone(guard0.payload)
        raw_words = struct.unpack("<16Q", buf0.tobytes())
        self.assertTrue(all(w == CANARY_WORD_U64 for w in raw_words))

        # Two pinned readers on ContinualLLM -> unlearn_skill fails closed BEFORE mutating ledger/router/heads!
        ds = _make_demo_datasets()
        trA, vaA, verbsA = ds["skill_A"]
        trB, vaB, verbsB = ds["skill_B"]
        m = ContinualLLM.create_offline_demo(seed=42)
        g0 = m.rcu_pool.acquire_reader()
        self.assertTrue(m.learn_skill("skill_A", trA, vaA, verbalizers=verbsA).admitted)
        g1 = m.rcu_pool.acquire_reader()
        self.assertTrue(m.learn_skill("skill_B", trB, vaB, verbalizers=verbsB).admitted)
        with self.assertRaises(RuntimeError):
            m.unlearn_skill("skill_A")
        self.assertEqual(sorted(m.heads.keys()), ["skill_A", "skill_B"])
        self.assertEqual(sorted(m.ledger.cstar.project_to_serve()), ["skill_A", "skill_B"])
        m.rcu_pool.release_reader(g0)
        m.rcu_pool.release_reader(g1)

    def test_08_verify_hot_eq_cold_no_hook_hijack_orphan_codec_gc_and_ours_g_parity(self) -> None:
        ds = _make_demo_datasets()
        trA, vaA, verbsA = ds["skill_A"]
        trB, vaB, verbsB = ds["skill_B"]

        class _HookTrackingBackend(SyntheticDemoBackend):
            def __init__(self, **kw: Any) -> None:
                super().__init__(**kw)
                self.current_bank: Any = None

            def attach_deep_compositional_bank(self, deep_bank: DeepCompositionalBankV2) -> int:
                self.current_bank = deep_bank
                return self.num_layers

        hb = _HookTrackingBackend(seed=42)
        m = ContinualLLM.from_backend(hb)
        self.assertTrue(m.learn_skill("skill_A", trA, vaA, verbalizers=verbsA, use_lora=True).admitted)
        self.assertTrue(m.learn_skill("skill_B", trB, vaB, verbalizers=verbsB, compress_64kib=True, pinned_epoch_id=7).admitted)
        self.assertIn(7, m.basis_codecs)
        m.unlearn_skill("skill_B")
        self.assertNotIn(7, m.basis_codecs)

        rep = m.verify_hot_eq_cold(survivors=["skill_A"])
        self.assertTrue(rep.passed, f"verify_hot_eq_cold failed: {rep.checks}")
        self.assertIs(hb.current_bank, m.deep_lora_bank)

        # OursGContinualEngine 0-survivor RCU payload Hot == Cold
        be = PinnedCausalTransformerBackend(seed=101, d_model=24, d_emb=20, n_heads=4, n_kv_heads=2, vocab_size=36, num_layers=4)
        lcfg = GenerativeLoRAConfig(l_star=1, target_modules=("q_proj", "v_proj"), rank=2, alpha=8.0, max_iter=5)
        og_hot = OursGContinualEngine(be, lora_config=lcfg)
        og_cold = OursGContinualEngine(be, lora_config=lcfg)
        pairs = [("alpha_fn def tensor_op", "return api_v2"), ("alpha_fn tensor_op api_v2", "return api_v2")]
        self.assertTrue(og_hot.learn_generative_skill("gA", pairs, pairs)["admitted"])
        og_hot.unlearn_skill("gA")
        self.assertEqual(
            og_hot.rcu_pool._slots[og_hot.rcu_pool._active_idx].payload,
            og_cold.rcu_pool._slots[og_cold.rcu_pool._active_idx].payload,
        )

        # PinnedCausalTransformerBackend inside ContinualLLM + learn_generative_skill + verify_hot_eq_cold
        cllm_gen = ContinualLLM.from_backend(be, generative_lora_config=lcfg)
        r_g = cllm_gen.learn_generative_skill("gA", pairs, pairs)
        self.assertTrue(r_g["admitted"])
        self.assertIn("gA", cllm_gen.rcu_pool._slots[cllm_gen.rcu_pool._active_idx].payload.active_skill_ids)
        self.assertTrue(cllm_gen.verify_hot_eq_cold(survivors=["gA"]).passed)

        # HuggingFaceGatedLoRAManager C* enforcement + private eval sidecar (no __eval_<sid>__ clobber)
        try:
            import torch  # type: ignore
        except ImportError:
            return

        class _Block(torch.nn.Module):
            def __init__(self, d: int = 8) -> None:
                super().__init__()
                self.q_proj = torch.nn.Linear(d, d, bias=False)
                self.v_proj = torch.nn.Linear(d, d, bias=False)

            def forward(self, x: Any) -> Any:
                return x + 0.1 * self.q_proj(x)

        class _Model(torch.nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.emb = torch.nn.Embedding(16, 8)
                self.layers = torch.nn.ModuleList([_Block(8) for _ in range(3)])
                self.head = torch.nn.Linear(8, 16, bias=False)

            def forward(self, input_ids: Any, use_cache: bool = False) -> Any:
                h = self.emb(input_ids)
                for ly in self.layers:
                    h = ly(h)
                return type("Out", (), {"logits": self.head(h)})()

        class _Tok:
            def encode(self, txt: str, add_special_tokens: bool = False) -> List[int]:
                return [1, 2, 3]

        mgr = HuggingFaceGatedLoRAManager(
            model=_Model(),
            tokenizer=_Tok(),
            config=GenerativeLoRAConfig(l_star=1, target_modules=("q_proj",), rank=2, max_iter=1),
        )
        sc_sent = ExactQuantized28LayerLoRASidecar(
            skill_id="__eval_target__",
            num_layers=3,
            l_star=1,
            quantum_bits=16,
            selected_tag="S",
            val_seq_nll_nats=0.0,
            base_val_seq_nll_nats=0.0,
            class_w_kl_drift_nats=0.0,
            modules={
                (2, "q_proj"): compile_p4_certified_quantized_lora_module(
                    2, "q_proj", np.ones((2, 8)) * 0.1, np.ones((8, 2)) * 0.1, alpha=4.0, max_spectral_norm=1.0
                )
            },
        )
        self.assertTrue(mgr.enroll_sidecar(sc_sent))
        mgr.fit_skill(
            "target",
            [("a", "b")],
            [("a", "b")],
            ["cw"],
            config=GenerativeLoRAConfig(l_star=1, target_modules=("q_proj",), rank=2, max_iter=1),
        )
        # Existing skill named "__eval_target__" must remain untouched!
        self.assertIn("__eval_target__", mgr.sidecars)
        # Excised skill cannot be re-enrolled even with check_cstar=False!
        self.assertTrue(mgr.hot_excise("__eval_target__"))
        self.assertFalse(mgr.enroll_sidecar(sc_sent))
        self.assertFalse(mgr.enroll_sidecar(sc_sent, check_cstar=False))


if __name__ == "__main__":
    unittest.main(verbosity=2)
