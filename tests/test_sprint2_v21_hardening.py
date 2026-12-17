"""Sprint 2 (Packages 2A-2H) v2.1 Hardening Regression Suite.

Locks in every Sprint 2 CRITICAL (`VF-0021`, `VF-0022`, `VF-0024`, `VF-0026`, `VF-0027`,
`VF-0028`, `VF-0029`) and key HIGH fixes across `_projection`, `router`, `router_v4`,
`token_route`, `hybrid_memory`, `continual_ttt`, `neurogenesis`, `kleisli`, `silicon`,
`data_plane`, `audit_ledger`, and `hf_wrapper`.
"""

from __future__ import annotations

import math
import pickle
import tempfile
import threading
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any, List, Tuple

import numpy as np

from jubilee_ai._projection import ReadOnlyMap, TwoWorldProjection
from jubilee_ai.audit_ledger import (
    CStarTwoPhaseSemilattice,
    RevocabilityTier,
    RootCredential,
    TwoWorldLedger,
    sha256_bytes,
)
from jubilee_ai.continual_ttt import decode_ctt1_snapshot, snapshot as ctt1_snapshot
from jubilee_ai.data_plane import (
    ZGRAM_GRID_SCALE,
    CompressedSkillArtifact,
    DeepCompositionalBankV2,
    DyadicInt8Factor,
    Gated28LayerLoRASidecar,
    GenerativeLoRAConfig,
    GenerativeRoutingMode,
    fit_frozen_classw_frame,
)
from jubilee_ai.hf_wrapper import (
    ContinualLLM,
    LifelongSleepEngine,
    OursGContinualEngine,
    PinnedCausalTransformerBackend,
)
from jubilee_ai.hybrid_memory import TwoWorldHybridMemory
from jubilee_ai.kleisli import HopSkill, KleisliMultiHopEngine
from jubilee_ai.neurogenesis import CStarNeuroGenesisController, ScalarUnit
from jubilee_ai.router import (
    DualViewCStarRouter,
    DualViewSkillSlot,
    HierarchicalPQCodebookIndex,
    RouterConfig,
    SkillLane,
    _l2_normalize_rows,
    fail_closed_role_parse,
    fit_dual_view_skill_slot,
    fit_frozen_h_view_projector,
)
from jubilee_ai.router_v4 import DualViewCStarRouterV4, Epoch0 as RouterV4Epoch0
from jubilee_ai.silicon import (
    ForkKVCache,
    KVSegmentProvenance,
    fork_and_replay_kv,
    pinned_fixed_chunk_attention_np,
)
from jubilee_ai.token_route import TokenEpoch as TokenEpoch0, TokenIndex, TokenModel, TokenSlot


class TestSprint2V21Hardening(unittest.TestCase):
    def test_01_2a_immutable_snapshot_frozen_dataset_and_epoch_codec(self) -> None:
        """2A: ReadOnlyMap RCU snapshots (`VF-0239`), frozen enrollment specs (`VF-0077`), epoch codec (`VF-0240`, `VF-0565`), DeepBank staging (`VF-0207`, `VF-0208`)."""
        llm = ContinualLLM.create_offline_demo(seed=201, enable_64kib_codec=True)
        train_rows = [
            {"prompt": "alpha brilliant joy review", "label": " Positive"},
            {"prompt": "alpha stellar joy review", "label": " Positive"},
            {"prompt": "alpha awful gloom review", "label": " Negative"},
            {"prompt": "alpha terrible gloom review", "label": " Negative"},
        ]
        # VF-0565: bool / negative / float pinned_epoch_id rejected BEFORE codec lookup
        for bad_ep in (True, -1, 1.5):
            with self.assertRaises((TypeError, ValueError)):
                llm.learn_skill("bad_ep", train_rows, verbalizers=[" Positive", " Negative"], pinned_epoch_id=bad_ep)  # type: ignore[arg-type]

        rep = llm.learn_skill("sk_frozen", train_rows, verbalizers=[" Positive", " Negative"])
        self.assertTrue(rep.admitted)

        # VF-0239: Published RCU snapshot maps MUST be immutable ReadOnlyMap & pickle-safe
        g = llm.rcu_pool.acquire_reader()
        try:
            snap = g.payload
            self.assertIsInstance(snap.router_slots, ReadOnlyMap)
            self.assertIsInstance(snap.heads, ReadOnlyMap)
            self.assertIsInstance(snap.projection, TwoWorldProjection)
            with self.assertRaises(TypeError):
                snap.router_slots["sk_frozen"] = None  # type: ignore[index]
            with self.assertRaises(TypeError):
                del snap.router_slots["sk_frozen"]  # type: ignore[attr-defined]
            rt = pickle.loads(pickle.dumps(snap.router_slots))
            self.assertIsInstance(rt, ReadOnlyMap)
            self.assertIn("sk_frozen", rt)
        finally:
            llm.rcu_pool.release_reader(g)

        # VF-0077: Post-enrollment caller mutation of train_rows MUST NOT break verify_hot_eq_cold!
        train_rows[0]["prompt"] = "CORRUPTED MUTATED PROMPT"
        train_rows[0]["label"] = " Negative"
        train_rows.clear()
        hc = llm.verify_hot_eq_cold(survivors=["sk_frozen"])
        self.assertTrue(hc.passed, f"Hot==Cold broke after caller mutated train_rows: {hc.checks}")
        self.assertEqual(hc.max_abs_logit_diff, 0.0)

        # VF-0240: epoch>=1 shares Epoch-0 immutable basis codec
        rep_ep2 = llm.learn_skill(
            "sk_ep2",
            [
                ("beta sunny bright day", " Yes"),
                ("beta sunny warm day", " Yes"),
                ("beta stormy dark night", " No"),
                ("beta stormy cold night", " No"),
            ],
            verbalizers=[" Yes", " No"],
            pinned_epoch_id=2,
        )
        self.assertTrue(rep_ep2.admitted)
        self.assertIs(llm.basis_codecs[2].B_E, llm.basis_codecs[0].B_E)

        # VF-0207 & VF-0208: DeepCompositionalBankV2 stages before C* and rejects bare str subset
        rng = np.random.default_rng(7)
        d = 16
        fr = fit_frozen_classw_frame(rng.normal(size=(24, d)), r_principal=4)
        cstar = CStarTwoPhaseSemilattice()
        bank = DeepCompositionalBankV2([fr], cstar=cstar)
        bad_sc = Gated28LayerLoRASidecar("bad_nan", d_in=d, d_out=d, num_layers=1, rank=2, seed=1)
        bad_sc.layers[0].lora_B[0, 0] = np.nan
        with self.assertRaises(ValueError):
            bank.enroll_sidecar(bad_sc, role_key="role_unique")
        self.assertNotIn("bad_nan", cstar.enrolled_ever)
        self.assertNotIn("role_unique", cstar.role_owners)
        with self.assertRaises(TypeError):
            bank.hot_excise_subset("skill_alpha")  # type: ignore[arg-type]

    def test_02_2b_router_criticals_pq_rollback_nan_safety_and_role_parse(self) -> None:
        """2B CRITICALs: VF-0026 (PQ slack), VF-0027 (RLock+pickle+rollback), VF-0028 (aux NaN safety), VF-0029 (role parse), VF-0315/VF-0333."""
        # VF-0029: hostile syntax & stealth unicode in fail_closed_role_parse
        for hostile in (
            "(A -> B",
            "((A -> B))",
            "!A -> B",
            "A ~ B",
            "A | B",
            "A <= B",
            "A -> B -> C",
            "A < B",
            "x" * 9000,
            "A\u034f -> B",
            "A\u202e -> B",
        ):
            parsed = fail_closed_role_parse(hostile)
            self.assertIn(parsed, (None, "non_transfer"), f"fail_closed_role_parse failed open on {hostile!r}: {parsed}")

        # VF-0028: auxiliary h_mid_query NaN MUST NOT suppress active SAFETY; primary NaN fails closed!
        rng = np.random.default_rng(42)
        d_e, d_h = 16, 16
        g_fin = np.ones(d_h, dtype=np.float64)
        cw_e = _l2_normalize_rows(rng.normal(size=(16, d_e)))
        cw_h = rng.normal(size=(16, d_h))
        h_proj = fit_frozen_h_view_projector(g_fin, cw_h)
        rtr = DualViewCStarRouter(RouterConfig(k_prototypes=2, subspace_k=2, subspace_folds=2), h_projector=h_proj, dim_e=d_e, class_w_embeddings=cw_e)
        e_saf = _l2_normalize_rows(np.tile(np.eye(1, d_e)[0], (6, 1)) + 0.01 * rng.normal(size=(6, d_e)))
        h_saf = np.tile(np.eye(1, d_h)[0], (6, 1)) + 0.01 * rng.normal(size=(6, d_h))
        saf_slot = fit_dual_view_skill_slot("saf_1", e_saf, h_saf, h_projector=h_proj, lane=SkillLane.SAFETY, config=rtr.config)
        self.assertTrue(rtr.enroll(saf_slot))

        # Auxiliary NaN on h_mid_query while primary (e, h) matches SAFETY -> MUST still veto!
        hm_nan = np.full(d_h, np.nan)
        dec_aux_nan = rtr.route_multilane(e_saf[0], h_saf[0], h_mid_query=hm_nan)
        self.assertTrue(dec_aux_nan.safety_vetoed)
        # Primary NaN on e_query while SAFETY slot is active -> MUST fail closed to safety_vetoed=True!
        e_nan = np.full(d_e, np.nan)
        dec_prim_nan = rtr.route_multilane(e_nan, h_saf[0])
        self.assertTrue(dec_prim_nan.safety_vetoed)

        # VF-0027: DualViewCStarRouter pickle round-trip restores RLock
        rtr_rt = pickle.loads(pickle.dumps(rtr))
        self.assertIn("saf_1", rtr_rt.active_slots)

        # VF-0315: DualViewCStarRouterV4 syncs peer C* tombstone
        ep0 = RouterV4Epoch0.freeze(cw_e, alpha=Fraction(1, 50), feature_id="test_v4")
        c4 = CStarTwoPhaseSemilattice()
        rv4 = DualViewCStarRouterV4(ep0, cstar=c4)
        rv4.enroll(rv4.fit_slot("v4_a", e_saf))
        rv4.enroll(rv4.fit_slot("v4_b", _l2_normalize_rows(rng.normal(size=(6, d_e)))))
        c4.excise("v4_a")
        snap4 = rv4.snapshot()
        self.assertNotIn("v4_a", snap4.ids)
        self.assertIn("v4_b", snap4.ids)

        # VF-0333: TokenIndex rejects forged cut on imported TokenSlot
        tm = TokenModel(2, 2, "tm_s2")
        cal_tr = [tm.trace([(0, 0, 1, 2)]), tm.trace([(0, 1, 1, 2)]), tm.trace([(1, 0, 1, 2)])]
        te0 = TokenEpoch0(tm, cal_tr, Fraction(1, 2))
        good_slot = te0.fit_slot("tok_a", [tm.trace([(0, 0, 1, 4)])])
        forged_slot = TokenSlot(
            skill_id="tok_a",
            epoch=good_slot.epoch,
            coeff=good_slot.coeff,
            cut=good_slot.cut - 10,
        )
        with self.assertRaises(ValueError):
            TokenIndex(te0, slots=(forged_slot,))

    def test_03_2c_2d_2e_2f_hybrid_ttt_neurogenesis_kleisli_cstar_sync(self) -> None:
        """2C-2F: HybridMemory (`VF-0270..0273`), Continual-TTT (`VF-0069`), NeuroGenesis CRITICAL `VF-0024`, Kleisli CRITICAL `VF-0022`."""
        # 2C: TwoWorldHybridMemory peer C* sync + validate dense BEFORE C*
        c_hm = CStarTwoPhaseSemilattice()
        hm = TwoWorldHybridMemory(dim_e=2, cstar=c_hm)
        with self.assertRaises(ValueError):
            hm.enroll_fact("bad_nan_fact", "hello world", embedding=np.array([np.nan, 1.0]))
        self.assertNotIn("bad_nan_fact", c_hm.enrolled_ever)
        self.assertTrue(hm.enroll_fact("fact_1", "quantum lattice invariant", embedding=np.array([1.0, 0.0])))
        c_hm.excise("fact_1")
        self.assertEqual(hm.retrieve("quantum lattice invariant", query_embedding=np.array([1.0, 0.0])), [])

        # 2D: decode_ctt1_snapshot rejects indefinite symmetric integer Gram matrix G (`VF-0069`)
        llm = ContinualLLM.create_offline_demo(seed=202)
        ttt = llm.enable_continual_ttt(d_key=4, d_val=2)
        rng = np.random.default_rng(11)
        llm.ttt_ingest(rng.normal(size=(4, llm.backend.d_model)), rng.normal(size=(4, llm.backend.d_model)), span_id="span_x")
        valid_blob = ttt.serving_snapshot_bytes()
        # Tamper G off-diagonal to break PSD while preserving symmetry & diagonal Cauchy-Schwarz
        import struct
        hdr = valid_blob[:13]
        _, d_k, p_v, veto, st = struct.unpack("<4sHHIB", hdr)
        z_arr = np.frombuffer(valid_blob, dtype="<i8", count=(d_k + p_v) * d_k, offset=13).reshape(d_k + p_v, d_k).copy()
        w_arr = np.frombuffer(valid_blob, dtype="<i8", count=p_v * d_k, offset=13 + z_arr.nbytes).reshape(p_v, d_k).copy()
        z_arr[:d_k, :] = 0
        z_arr[0, 0] = 100
        z_arr[1, 1] = 100
        z_arr[0, 1] = 200  # det = 100*100 - 200*200 < 0 (indefinite!)
        z_arr[1, 0] = 200
        z_arr[d_k:, :] = 0
        forged_blob = hdr + z_arr.astype("<i8").tobytes() + w_arr.astype("<i8").tobytes()
        with self.assertRaises(ValueError):
            decode_ctt1_snapshot(forged_blob)

        # Wired TTT auto-excises when ContinualLLM.unlearn_skill runs (`VF-0081`)
        self.assertGreater(int(np.count_nonzero(ttt.forest.summary.z)), 0)
        llm.unlearn_skill("span_x")
        self.assertEqual(int(np.count_nonzero(ttt.forest.summary.z)), 0)

        # 2E CRITICAL VF-0024: CStarNeuroGenesisController.serving_bank() auto-purges peer-excised unit
        c_ng = CStarTwoPhaseSemilattice()
        ng = CStarNeuroGenesisController(cstar=c_ng)
        u1 = ScalarUnit.freeze(
            key="ng_1",
            layer=0,
            alpha=1.0,
            eps=1e-6,
            gain=np.ones(4),
            gate=np.ones(4),
            up=np.ones(4),
            direction=np.ones(4),
        )
        self.assertTrue(ng.enroll(u1))
        self.assertEqual(len(ng.serving_bank().units), 1)
        c_ng.excise("ng_1")
        self.assertEqual(len(ng.serving_bank().units), 0)

        # 2F CRITICAL VF-0022: Kleisli detaches affected traces BEFORE replay callbacks!
        ek: KleisliMultiHopEngine[Any] = KleisliMultiHopEngine()
        boom = {"flag": False}

        def _s3_boom(s: Any) -> Any:
            raise RuntimeError("replay_boom")

        ek.enroll(HopSkill("S1", 1, gate=lambda s: s == "start", score=lambda s: 10, step=lambda s: "mid"))
        ek.enroll(HopSkill("S2", 2, gate=lambda s: s == "mid", score=lambda s: 10, step=lambda s: "end"))
        ek.enroll(HopSkill("S3", 3, gate=lambda s: s == "mid" and boom["flag"], score=lambda s: 5, step=_s3_boom))
        tr0 = ek.run_chain("start", fuel=4, use_cache=True)
        self.assertEqual(tr0.final_state, "end")
        boom["flag"] = True
        with self.assertRaises(RuntimeError):
            ek.hot_excise("S2")
        # Even though suffix replay raised, the stale trace referencing S2 MUST be gone from trace_cache!
        for tr in ek.trace_cache.values():
            self.assertNotIn("S2", tr.skills_fired())

    def test_04_2g_silicon_attention_forkkv_and_pinned_backend(self) -> None:
        """2G: pinned_fixed_chunk_attention_np (`VF-0320`), ForkKVCache (`VF-0322`, `VF-0324`), PinnedCausalTransformerBackend (`VF-0249`)."""
        rng = np.random.default_rng(19)
        q = rng.normal(size=(1, 2, 4, 4)).astype(np.float32)
        k = rng.normal(size=(1, 2, 4, 4)).astype(np.float32)
        v = rng.normal(size=(1, 2, 4, 4)).astype(np.float32)

        # VF-0320: all-1s mask MUST preserve custom q_positions when q_len == k_tot
        custom_qp = np.array([[0, 0, 2, 2]], dtype=np.int64)
        out_nomask = pinned_fixed_chunk_attention_np(q, k, v, custom_qp, block_kv=4, out_bf16=False)
        out_all1 = pinned_fixed_chunk_attention_np(
            q, k, v, custom_qp, block_kv=4, out_bf16=False, attention_mask=np.ones((1, 4), dtype=np.int64)
        )
        np.testing.assert_array_equal(out_all1.view(np.uint32), out_nomask.view(np.uint32))

        # VF-0320: right/interior PAD query on q_len < k_tot MUST output exact 0.0
        out_padq = pinned_fixed_chunk_attention_np(
            q[:, :, :2, :], k, v, np.array([[1, 3]], dtype=np.int64),
            block_kv=4, out_bf16=False, attention_mask=np.array([[1, 0, 1, 0]], dtype=np.int64),
        )
        np.testing.assert_array_equal(out_padq, np.zeros_like(out_padq))

        # VF-0320: NaN or negative attention_mask MUST raise ValueError
        for bad_mask in (np.array([[1.0, np.nan, 1.0, 1.0]]), np.array([[1, -1, 1, 1]]), np.array([[1, 2, 1, 1]])):
            with self.assertRaises(ValueError):
                pinned_fixed_chunk_attention_np(q, k, v, np.array([[0, 1, 2, 3]]), attention_mask=bad_mask)

        # VF-0322: bare str smuggling + datetime64('NaT') + structured NaN rejected
        with self.assertRaises(TypeError):
            KVSegmentProvenance(0, 2, "q", ancestors="skill_alpha")  # type: ignore[arg-type]
        k_nat = np.full((1, 1, 2, 2), np.datetime64("NaT", "ns"))
        with self.assertRaises(ValueError):
            ForkKVCache(layers=[(k_nat, k_nat)], token_ids=np.array([[1, 2]], dtype=np.int64))
        k_struct = np.zeros((1, 1, 2, 2), dtype=np.dtype([("x", "<f4")]))
        k_struct["x"] = np.nan
        with self.assertRaises(ValueError):
            ForkKVCache(layers=[(k_struct, k_struct)], token_ids=np.array([[1, 2]], dtype=np.int64))

        # VF-0324: fork_and_replay_kv propagates sliding_window metadata and rejects bool/float/NaN suffix
        k_sw = np.zeros((1, 2, 4, 4), dtype=np.float32)
        fk_sw = ForkKVCache(
            layers=[(k_sw, k_sw)],
            token_ids=np.arange(8, dtype=np.int64)[None, :],
            sliding_window_layers=(0,),
            sliding_window_size=4,
            per_layer_seen_tokens=(8,),
        )
        _, fk_same = fork_and_replay_kv(fk_sw, 8, np.zeros((1, 0), dtype=np.int64), lambda *a: (np.zeros((1, 0, 1)), []))
        self.assertEqual(fk_same.sliding_window_layers, (0,))
        self.assertEqual(fk_same.sliding_window_size, 4)
        for bad_sfx in (np.array([[True, False]]), np.array([[1.5, 2.0]]), [[True]]):
            with self.assertRaises((TypeError, ValueError)):
                fork_and_replay_kv(fk_sw, 0, bad_sfx, lambda *a: (np.zeros((1, 1, 1)), []))  # type: ignore[arg-type]

        # VF-0249: PinnedCausalTransformerBackend validates past_kv contract & rebases causal mask
        bk = PinnedCausalTransformerBackend(seed=13, d_model=16, d_emb=8, n_heads=2, n_kv_heads=2, vocab_size=32, num_layers=3)
        toks = np.array([[1, 2, 3]], dtype=np.int64)
        logits_off, _, kv_off = bk.forward_causal_step(toks, None, pos_offset=5)
        # Changing token 2 MUST NOT change logits at position 0 (no future leakage under pos_offset > 0!)
        toks_alt = np.array([[1, 2, 9]], dtype=np.int64)
        logits_off2, _, _ = bk.forward_causal_step(toks_alt, None, pos_offset=5)
        np.testing.assert_array_equal(logits_off[0, 0], logits_off2[0, 0])
        # Missing layers or mismatched pos_offset MUST raise ValueError
        with self.assertRaises(ValueError):
            bk.forward_causal_step(np.array([[4]], dtype=np.int64), kv_off[:-1], pos_offset=3)
        with self.assertRaises(ValueError):
            bk.forward_causal_step(np.array([[4]], dtype=np.int64), kv_off, pos_offset=99)

    def test_05_2g_critical_vf0021_oursg_cas_and_peer_tombstone_prefix(self) -> None:
        """2G CRITICAL VF-0021 + VF-0254 + VF-0244 + VF-0246 + VF-0576."""
        bk = PinnedCausalTransformerBackend(seed=31, d_model=16, d_emb=12, n_heads=2, n_kv_heads=2, vocab_size=32, num_layers=3)
        cfg = GenerativeLoRAConfig(
            l_star=0, target_modules=("q_proj", "v_proj"), rank=2, alpha=8.0,
            max_p4_spectral_norm=1.25, max_iter=15, lr=0.05, max_class_w_kl_drift_nats=2.0,
        )
        eng = OursGContinualEngine(bk, lora_config=cfg)
        pairs = [("quantum topic alpha", "alpha"), ("quantum topic beta", "alpha")]
        rep = eng.learn_generative_skill("sk_q", pairs, lane=SkillLane.CONTENT)
        self.assertTrue(rep["admitted"])

        # Turn 1 creates a session with sk_q; VF-0576 verifies PREFIX_LOCKED drops callback closure
        dummy_cb = lambda q, toks: None
        eng.generate_turn("quantum topic alpha", session_id="s1", max_new_tokens=2, boundary_handoff_fn=dummy_cb)
        self.assertIsNone(eng._session_turn_specs["s1"][0]["boundary_handoff_fn"])

        # CRITICAL VF-0021: stale reader racing with concurrent unlearn_skill MUST NOT republish excised KV!
        entered = threading.Event()
        unlearned = threading.Event()
        orig_fwd = bk.forward_causal_step
        first_hit = {"done": False}

        def _raced_fwd(*args: Any, **kwargs: Any) -> Any:
            if not first_hit["done"]:
                first_hit["done"] = True
                entered.set()
                unlearned.wait(timeout=3.0)
            return orig_fwd(*args, **kwargs)

        bk.forward_causal_step = _raced_fwd  # type: ignore[method-assign]
        res_box: dict[str, Any] = {}

        def _stale_reader() -> None:
            res_box["out"] = eng.generate_turn("quantum topic beta", session_id="s1", max_new_tokens=2)

        t = threading.Thread(target=_stale_reader)
        t.start()
        self.assertTrue(entered.wait(timeout=3.0))
        eng.unlearn_skill("sk_q")
        unlearned.set()
        t.join(timeout=5.0)
        bk.forward_causal_step = orig_fwd  # type: ignore[method-assign]
        # Published session MUST contain ZERO sk_q ancestors!
        self.assertNotIn("sk_q", eng.sessions["s1"].all_ancestors())

        # VF-0244 & VF-0246: reentrant register_kv_session inside regen_fn + contaminated regen_fn rejected
        llm = ContinualLLM.create_offline_demo(seed=205)
        llm.learn_skill("sk_kv", [("alpha good", " Pos"), ("alpha great", " Pos"), ("alpha bad", " Neg"), ("alpha poor", " Neg")], verbalizers=[" Pos", " Neg"])
        k0 = np.zeros((1, 2, 4, 4), dtype=np.float32)
        kv_init = ForkKVCache(
            layers=[(k0, k0)],
            token_ids=np.array([[1, 2, 3, 4]], dtype=np.int64),
            segments=(KVSegmentProvenance(0, 4, "q", ancestors=frozenset({"sk_kv"})),),
        )

        def _evil_regen(prefix: ForkKVCache, t0: int) -> Tuple[Any, ForkKVCache]:
            # Reentrantly mutate llm.kv_sessions AND return a contaminated cache!
            llm.register_kv_session("s_new", prefix, active_skills_by_pos=[()] * prefix.seq_len)
            return None, kv_init

        llm.register_kv_session("s_orig", kv_init, active_skills_by_pos=[("sk_kv",)] * 4, regenerate_fn=_evil_regen)
        llm.unlearn_skill("sk_kv")
        self.assertNotIn("sk_kv", llm.kv_sessions["s_orig"]["kv_cache"].all_ancestors())

    def test_06_2h_sleep_gdpr_laundering_quarantine_reentrancy_and_trunk(self) -> None:
        """2H: GDPR 0-row/scaled laundering + WAL persistence (`VF-0233`), bound_payload (`VF-0234`), reentrancy (`VF-0235`), quarantine excision (`VF-0236`), peak drawdown & domain checks (`VF-0075`/`VF-0560`), trunk NaN (`VF-0367`), ledger fail-closed (`VF-0480`)."""
        rng = np.random.default_rng(77)
        d = 6
        trunk = rng.normal(size=(2, 8))
        g_fin = np.ones(8)
        cw_e = _l2_normalize_rows(rng.normal(size=(12, 8)))
        cw_h = rng.normal(size=(12, 8))
        X0 = rng.normal(size=(20, d))
        theta_true = np.array([1.0, -0.5, 0.25, 0.0, 0.5, -0.25])
        y0 = X0 @ theta_true

        def _make_art(sid: str, tier: RevocabilityTier, role: str) -> CompressedSkillArtifact:
            z = np.zeros((1,), dtype=np.int8)
            zf = np.zeros((1,), dtype=np.float16)
            return CompressedSkillArtifact(
                skill_id=sid, pinned_epoch_id=0, tier=tier, unlock_cycle=0,
                lane=SkillLane.CONTENT, role_key=role,
                k_proto_E=1, k_sub_E=1, k_proto_H=1, k_sub_H=1,
                u_E_perp_q8=z, u_E_perp_scales=zf, coeffs_E_q8=z, coeffs_E_scales=zf,
                u_H_perp_q8=z, u_H_perp_scales=zf, coeffs_H_q8=z, coeffs_H_scales=zf,
                thresholds_fp64=(0.0,), verbalizer_indices=(0,),
                head_coeffs_q16=np.zeros((1,), dtype=np.int16), head_scales_fp16=zf, head_bias_fp16=zf,
                selected_tag="test", val_accuracy=0.9, val_ce_nats=0.1, w_cert_exact_nats=0.1,
            )

        # VF-0560: ridge_int=0 rejected
        with self.assertRaises(ValueError):
            LifelongSleepEngine(
                d_zgram=d, trunk_weights=trunk, g_final=g_fin, init_cw_E=cw_e, init_cw_H=cw_h,
                init_zgram_datasets=[(X0, y0)], anchor_eval_fn=lambda th: (0.9, 0.1), ridge_int=0,
                m_E=4, m_H=4, r_E=2, r_H=2,
            )

        with tempfile.TemporaryDirectory(prefix="jubilee_s2_2h_") as td:
            root = RootCredential.from_seed(b"sprint2_2h_sleep_root")
            ledger = TwoWorldLedger(root_credential=root, wal_dir=Path(td) / "wal")
            eval_state: dict[str, Any] = {"acc": 0.90, "mse": 0.10, "reenter": False}
            eng_ref: List[LifelongSleepEngine] = []

            def _eval_fn(th: np.ndarray) -> Tuple[float, float]:
                if eval_state["reenter"]:
                    eval_state["reenter"] = False
                    # VF-0235: reentrant call MUST fail closed!
                    with self.assertRaises(RuntimeError):
                        eng_ref[0].sleep_consolidate_cycle(["sk_ok"], consent_token="0" * 64, current_trunk_weights=trunk)
                return eval_state["acc"], eval_state["mse"]

            eng = LifelongSleepEngine(
                d_zgram=d, trunk_weights=trunk, g_final=g_fin, init_cw_E=cw_e, init_cw_H=cw_h,
                init_zgram_datasets=[(X0, y0)], anchor_eval_fn=_eval_fn,
                root_credential=root, ledger=ledger, max_retention_drift=0.05, rescue_fuel=3,
                m_E=4, m_H=4, r_E=2, r_H=2,
            )
            eng_ref.append(eng)
            # VF-0075: default max_peak_drawdown equals 1.5 * max_retention_drift (not None!)
            self.assertAlmostEqual(eng.max_peak_drawdown, 0.075, places=9)

            # VF-0234: CompressedSkillArtifact arrays are read-only
            gdpr_art = _make_art("gdpr_1", RevocabilityTier.SINGLE_RECORD_GDPR_EXACT_A2, "r_gdpr1")
            with self.assertRaises(ValueError):
                gdpr_art.head_coeffs_q16[0] = 99

            # VF-0233: 1 all-zero row pad, exact row duplication, AND exact grid scaling MUST ALL BE BLOCKED!
            Xg = np.round(rng.normal(size=(4, d)) * 16.0) / 16.0
            yg = np.round((Xg @ theta_true) * 16.0) / 16.0
            self.assertTrue(eng.enroll_revocable_skill(gdpr_art, Xg, yg))

            Xg_pad = np.vstack([Xg, np.zeros((1, d))])
            yg_pad = np.concatenate([yg, np.array([0.0])])
            self.assertFalse(eng.enroll_revocable_skill(_make_art("launder_pad", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_lp"), Xg_pad, yg_pad))
            self.assertFalse(eng.enroll_revocable_skill(_make_art("launder_dup", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_ld"), np.vstack([Xg, Xg]), np.concatenate([yg, yg])))
            self.assertFalse(eng.enroll_revocable_skill(_make_art("launder_scale", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_ls"), 2.0 * Xg, 2.0 * yg))

            # Survives WAL reload!
            eng.excise_revocable_skill("gdpr_1")
            ledger2 = TwoWorldLedger.load(Path(td) / "wal", root_credential=root)
            eng2 = LifelongSleepEngine(
                d_zgram=d, trunk_weights=trunk, g_final=g_fin, init_cw_E=cw_e, init_cw_H=cw_h,
                init_zgram_datasets=[(X0, y0)], anchor_eval_fn=lambda th: (0.90, 0.10),
                root_credential=root, ledger=ledger2, max_retention_drift=0.05, rescue_fuel=3,
                m_E=4, m_H=4, r_E=2, r_H=2,
            )
            self.assertFalse(eng2.enroll_revocable_skill(_make_art("launder_after_wal", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_lw"), Xg_pad, yg_pad))

            # VF-0235: reentrant sleep_consolidate_cycle blocked cleanly while legitimate cycle succeeds
            ok_art = _make_art("sk_ok", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_ok")
            Xok = rng.normal(size=(6, d))
            eng.enroll_revocable_skill(ok_art, Xok, Xok @ theta_true)
            eval_state["reenter"] = True
            eval_state["acc"] = 0.98  # peak climbs to 0.98
            tok_ok = eng.issue_sleep_consent_token(["sk_ok"])
            rec_ok = eng.sleep_consolidate_cycle(["sk_ok"], consent_token=tok_ok, current_trunk_weights=trunk)
            self.assertTrue(rec_ok.committed)

            # VF-0075 + VF-0236: peak drawdown from 0.98 -> 0.90 (> 0.075, even though == acc_0=0.90!) quarantines & excises singleton!
            bad_art = _make_art("sk_poison", RevocabilityTier.PUBLIC_IRREVOCABLE, "r_bad")
            Xbad = rng.normal(size=(6, d))
            eng.enroll_revocable_skill(bad_art, Xbad, Xbad @ theta_true)
            eval_state["acc"] = 0.90
            tok_bad = eng.issue_sleep_consent_token(["sk_poison"])
            rec_q = eng.sleep_consolidate_cycle(["sk_poison"], consent_token=tok_bad, current_trunk_weights=trunk)
            self.assertTrue(rec_q.quarantined)
            self.assertIn("sk_poison", eng.quarantined_skills)
            self.assertNotIn("sk_poison", eng.active_artifacts)

            # VF-0367: NaN trunk weight returns False and latches quarantined_lockdown=True
            nan_trunk = trunk.copy()
            nan_trunk[0, 0] = np.nan
            self.assertFalse(eng.verify_trunk_bit_frozen(nan_trunk))
            with self.assertRaises(RuntimeError):
                eng.sleep_consolidate_cycle(["sk_ok"], consent_token="0" * 64, current_trunk_weights=nan_trunk)
            self.assertTrue(eng.quarantined_lockdown)

        # VF-0480: missing skill_tiers fails closed in TwoWorldLedger.record_consolidation
        r_led = RootCredential.from_seed(b"vf0480_root")
        led = TwoWorldLedger(root_credential=r_led)
        led.enroll_skill("s_missing_meta", sha256_bytes(b"p"), tier=RevocabilityTier.PUBLIC_IRREVOCABLE)
        led.skill_tiers.pop("s_missing_meta")
        c_pay = led.consolidation_consent_payload(["s_missing_meta"], sha256_bytes(b"cw"), graduate_from_revocable=True)
        c_tok = r_led.issue_consent_token("consolidate_to_class_w", c_pay)
        with self.assertRaises(PermissionError):
            led.record_consolidation(["s_missing_meta"], consent_token=c_tok, class_w_digest=sha256_bytes(b"cw"), graduate_from_revocable=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
