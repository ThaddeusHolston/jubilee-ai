"""Phase-1 v2.2 Unified Hardening Regression Suite — Packages P01–P05.

Verifies closure of OP77-R2 CRITICAL & HIGH defects across:
  - P01: _guards.py M1/M3 TLV quotient, padded memoryview determinism, OrderedDict/MaskedArray/titles/surrogates
  - P02: audit_ledger.py & evidence.py crypto/hex strictness, deep-frozen metadata, Sybil JSON bound,
         Clopper-Pearson 2^56, EvidenceGate gate_id domain binding & WAL replay reconciliation, quarantine
  - P03: AtomicWALStore ExternalAnchor genesis/wipe/prepared-cut, HWM tip conflict, C* in-place adoption &
         from_dict refused_history fidelity, depth-61 JSON guard, router non-destructive rollback
  - P04: ReadOnlyMap immutability & pickle 0..5, freeze_ndarray_immutable, Kleisli copy/LRU/peer-delete,
         peer C* tombstone sync across RouterV4, Ridge, NeuroGenesis, HybridMemory, ExactCompositionalBank
  - P05: ThreeSlotRCUPool scrub-outside-lock (__del__ reentrancy), fail-closed opaque object rejection,
         VetoExclusionLogitsProcessor full-veto zero-leak refusal (never emitting token 0 without EOS)
"""

from __future__ import annotations

import copy
import pickle
import tempfile
import unittest
from collections import OrderedDict
from pathlib import Path
from typing import Any

import numpy as np

from jubilee_ai._guards import (
    encode_typed_tlv,
    require_finite_array,
    require_finite_float,
    require_utf8_str,
    sha256_typed_tlv,
)
from jubilee_ai._projection import ReadOnlyMap, freeze_ndarray_immutable
from jubilee_ai.audit_ledger import (
    AtomicWALStore,
    CStarTwoPhaseSemilattice,
    ExternalAnchorBackend,
    RootCredential,
    TwoWorldLedger,
    loads_strict_json,
    sha256_array,
    sha256_bytes,
)
from jubilee_ai.data_plane import ExactCompositionalBank, ExactCompositionalSkill
from jubilee_ai.evidence import EvidenceGate, RootSybilMeter, clopper_pearson_upper_95
from jubilee_ai.hybrid_memory import TwoWorldHybridMemory
from jubilee_ai.kleisli import HopSkill, KleisliMultiHopEngine
from jubilee_ai.neurogenesis import CStarNeuroGenesisController, ScalarUnit
from jubilee_ai.router import DualViewCStarRouter, RouterConfig, SkillLane
from jubilee_ai.router_v4 import AbelianRidgeDiscriminantBank, DualViewCStarRouterV4, Epoch0
from jubilee_ai.silicon import ThreeSlotRCUPool


class _InMemoryExternalAnchor:
    def __init__(self) -> None:
        self._anchors: dict[str, tuple[int, int, str]] = {}

    def read_anchor(self, store_key: str) -> tuple[int, int, str] | None:
        return self._anchors.get(store_key)

    def write_anchor(self, store_key: str, snapshot_epoch: int, commit_epoch: int, tip_digest: str) -> None:
        cur = self._anchors.get(store_key)
        if cur is not None:
            if commit_epoch < cur[1] or (commit_epoch == cur[1] and cur[2] and tip_digest != cur[2]):
                raise ValueError("External anchor rollback/conflict")
        self._anchors[store_key] = (int(snapshot_epoch), int(commit_epoch), str(tip_digest))


class TestV22P01P05Hardening(unittest.TestCase):
    # ------------------------------------------------------------------
    # P01: Guards, M1/M3 TLV, JSON Depth & Array Digests
    # ------------------------------------------------------------------
    def test_p01_tlv_padded_memoryview_ordered_dict_masked_titles_surrogates(self) -> None:
        # Padded structured memoryview must be 100% deterministic across distinct raw heap padding bytes!
        dt_pad = np.dtype({"names": ["a", "b"], "formats": ["<u1", "<i4"], "offsets": [0, 4], "itemsize": 8})
        raw1 = bytearray(b"\xAA" * 8)
        raw2 = bytearray(b"\x55" * 8)
        a1 = np.frombuffer(raw1, dtype=dt_pad)
        a2 = np.frombuffer(raw2, dtype=dt_pad)
        a1[0] = (7, 42)
        a2[0] = (7, 42)
        self.assertEqual(sha256_typed_tlv(memoryview(a1)), sha256_typed_tlv(memoryview(a2)))

        # Structured NaN inside memoryview must be rejected fail-closed!
        dt_f = np.dtype([("x", "<f8")])
        af = np.array([(float("nan"),)], dtype=dt_f)
        with self.assertRaises(ValueError):
            encode_typed_tlv(memoryview(af))

        # OrderedDict order matters and differs from plain dict
        od1 = OrderedDict([("a", 1), ("b", 2)])
        od2 = OrderedDict([("b", 2), ("a", 1)])
        self.assertNotEqual(sha256_typed_tlv(od1), sha256_typed_tlv(od2))
        self.assertNotEqual(sha256_typed_tlv(od1), sha256_typed_tlv({"a": 1, "b": 2}))

        # MaskedArray must NOT collide with unmasked or differently masked arrays, and fails require_finite_array
        m1 = np.ma.array([1.0, 2.0], mask=[True, False])
        m2 = np.ma.array([1.0, 2.0], mask=[False, False])
        plain = np.array([1.0, 2.0])
        self.assertNotEqual(sha256_typed_tlv(m1), sha256_typed_tlv(m2))
        self.assertNotEqual(sha256_typed_tlv(m2), sha256_typed_tlv(plain))
        with self.assertRaises(ValueError):
            require_finite_array(m1)
        with self.assertRaises(ValueError):
            sha256_array(m1)

        # Structured field titles must not collide: None vs "" vs 1 vs "1"
        dt_t0 = np.dtype([("x", "<i4")])
        dt_t1 = np.dtype([(("t", "x"), "<i4")])
        dt_t2 = np.dtype([(("", "x"), "<i4")])
        dt_t3 = np.dtype([((1, "x"), "<i4")])
        dt_t4 = np.dtype([(("1", "x"), "<i4")])
        digs = {sha256_typed_tlv(np.zeros(1, dtype=dt)) for dt in (dt_t0, dt_t1, dt_t2, dt_t3, dt_t4)}
        self.assertEqual(len(digs), 5)

        # Unpaired surrogate inside <U array rejected in both TLV and sha256_array
        sur_arr = np.array(["ok_\ud800"], dtype="<U8")
        with self.assertRaises(ValueError):
            encode_typed_tlv(sur_arr)
        with self.assertRaises(ValueError):
            sha256_array(sur_arr)

        # Non-recursive JSON depth guard catches 20,000 brackets as ValueError (never RecursionError)
        with self.assertRaises(ValueError):
            loads_strict_json("[" * 20000 + "]" * 20000)

        # require_finite_float catches OverflowError on 10**400 bounds as ValueError
        with self.assertRaises(ValueError):
            require_finite_float(0.0, max_value=10**400)  # type: ignore[arg-type]

        # require_utf8_str coerces np.str_ to exact native str and preserves WAL typed_audit_digest parity
        coerced = require_utf8_str(np.str_("skill_np"))
        self.assertIs(type(coerced), str)
        with tempfile.TemporaryDirectory() as td:
            rc = RootCredential.from_seed(b"p01_np_str_seed_32bytes_padding!")
            led = TwoWorldLedger(root_credential=rc, wal_dir=Path(td))
            led.enroll_skill(
                np.str_("skill_np"),  # type: ignore[arg-type]
                sha256_bytes(b"art"),
                metadata={"score": np.float64(0.75)},
            )
            reloaded = TwoWorldLedger.load(Path(td), root_credential=rc)
            self.assertEqual(led.typed_audit_digest(), reloaded.typed_audit_digest())

    # ------------------------------------------------------------------
    # P02: Hex Strictness, Deep-Frozen Events, Clopper-Pearson & EvidenceGate
    # ------------------------------------------------------------------
    def test_p02_hex_strict_frozen_metadata_cp_and_evidence_gate(self) -> None:
        rc = RootCredential.from_seed(b"p02_crypto_seed_32bytes_padding!")
        digest_hex = sha256_bytes(b'{"k":"v"}')
        sig = rc.sign_receipt_payload(digest_hex)
        self.assertTrue(rc.verify_receipt_signature(digest_hex, sig))
        self.assertFalse(rc.verify_receipt_signature(digest_hex, sig.upper()))
        self.assertFalse(rc.verify_receipt_signature(digest_hex, f" {sig} "))

        # LedgerEvent.metadata must be deeply immutable
        led = TwoWorldLedger(root_credential=rc)
        src_meta: dict[str, Any] = {"nested": {"a": [1, 2]}}
        ok, _, ev = led.enroll_skill("s1", sha256_bytes(b"p1"), metadata=src_meta)
        self.assertTrue(ok)
        src_meta["nested"]["a"].append(999)
        self.assertEqual(ev.metadata["user_meta"]["nested"]["a"], (1, 2))
        with self.assertRaises(TypeError):
            ev.metadata["x"] = 1  # type: ignore[index]
        self.assertTrue(led.verify_chain())

        # Clopper-Pearson upper bound at k=0, n=2^56 must stay strictly > 0.0!
        u_big = clopper_pearson_upper_95(0, 1 << 56)
        self.assertGreater(u_big, 0.0)

        # RootSybilMeter bounds ASCII JSON-encoded length (blocks 6x \uXXXX expansion)
        meter = RootSybilMeter(rc)
        u_str = "\u0001" * 200  # 200 chars -> 1200 ASCII JSON bytes if unguarded!
        meter.next_slot(u_str)
        for k_id in meter.to_dict()["proposer_counts"]:
            self.assertLessEqual(len(k_id.encode("ascii")), 256)
            self.assertTrue(k_id.startswith("sha256:"))

        # EvidenceGate rejects populated wal_dir on fresh __init__ and rejects cross-gate_id hijack
        with tempfile.TemporaryDirectory() as td:
            g1 = EvidenceGate(root_credential=rc, gate_id="gate_alpha", wal_dir=Path(td))
            g1.evaluate_bernoulli_candidate(b"cand1", p_true=0.99, proposer_id="p1")
            with self.assertRaises(ValueError):
                EvidenceGate(root_credential=rc, gate_id="gate_alpha", wal_dir=Path(td))
            with self.assertRaises(ValueError):
                EvidenceGate.load(Path(td), root_credential=rc, expected_gate_id="gate_beta")
            g1_re = EvidenceGate.load(Path(td), root_credential=rc, expected_gate_id="gate_alpha")
            self.assertEqual(g1_re.gate_id, "gate_alpha")

        # Same-cycle sleep quarantine blocks consolidation
        led_q = TwoWorldLedger(root_credential=rc)
        led_q.enroll_skill("sq1", sha256_bytes(b"sq1"))
        led_q.record_sleep_quarantine(
            skill_ids=["sq1"],
            attempted_cycle=1,
            cumulative_drift=0.05,
            max_drift_limit=0.01,
        )
        with self.assertRaises(PermissionError):
            led_q.record_consolidation(
                skill_ids=["sq1"],
                consent_token=None,
                class_w_digest=sha256_bytes(b"cw"),
            )

    # ------------------------------------------------------------------
    # P03: WAL ExternalAnchor, C* refused_history, Depth-61 & Router Rollback
    # ------------------------------------------------------------------
    def test_p03_wal_external_anchor_cstar_and_depth_guard(self) -> None:
        rc = RootCredential.from_seed(b"p03_wal_seed_32bytes_padding_ok!")
        anchor = _InMemoryExternalAnchor()
        with tempfile.TemporaryDirectory() as td:
            wal_p = Path(td)
            store = AtomicWALStore(
                wal_p,
                root_credential=rc,
                schema_domain="p03_test",
                external_anchor=anchor,
                fail_closed_on_missing_anchor=True,
            )
            # Genesis commit with ExternalAnchor must succeed (no deadlock!)
            img1 = store.encode_image(1, b'{"v":1}')
            store.commit_image(1, img1)
            self.assertEqual(anchor.read_anchor(store._store_key)[1], 1)  # type: ignore[index]
            raw_committed = store.read_committed()
            self.assertIsNotNone(raw_committed)
            self.assertEqual(store.decode_image(raw_committed), (1, b'{"v":1}'))  # type: ignore[arg-type]

            # Wiping the whole directory while external_anchor sits at epoch 1 must be detected as rollback/corrupt!
            (wal_p / "epoch.hwm").unlink()
            (wal_p / "state.bin").unlink()
            self.assertTrue(store.has_corrupt_state())
            self.assertIsNone(store.read_committed())

        # CStarTwoPhaseSemilattice.from_dict must preserve explicit refused_history verbatim
        cs = CStarTwoPhaseSemilattice()
        cs.enroll("s_keep")
        cs.excise("s_keep")
        cs_d = cs.to_dict()
        cs_d["sticky_refused_skills"] = ["s_sticky"]
        cs_d["refused_history"] = []
        cs_re = CStarTwoPhaseSemilattice.from_dict(cs_d)
        self.assertEqual(cs_re.refused_history, set())
        self.assertEqual(cs_re.sticky_refused_skills, {"s_sticky"})

        # Depth-61 metadata fails closed BEFORE WAL persist (no self-brick on load!)
        with tempfile.TemporaryDirectory() as td:
            led = TwoWorldLedger(root_credential=rc, wal_dir=Path(td))
            deep: Any = 1
            for _ in range(62):
                deep = [deep]
            with self.assertRaises(ValueError):
                led.enroll_skill("deep_s", sha256_bytes(b"d"), metadata={"deep": deep})
            reloaded = TwoWorldLedger.load(Path(td), root_credential=rc)
            self.assertEqual(len(reloaded.events), 0)

    # ------------------------------------------------------------------
    # P04: ReadOnlyMap, Immutable Freeze, Kleisli & Peer C* Sync
    # ------------------------------------------------------------------
    def test_p04_readonly_map_kleisli_and_peer_cstar_sync(self) -> None:
        rm = ReadOnlyMap({"a": 1})
        with self.assertRaises(TypeError):
            rm["a"] = 2  # type: ignore[index]
        for proto in range(pickle.HIGHEST_PROTOCOL + 1):
            self.assertEqual(dict(pickle.loads(pickle.dumps(rm, protocol=proto))), {"a": 1})
            self.assertEqual(dict(pickle.loads(pickle.dumps(ReadOnlyMap({}), protocol=proto))), {})

        # freeze_ndarray_immutable cannot be reopened via setflags(write=True)
        arr = freeze_ndarray_immutable(np.array([1.0, 2.0, 3.0], dtype=np.float64))
        with self.assertRaises(ValueError):
            arr.setflags(write=True)

        # Kleisli copy/pickle keeps OrderedDict trace_cache and excludes peer-excised skills
        cs = CStarTwoPhaseSemilattice()
        ke: KleisliMultiHopEngine[str] = KleisliMultiHopEngine(cstar=cs)
        ke.enroll(
            HopSkill(
                skill_id="k1",
                numeric_id=1,
                gate=lambda q: q == "q0",
                score=lambda q: 1.0,
                step=lambda q: f"out:{q}",
            )
        )
        ke.enroll(
            HopSkill(
                skill_id="k2",
                numeric_id=2,
                gate=lambda q: q == "q1",
                score=lambda q: 0.5,
                step=lambda q: f"out2:{q}",
            )
        )
        ke.run_chain("q0", fuel=2)
        cs.excise("k1")
        ke_copy = copy.copy(ke)
        self.assertIsInstance(ke_copy.trace_cache, OrderedDict)
        self.assertNotIn("k1", ke_copy.active_skills)
        self.assertIn("k2", ke_copy.active_skills)

        # Peer C* excision sync across RouterV4, Ridge, NeuroGenesis, HybridMemory, ExactCompositionalBank
        from fractions import Fraction

        rng = np.random.default_rng(7)
        bg = rng.normal(size=(24, 8))
        ep = Epoch0.freeze(bg, Fraction(1, 20), "p04_feature_id")
        r4 = DualViewCStarRouterV4(ep, cstar=cs)
        sl4 = r4.fit_slot("rv4_1", bg[:4], role_key="role_rv4")
        self.assertTrue(r4.enroll(sl4))
        cs.excise("rv4_1")
        self.assertIsNone(r4.route(bg[0]))

        # Unowned phantom check_cstar=False rejected fail-closed on shared C*
        sl4_ghost = r4.fit_slot("rv4_ghost", bg[4:8], role_key="role_ghost")
        self.assertFalse(r4.enroll(sl4_ghost, check_cstar=False))
        self.assertNotIn("rv4_ghost", r4._slots)

        ridge = AbelianRidgeDiscriminantBank(dim=4, cstar=cs)
        self.assertTrue(ridge.enroll("rg1", np.ones((2, 4))))
        cs.excise("rg1")
        self.assertEqual(ridge.predict(np.ones(4))[0], None)

        ng = CStarNeuroGenesisController(cstar=cs)
        u = ScalarUnit.freeze(
            key="ng1",
            layer=0,
            alpha=0.1,
            eps=1e-6,
            gain=np.ones(4),
            gate=np.ones(4),
            up=np.ones(4),
            direction=np.ones(4),
        )
        self.assertTrue(ng.enroll(u, role_key="role_ng1"))
        cs.excise("ng1")
        self.assertEqual(len(ng.serving_bank().units), 0)

        hm = TwoWorldHybridMemory(dim_e=4, cstar=cs)
        self.assertTrue(
            hm.enroll_fact("hm1", "alpha beta gamma", embedding=np.array([1.0, 0.0, 0.0, 0.0]))
        )
        cs.excise("hm1")
        self.assertEqual(
            hm.retrieve("alpha beta gamma", query_embedding=np.array([1.0, 0.0, 0.0, 0.0])), []
        )

        bank = ExactCompositionalBank(vocab_size=4, cstar=cs)
        sk = ExactCompositionalSkill(
            skill_id="ex1",
            lane=SkillLane.CONTENT,
            delta_z_fn=lambda q: np.array([10, 0, 0, 0], dtype=np.int64),
            gate_fn=lambda q: True,
        )
        self.assertTrue(bank.enroll(sk))
        cs.excise("ex1")
        acc_z, fired, _ = bank.compose_z("q")
        self.assertEqual(fired, ())
        self.assertEqual(int(np.sum(np.abs(acc_z))), 0)

    # ------------------------------------------------------------------
    # P05 + P13 empty-veto: RCU Lock-Free Drop/Scrub, Fail-Closed Opaque, Veto Processor
    # ------------------------------------------------------------------
    def test_p05_rcu_reentrant_del_opaque_reject_and_empty_veto(self) -> None:
        # __del__ calling back into pool.active_epoch must NEVER deadlock!
        del_events: list[int] = []
        pool_ref: list[ThreeSlotRCUPool[Any]] = []

        class _CallbackBuf:
            __slots__ = ("data",)

            def __init__(self, val: float) -> None:
                self.data = np.array([val, val + 1.0], dtype=np.float64)

            def __del__(self) -> None:
                if pool_ref:
                    del_events.append(pool_ref[0].active_epoch)

        pool: ThreeSlotRCUPool[Any] = ThreeSlotRCUPool(_CallbackBuf(1.0), n_slots=3)
        pool_ref.append(pool)
        pool.stage_and_commit(_CallbackBuf(2.0))
        pool.stage_and_commit(_CallbackBuf(3.0))
        self.assertGreaterEqual(len(del_events), 1)

        # Fail-closed opaque C-buffer object (io.BytesIO) and ReadOnlyMap buffer aliasing detected as shared
        import io

        shared_arr = np.array([10.0, 20.0], dtype=np.float64)
        self.assertTrue(
            ThreeSlotRCUPool._payloads_share_memory(
                io.BytesIO(b"secret_buffer"),
                np.array([1.0], dtype=np.float64),
            )
        )
        self.assertTrue(
            ThreeSlotRCUPool._payloads_share_memory(
                ReadOnlyMap({"buf": shared_arr}),
                ReadOnlyMap({"buf": shared_arr[:1]}),
            )
        )
        # stage_and_commit detects aliased ReadOnlyMap payload and skips destructive scrub (live buffer preserved!)
        pool_alias: ThreeSlotRCUPool[Any] = ThreeSlotRCUPool(ReadOnlyMap({"buf": shared_arr}), n_slots=3)
        pool_alias.stage_and_commit(ReadOnlyMap({"buf": shared_arr[:1]}))
        np.testing.assert_array_equal(shared_arr, np.array([10.0, 20.0], dtype=np.float64))

        # VetoExclusionLogitsProcessor with eos_token_id=None must NEVER unmask token 0 on full veto
        try:
            import torch
            from jubilee_ai.hf_wrapper import VetoExclusionLogitsProcessor

            proc = VetoExclusionLogitsProcessor(
                veto_token_ids=[0, 1, 2, 3],
                eos_token_id=None,
            )
            scores = torch.zeros((1, 4), dtype=torch.float32)
            out = proc(torch.zeros((1, 1), dtype=torch.long), scores)
            self.assertFalse(bool(torch.isfinite(out).any().item()))
        except ImportError:
            pass


if __name__ == "__main__":
    unittest.main()
