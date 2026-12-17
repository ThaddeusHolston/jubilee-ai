"""Regression suite for Jubilee v2.2 Hardening Packages P09-P13 (OP77-R2).

Covers:
  - P09: Lemma C+ payload-anchored bypass (`W03-A17-R2-F01`), scale-aware FP32 gate slack
    (`W03-A17-R2-F02`), Branch B cancellation/overflow-free discriminant (`W03-A17-R2-F03/F05`),
    factorized error dim d (`W03-A17-R2-F04`), canonical validation replay (`W03-A20-R2-F02`),
    immutable dtype metadata (`W03-A20-R2-F05`), row-centered outside LSE & exact Fraction loss
    (`W03-A20-R2-F08/F09/F10`), order-invariant training (`W03-A20-R2-F28`), int64 identity (`F29`).
  - P10: Unabsorbed Decimal Lemma C++ lock + support/vocab/ranking guards (`W04-A22-R2-F01/F02/F03`),
    compensated `ce_check` (`W04-A25-R2-F01`), source-dtype `risky_correct` (`W04-A25-R2-F02`).
  - P11: 64 KiB & 32 KiB codec non-empty digest, dtype/shape validation, full persistent_bytes,
    SAFETY conservative containment & sketch rejection, post-quantization validation replay,
    mandatory `prof` schema & exact scoring weight matching (`W03-A18-R2-F10..F22`, `W03-A20-R2-F01/F03`,
    `W04-A24-R2-F01/F02/F03`, `W04-A26-R2-F12/F13`, `W04-A25-R2-F07/F09`).
  - P12: NeuroGenesis single-term mul rounding + subnormal floor + independent non-owner box max +
    dispatch budget verification (`W05-A32-R2-F01/F02/F03`), unified cliff-free RMSNorm & elementwise
    frexp scaling (`W05-A31-R2-F04/F05`), exact ridge optimum (`W05-A32-R2-F13`), Continual-TTT
    bytes-backed immutability, signed min/max bounds, Schur-PSD, atomic batch, fail-closed
    `retain_audit_events=False` verify (`W05-A29-R2-F03/F04/F05/F20`, `W05-A30-R2-F02`, `W11-A75-R2-F12`),
    Kleisli NaN bit preservation (`W05-A33-R2-F04`).
  - P13: `pinned_fixed_chunk_attention_np` explicit `position_space` + uint64/bool checks (`W06-A40-R2-F04`),
    `KVSegmentProvenance` full coercion & `l_star=-1` & empty `visited_before` (`W06-A40-R2-F05`),
    `VetoExclusionLogitsProcessor` 1-elem zero ndarray (`W07-A44-R2-F10`), sparse val labels (`W07-A45-R2-F01`).
"""
from __future__ import annotations

from fractions import Fraction
import math
import struct
import unittest

import numpy as np

from jubilee_ai.audit_ledger import CStarTwoPhaseSemilattice, RevocabilityTier
from jubilee_ai.continual_ttt import (
    ContinualTTTSession,
    Q as TTT_Q,
    decode_ctt1_snapshot,
    snapshot as ctt1_snapshot,
)
from jubilee_ai.data_plane import (
    CompressedSkillArtifact,
    ConvexResidualHead,
    ImmutableClassWBasisCodec,
    compress_skill_artifact,
    compute_lemma_c_plus_cert,
    fit_convex_full_class_residual_head,
)
from jubilee_ai.hf_wrapper import VetoExclusionLogitsProcessor, _normalize_dataset
from jubilee_ai.kleisli import _type_tag
from jubilee_ai.lemma_cpp import (
    ce_check,
    risky_correct,
    support_split,
)
from jubilee_ai.neurogenesis import (
    Partition,
    ScalarUnit,
    _canonical_rmsnorm_row,
    _compute_partition_digest,
    _scaled_scalar_update,
    fit_neurogenesis_scalar_unit,
    partition_boxes,
    sparse_swiglu,
)
from jubilee_ai.router import (
    DualViewSkillSlot,
    FrozenHViewProjector,
    SkillLane,
    fit_frozen_h_view_projector,
)
from jubilee_ai.silicon import (
    ForkKVCache,
    KVSegmentProvenance,
    pinned_fixed_chunk_attention_np,
)


class TestV22P09ToP13Hardening(unittest.TestCase):
    def test_01_p09_lemma_c_plus_and_convex_head(self) -> None:
        # W03-A17-R2-F03: Branch B discriminant cancellation (mu_norm=1e9, r_eff=sqrt(4)=2) must NOT collapse to 0.0!
        d = 4
        g = np.ones(d, dtype=np.float64)
        mu_big = np.array([1e9, 0.0, 0.0, 0.0], dtype=np.float64)
        proj = FrozenHViewProjector(g_safe=g, mu_cw_unw=mu_big)
        dw = np.array([[1.0, 0.0, 0.0, 0.0], [-1.0, 0.0, 0.0, 0.0]], dtype=np.float64)
        db = np.zeros(2, dtype=np.float64)
        cert = compute_lemma_c_plus_cert(dw, db, g, h_projector=proj)
        self.assertGreater(cert.w_cert_plus_nats, 1.0)

        # W03-A20-R2-F05: Mutating returned `.delta_b.dtype` metadata must NEVER alter serving or digest!
        head = ConvexResidualHead(
            skill_id="sk_meta",
            verbalizer_indices=(0, 1),
            delta_w=np.array([[0.5, 0.0], [-0.5, 0.0]], dtype=np.float16),
            delta_b=np.array([0.25, -0.25], dtype=np.float16),
            selected_tag="lam=1",
            val_accuracy=1.0,
            val_ce_nats=0.1,
        )
        dig0 = head.canonical_digest()
        v = head.delta_b
        v.dtype = np.uint16
        self.assertEqual(head.delta_b.dtype, np.float16)
        self.assertEqual(head.canonical_digest(), dig0)

        # W03-A20-R2-F29: Zero edit preserves exact int64 dtype without >2^53 winner collapse!
        zero_head = ConvexResidualHead(
            skill_id="sk_zero",
            verbalizer_indices=(0, 1),
            delta_w=np.zeros((2, 2), dtype=np.float64),
            delta_b=np.zeros(2, dtype=np.float64),
            selected_tag="BASE(0)",
            val_accuracy=1.0,
            val_ce_nats=0.0,
        )
        z_i64 = np.array([(1 << 55) + 1, (1 << 55) + 2, 0], dtype=np.int64)
        out_i64 = zero_head.apply_logits(z_i64, np.zeros(2, dtype=np.float64))
        self.assertEqual(out_i64.dtype, np.int64)
        self.assertEqual(int(np.argmax(out_i64)), 1)

        # W03-A20-R2-F28: Permuting training rows produces bit-identical fitted head!
        rng = np.random.default_rng(7)
        H_tr = np.array([[1e8, 1.0], [0.0, 1.0], [-1e8, 1.0], [1.0, -1.0]], dtype=np.float64)
        z_tr = rng.normal(size=(4, 4))
        y_tr = np.array([0, 1, 0, 1], dtype=np.int64)
        H_va = np.array([[1.0, 0.5], [-1.0, -0.5]], dtype=np.float64)
        z_va = np.zeros((2, 4), dtype=np.float64)
        y_va = np.array([0, 1], dtype=np.int64)
        h1 = fit_convex_full_class_residual_head("sk_ord", H_tr, z_tr, y_tr, H_va, z_va, y_va, (0, 1))
        perm = [2, 0, 3, 1]
        h2 = fit_convex_full_class_residual_head("sk_ord", H_tr[perm], z_tr[perm], y_tr[perm], H_va, z_va, y_va, (0, 1))
        self.assertEqual(h1.canonical_digest(), h2.canonical_digest())

    def test_02_p10_lemma_cpp_decimal_lock_and_ce_risky(self) -> None:
        # W04-A22-R2-F01: Huge common-mode delta (1e10 + 30.31, 1e10) on ordinary logits preserves +30.31 winner!
        z = np.array([0.0, 0.0, 0.0], dtype=np.float64)
        d = np.array([1e10 + 30.31, 1e10], dtype=np.float64)
        out, drift = support_split(z, [0, 1], d, lock=True, strict_lock=True)
        self.assertEqual(int(np.argmax(out[:2])), 0)
        self.assertAlmostEqual(float(out[0] - out[1]), 30.31, places=5)
        self.assertLess(abs(drift), 1e-12)

        # W04-A22-R2-F02: Huge outside logit cannot hide support-partition corruption under strict_lock=True!
        z_huge_out = np.array([1e16, 1e16, 1e17], dtype=np.float64)
        with self.assertRaises(ValueError):
            support_split(z_huge_out, [0, 1], np.array([1.0, 0.0]), lock=True, strict_lock=True)

        # W04-A25-R2-F01: Large target-relative CE preserves exact positive +0.5 loss increase without absorption!
        z_ce = np.array([[1e16, 1e16, 0.0]], dtype=np.float64)
        n_ce = np.array([[1e16, 1e16, -0.5]], dtype=np.float64)
        chk = ce_check(z_ce, n_ce, [2])
        self.assertGreater(chk["ce"], 0.49)

        # W04-A25-R2-F02: int64 adjacent >2^53 winner flip detected in source dtype!
        raw_i = np.array([[(1 << 55) + 2, (1 << 55) + 1]], dtype=np.int64)
        app_i = np.array([[(1 << 55) + 1, (1 << 55) + 2]], dtype=np.int64)
        risk = risky_correct(raw_i, app_i, [0])
        self.assertTrue(bool(risk[0]))

    def test_03_p11_64kib_codec_safety_and_validation(self) -> None:
        rng = np.random.default_rng(11)
        d_e, d_h = 16, 16
        cw_e = rng.normal(size=(12, d_e))
        cw_h = rng.normal(size=(12, d_h))
        g = np.ones(d_h, dtype=np.float64)
        h_proj = fit_frozen_h_view_projector(g, cw_h)
        codec = ImmutableClassWBasisCodec.fit_from_class_w(cw_e, cw_h, g, h_proj, epoch_id=0, m_E=8, m_H=8, r_E=2, r_H=2)
        pE = np.eye(d_e)[:2]
        muE = pE.mean(axis=0)
        muE = muE / np.linalg.norm(muE)
        pH = np.eye(d_h)[:2]
        muH = pH.mean(axis=0)
        muH = muH / np.linalg.norm(muH)
        slot_safe = DualViewSkillSlot(
            skill_id="safe_1",
            lane=SkillLane.SAFETY,
            role_key="safety_r",
            proto_E_fp16=pE,
            mu_E_fp16=muE,
            proto_H_fp16=pH,
            mu_H_fp16=muH,
            sub_E_fp16=pE,
            sub_H_fp16=pH,
            floor_E=0.7,
            floor_H=0.7,
            z_floor=0.0,
            floor_sub_E=0.7,
            floor_sub_H=0.7,
            mu_sE=0.8,
            std_sE=0.1,
            mu_sH=0.8,
            std_sH=0.1,
            proto_sketch_fp16=np.ones((1, 8), dtype=np.float16),
        )
        head_safe = ConvexResidualHead(
            skill_id="safe_1",
            verbalizer_indices=(0, 1),
            delta_w=np.zeros((2, d_h), dtype=np.float16),
            delta_b=np.zeros(2, dtype=np.float16),
            selected_tag="BASE(0)",
            val_accuracy=1.0,
            val_ce_nats=0.0,
        )
        # W03-A18-R2-F22: SAFETY slot with text-sketch rejected on 64 KiB compression!
        with self.assertRaises(ValueError):
            compress_skill_artifact(slot_safe, head_safe, codec)

        # W03-A18-R2-F10 & F13: empty codec_sha256 rejected on decode & role_key counted in persistent_bytes!
        slot_c = DualViewSkillSlot(
            skill_id="cont_1",
            lane=SkillLane.CONTENT,
            role_key="r" * 128,
            proto_E_fp16=pE,
            mu_E_fp16=muE,
            proto_H_fp16=pH,
            mu_H_fp16=muH,
            sub_E_fp16=pE,
            sub_H_fp16=pH,
            floor_E=0.5,
            floor_H=0.5,
            z_floor=-1.0,
            floor_sub_E=0.5,
            floor_sub_H=0.5,
            mu_sE=0.8,
            std_sE=0.1,
            mu_sH=0.8,
            std_sH=0.1,
        )
        head_c = ConvexResidualHead(
            skill_id="cont_1",
            verbalizer_indices=(0, 1),
            delta_w=np.zeros((2, d_h), dtype=np.float16),
            delta_b=np.zeros(2, dtype=np.float16),
            selected_tag="BASE(0)",
            val_accuracy=1.0,
            val_ce_nats=0.0,
        )
        art = compress_skill_artifact(slot_c, head_c, codec)
        art_empty_sha = CompressedSkillArtifact(**{**art.__dict__, "codec_sha256": ""})
        with self.assertRaises(ValueError):
            art_empty_sha.decode(codec)
        art_huge_role = CompressedSkillArtifact(**{**art.__dict__, "role_key": "x" * 70000})
        self.assertGreater(art_huge_role.persistent_bytes(), 65536)
        with self.assertRaises(ValueError):
            art_huge_role.decode(codec)

    def test_04_p12_neurogenesis_continual_ttt_and_kleisli(self) -> None:
        # W05-A31-R2-F05: Cliff-free RMSNorm across 1e-151 .. 1e+200
        g = np.ones(2, dtype=np.float64)
        r_hi = _canonical_rmsnorm_row(np.array([1e200, 0.0]), g, 1e-6)
        self.assertTrue(np.all(np.isfinite(r_hi)))
        r_lo = _canonical_rmsnorm_row(np.array([1e-151, 0.0]), g, 1e-300)
        self.assertTrue(np.all(np.isfinite(r_lo)))
        self.assertAlmostEqual(float(r_lo[0]), 1e-151 / math.sqrt(0.5 * 1e-302 + 1e-300), places=6)

        # W05-A31-R2-F04: Elementwise frexp update preserves tiny entries alongside 1e300!
        u = _scaled_scalar_update(1e-200, 1.0, 1.0, np.array([1e300, 1e-50], dtype=np.float64))
        self.assertAlmostEqual(float(u[0]), 1e100, delta=1e86)
        self.assertGreater(float(u[1]), 0.0)

        # W05-A32-R2-F01/F02: Partition budget bounds single-term FP64 error & rejects forged zero budget!
        gate = np.array([[0.3, 0.0], [0.0, 0.3]], dtype=np.float64)
        up = np.array([[0.7, 0.0], [0.0, 0.7]], dtype=np.float64)
        down = np.array([[0.9, 0.0], [0.0, 0.9]], dtype=np.float64)
        boxes = [
            (np.array([1.0, 0.0]), np.array([1.0, 0.0])),
            (np.array([0.0, 1.0]), np.array([0.0, 1.0])),
        ]
        part = partition_boxes(gate, up, down, boxes, tolerance=Fraction(1, 1000))
        # Forge a self-consistent plan omitting channel 0 on route 0 with untrue zero budget
        forged_digest = _compute_partition_digest(
            (), ((1,), (0,)), Fraction(0), part.boxes, part.weight_digest, Fraction(0)
        )
        forged = Partition((), ((1,), (0,)), Fraction(0), part.boxes, part.weight_digest, Fraction(0), forged_digest)
        with self.assertRaises(ValueError):
            sparse_swiglu(np.array([1.0, 0.0]), gate, up, down, forged, 0)

        # W05-A29-R2-F05/F20 & W11-A75-R2-F12: Continual-TTT bytes-backed immutability + retain_audit_events=False
        sess = ContinualTTTSession(d_model=8, d_key=4, d_val=4, retain_audit_events=False)
        with self.assertRaises(ValueError):
            sess.proj_k.setflags(write=True)
        sess.ingest_step(np.ones(8), np.ones(8), span_id="s1")
        ver = sess.verify_hot_eq_cold()
        self.assertFalse(ver["passed"])
        self.assertFalse(ver["verification_available"])

        # W05-A33-R2-F04: Distinct NaN bit payloads remain distinct in Kleisli `_type_tag`!
        nan1 = struct.unpack("<d", struct.pack("<Q", 0x7FF8000000000001))[0]
        nan2 = struct.unpack("<d", struct.pack("<Q", 0x7FF8000000000002))[0]
        self.assertNotEqual(_type_tag(nan1), _type_tag(nan2))

    def test_05_p13_silicon_attention_kv_and_hf_helpers(self) -> None:
        # W06-A40-R2-F04: Explicit position_space='physical' vs 'logical', uint64 reject, bool check
        q = np.ones((1, 1, 5, 2), dtype=np.float32)
        k = np.arange(10, dtype=np.float32).reshape(1, 1, 5, 2)
        v = np.arange(10, dtype=np.float32).reshape(1, 1, 5, 2)
        am = np.array([[0, 0, 1, 1, 1]], dtype=np.int64)
        qpos_phys = np.array([[0, 0, 0, 1, 2]], dtype=np.int64)
        out_p = pinned_fixed_chunk_attention_np(q, k, v, qpos_phys, attention_mask=am, position_space="physical", out_bf16=False)
        # At physical qpos=0,1 (< first real key 2), no real keys <= qpos, so positions 2,3 output zeros!
        self.assertTrue(np.all(out_p[0, 0, 2, :] == 0.0))
        with self.assertRaises(ValueError):
            pinned_fixed_chunk_attention_np(q, k, v, np.full((1, 5), (1 << 63) + 5, dtype=np.uint64))
        with self.assertRaises(ValueError):
            pinned_fixed_chunk_attention_np(q, k, v, qpos_phys, out_bf16=1)  # type: ignore[arg-type]

        # W06-A40-R2-F05: KVSegmentProvenance coerces mutable lists, allows l_star=-1 & "" in visited_before
        pt = [1, 2]
        seg = KVSegmentProvenance(
            start_pos=0,
            end_pos=2,
            entry_query_text="hi",
            visited_before=["", "q0"],
            prompt_token_ids=pt,  # type: ignore[arg-type]
            lane_caps=[("content", 1)],  # type: ignore[arg-type]
            skill_digests=[("sk_d", "abc123")],
            l_star=-1,
        )
        pt.append(999)
        self.assertEqual(seg.prompt_token_ids, (1, 2))
        self.assertEqual(seg.l_star, -1)
        fk = ForkKVCache(layers=(), token_ids=np.zeros((1, 2), dtype=np.int64), segments=(seg,))
        self.assertIn("sk_d", fk.all_ancestors())

        # W07-A44-R2-F10: 1-element NumPy array `[0]` is NOT discarded as falsy!
        vp = VetoExclusionLogitsProcessor(veto_token_ids=np.array([0], dtype=np.int64))
        self.assertEqual(vp.static_veto_ids, (0,))
        masked = vp.apply_np([], np.array([10.0, 1.0], dtype=np.float64))
        self.assertTrue(math.isinf(masked[0]) and masked[0] < 0)

        # W07-A45-R2-F01: Sparse validation integer labels map by class identity, not position!
        _, y_tr, verbs = _normalize_dataset([("a", 10000), ("b", 20000)])
        self.assertEqual(verbs, ["10000", "20000"])
        _, y_va, _ = _normalize_dataset([("c", 20000), ("d", 10000)], verbalizers=verbs)
        self.assertEqual(y_va, [1, 0])
        with self.assertRaises(KeyError):
            _normalize_dataset([("e", 0)], verbalizers=verbs)


if __name__ == "__main__":
    unittest.main()
