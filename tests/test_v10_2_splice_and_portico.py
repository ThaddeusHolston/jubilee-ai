# SPDX-License-Identifier: Apache-2.0
"""Comprehensive `-O -B` test suite for `jubilee_ai.splice_radix` (D05 SPLICE) and
`jubilee_ai.portico_cell` (D06 PORTICO × D05 SPLICE dual-tree fusion).

Zero `assert` statements (`python -O -B` safe). Pure Apache-2.0 public modules only.
"""

from __future__ import annotations

import ast
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import random
import time
import unittest
from unittest import mock

import numpy as np

from jubilee_ai._ed25519 import ed25519_public_key, ed25519_sign
from jubilee_ai.audit_ledger import CStarTwoPhaseSemilattice
from jubilee_ai.hybrid_memory import TwoWorldHybridMemory
from jubilee_ai import portico_cell as pc
from jubilee_ai import splice_radix as sr

SEED = bytes(range(32))
PUB = ed25519_public_key(SEED)
SEED_ALT = bytes(range(32, 64))
PUB_ALT = ed25519_public_key(SEED_ALT)


def _sign(msg: bytes) -> bytes:
    return ed25519_sign(SEED, msg)


def _key16(n: int) -> bytes:
    return n.to_bytes(16, "big")


def _h(data: bytes) -> bytes:
    return sha256(data).digest()


def _enumeration_oracle(bounds: list[tuple[int, int, int]]) -> tuple[str, int | None]:
    """Independent corner oracle over all single Byzantine ballot replacements (M=7, T=4, B=1)."""
    winners = set()
    for vals in product(*[set((lo, hi)) for lo, hi, _ in bounds]):
        votes = []
        for j in range(pc.M):
            active = [i for i, r in enumerate(bounds) if r[2] & (1 << j)]
            winner = next(
                (
                    i
                    for i in active
                    if vals[i] >= pc.TAU
                    and all(i == k or vals[i] >= vals[k] + pc.GAP for k in active)
                ),
                None,
            )
            votes.append(winner)
        for j, val in product(range(pc.M), (0, 1, None)):
            changed = votes.copy()
            changed[j] = val
            winners.add(next((i for i in (0, 1) if changed.count(i) >= pc.T), None))
    if winners == {None}:
        return "no", None
    if len(winners) == 1:
        return "yes", next(iter(winners))
    return "uncertain", None


class TestSpliceRadix(unittest.TestCase):
    def test_01_hot_eq_cold_random_patch_and_two_root_proofs(self) -> None:
        rng = random.Random(87)
        tree = None
        items: dict[int, sr.Tip | None] = {}
        cfg = _h(b"splice-cfg-random")
        keys = [rng.getrandbits(256) for _ in range(100)]
        for _ in range(400):
            delta = {
                k: rng.choice([sr.splice_tip(k, _h(sr.splice_key_bytes(k)), 0), None])
                for k in rng.sample(keys, rng.randrange(1, 19))
            }
            tree = sr.splice_patch(tree, delta)
            items.update(delta)
            cold_tree = sr.splice_cold([tip for tip in items.values() if tip is not None])
            self.assertEqual(sr.splice_root(cfg, tree), sr.splice_root(cfg, cold_tree))
            self.assertEqual(
                [tip.lo for tip in sr.splice_leaves(tree)],
                sorted(k for k, v in items.items() if v is not None),
            )
            for k, tip in delta.items():
                after = sr.splice_root(cfg, sr.splice_patch(tree, {k: None})) if tip is not None else None
                proof = sr.splice_prove(tree, k)
                self.assertTrue(
                    sr.splice_verify(
                        cfg,
                        sr.splice_root(cfg, tree),
                        k,
                        tip.v if tip is not None else None,
                        proof,
                        deleted_root=after,
                    )
                )

    def test_02_worst_case_comb_mutants_and_6_factorial_permutations(self) -> None:
        cfg = _h(b"splice-ctx-shape")
        vals = [sr.splice_tip(k, _h(sr.splice_key_bytes(k)), 0) for k in [0] + [1 << i for i in range(256)]]
        comb = sr.splice_cold(vals)
        wire = sr.splice_prove(comb, 0)
        old_root = sr.splice_root(cfg, comb)
        new_root = sr.splice_root(cfg, sr.splice_cold(vals[1:]))
        self.assertEqual(len(wire), 8520)
        self.assertTrue(sr.splice_verify(cfg, old_root, 0, vals[0].v, wire, deleted_root=new_root))
        self.assertFalse(sr.splice_verify(cfg, old_root, 0, None, wire))
        self.assertFalse(sr.splice_verify(cfg, old_root, 0, vals[0].v, wire, deleted_root=old_root))

        for bad in (wire[:-1], wire + b"\x00", wire[:72] + wire[105:] + wire[72:105], None, bytearray(wire), b""):
            self.assertFalse(sr.splice_verify(cfg, old_root, 0, vals[0].v, bad))  # type: ignore[arg-type]

        # Flip every single bit of every proof byte on a 5-leaf tree
        small = sr.splice_cold(vals[:5])
        small_root = sr.splice_root(cfg, small)
        for x in vals[:5]:
            pr = sr.splice_prove(small, x.lo)
            for j in range(len(pr)):
                flipped = pr[:j] + bytes([pr[j] ^ 1]) + pr[j + 1 :]
                self.assertFalse(sr.splice_verify(cfg, small_root, x.lo, x.v, flipped))

        # Full 6! = 720 insertion permutations yield identical root
        target6 = sr.splice_root(cfg, sr.splice_cold(vals[:6]))
        for perm in permutations(vals[:6]):
            t = None
            for tip in perm:
                t = sr.splice_patch(t, {tip.lo: tip})
            self.assertEqual(sr.splice_root(cfg, t), target6)

        # Empty tree and singleton deletion edge cases
        self.assertTrue(sr.splice_verify(cfg, sr.splice_root(cfg, None), 1, None, sr.splice_prove(None, 1)))
        self.assertFalse(sr.splice_verify(cfg, old_root, True, None, wire))  # type: ignore[arg-type]
        self.assertFalse(sr.splice_verify(cfg, old_root, 0, vals[0].v, wire, deleted_root=b""))
        single = vals[0]
        self.assertTrue(
            sr.splice_verify(
                cfg,
                sr.splice_root(cfg, single),
                0,
                single.v,
                sr.splice_prove(single, 0),
                deleted_root=sr.splice_root(cfg, None),
            )
        )

    def test_03_shard_grafting_canonical_byte_parity(self) -> None:
        cfg = _h(b"splice-graft")
        rng = random.Random(20261218)
        for n in (0, 1, 2, 13, 257, 1000):
            tips = [sr.splice_tip(k, _h(sr.splice_key_bytes(k)), i) for i in range(n) for k in [rng.getrandbits(256)]]
            ref = sr.splice_cold(tips)
            ref_root = sr.splice_root(cfg, ref)
            for bits in (0, 1, 2, 4, 8):
                buckets: list[dict[int, sr.Tip]] = [{} for _ in range(1 << bits)]
                shift = 256 - bits
                for tip in tips:
                    idx = (tip.lo >> shift) if bits > 0 else 0
                    buckets[idx][tip.lo] = tip
                parts = [sr.splice_patch(None, m) for m in buckets]
                top = sr.splice_top_tree(parts, bits)
                self.assertEqual(sr.splice_root(cfg, top), ref_root)
                sample_keys = [rng.getrandbits(256) for _ in range(25)] + [t.lo for t in tips[:25]]
                for k in sample_keys:
                    dist_p = sr.splice_distributed_proof(top, k, parts, bits)
                    mono_p = sr.splice_prove(ref, k)
                    self.assertEqual(dist_p, mono_p)
                    found = sr.splice_find(ref, k)
                    self.assertTrue(sr.splice_verify(cfg, ref_root, k, found.v if found else None, dist_p))

    def test_04_batch_cascade_delete_chain_and_tamper(self) -> None:
        cfg = _h(b"splice-batch-cfg")
        tips = [sr.splice_tip(sr.splice_key(f"node_{i}"), _h(f"val_{i}".encode()), i) for i in range(30)]
        tree = sr.splice_cold(tips)
        old_root = sr.splice_root(cfg, tree)
        del_keys = [sr.splice_key(f"node_{i}") for i in (2, 7, 15, 29)]
        new_tree, steps = sr.splice_prove_batch_delete(cfg, tree, del_keys)
        new_root = sr.splice_root(cfg, new_tree)
        cold_surv = sr.splice_cold([t for t in tips if t.lo not in set(del_keys)])
        self.assertEqual(new_root, sr.splice_root(cfg, cold_surv))
        self.assertTrue(sr.splice_verify_batch_delete(cfg, old_root, new_root, steps))
        # Tamper with middle step -> fails closed
        self.assertFalse(sr.splice_verify_batch_delete(cfg, old_root, new_root, steps[:-1]))
        self.assertFalse(sr.splice_verify_batch_delete(cfg, new_root, new_root, steps))
        bad_step = replace(steps[1], proof=steps[1].proof[:-1] + bytes([steps[1].proof[-1] ^ 1]))
        self.assertFalse(sr.splice_verify_batch_delete(cfg, old_root, new_root, (steps[0], bad_step) + steps[2:]))

    def test_05_dual_tree_ed25519_envelope_edge_cases_scale_n2000_and_tamper(self) -> None:
        cfg_d = _h(b"dual-tree-cfg")
        cfg_live = sr.splice_tree_config(cfg_d, b"L")
        cfg_dead = sr.splice_tree_config(cfg_d, b"D")

        # 1) Singleton live (1 -> 0) and empty dead (0 -> 1) exact edge case!
        k0 = sr.splice_key("only_record")
        v0 = _h(b"only_val")
        live_1 = sr.splice_cold([sr.splice_tip(k0, v0, 0)])
        dead_0 = None
        env0, live_0, dead_1 = sr.build_dual_tree_deletion_proof(
            config_digest=cfg_d,
            seq=1,
            old_live_tree=live_1,
            old_dead_tree=dead_0,
            key_int=k0,
            seed32=SEED,
        )
        wire0 = env0.to_bytes()
        self.assertEqual(len(wire0), env0.wire_bytes)
        self.assertEqual(sr.splice_root(cfg_live, live_0), sr.splice_root(cfg_live, None))
        self.assertEqual(
            sr.splice_root(cfg_dead, dead_1),
            sr.splice_root(cfg_dead, sr.splice_cold([sr.splice_tip(k0, sr.SPLICE_BLOCKED_VALUE, 0)])),
        )
        self.assertTrue(
            sr.verify_dual_tree_deletion_proof(
                wire0,
                public_key=PUB,
                expected_config_digest=cfg_d,
                expected_seq=1,
                expected_key_int=k0,
                expected_value_hash=v0,
            )
        )

        # 2) Scale test at N = 2,000 live AND N = 2,000 dead items -> proof wire size < 1,600 B!
        live_tips = [
            sr.splice_tip(sr.splice_key(f"live_{i}"), _h(f"live_val_{i}".encode()), i)
            for i in range(2000)
        ]
        dead_tips = [
            sr.splice_tip(sr.splice_key(f"dead_{i}"), sr.SPLICE_BLOCKED_VALUE, i)
            for i in range(2000)
        ]
        live_2k = sr.splice_cold(live_tips)
        dead_2k = sr.splice_cold(dead_tips)
        target_k = sr.splice_key("live_1024")
        target_v = _h(b"live_val_1024")

        env_2k, live_after, dead_after = sr.build_dual_tree_deletion_proof(
            config_digest=cfg_d,
            seq=42,
            old_live_tree=live_2k,
            old_dead_tree=dead_2k,
            key_int=target_k,
            seed32=SEED,
        )
        wire_2k = env_2k.to_bytes()
        self.assertLess(len(wire_2k), 1600, f"Dual-tree proof at N=2,000 live + 2,000 dead was {len(wire_2k)} B!")
        self.assertGreater(len(wire_2k), 800)

        # Verify parsed and raw wire bytes, plus confirm Hot == Cold roots
        self.assertTrue(sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB))
        self.assertTrue(sr.verify_dual_tree_deletion_proof(env_2k, public_key=PUB))
        self.assertEqual(env_2k.new_live_root, sr.splice_root(cfg_live, live_after))
        self.assertEqual(env_2k.new_dead_root, sr.splice_root(cfg_dead, dead_after))

        # 3) Comprehensive tamper rejection: flip key bytes across entire envelope
        self.assertFalse(sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB_ALT))
        self.assertFalse(sr.verify_dual_tree_deletion_proof(wire_2k[:-1], public_key=PUB))
        self.assertFalse(sr.verify_dual_tree_deletion_proof(wire_2k + b"\x00", public_key=PUB))
        self.assertFalse(
            sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB, expected_seq=43)
        )
        self.assertFalse(
            sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB, expected_domain_tag=b"WRONG")
        )
        self.assertFalse(
            sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB, expected_config_digest=_h(b"other"))
        )
        self.assertFalse(
            sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB, expected_key_int=sr.splice_key("live_0"))
        )
        self.assertFalse(
            sr.verify_dual_tree_deletion_proof(wire_2k, public_key=PUB, expected_value_hash=bytes(32))
        )
        # Flip 1 bit in magic, header, live_proof, dead_proof, and signature
        sample_offsets = (
            0,
            6,
            40,
            100,
            len(wire_2k) - 64 - len(env_2k.dead_proof) - 10,
            len(wire_2k) - 64 - 10,
            len(wire_2k) - 1,
        )
        for off in sample_offsets:
            mut = bytearray(wire_2k)
            mut[off] ^= 0x01
            self.assertFalse(
                sr.verify_dual_tree_deletion_proof(bytes(mut), public_key=PUB),
                f"1-bit flip at offset {off} unexpectedly passed verification!",
            )

        # Also check first-deletion size when live=2,000 and dead=0
        env_first, _, _ = sr.build_dual_tree_deletion_proof(
            config_digest=cfg_d,
            seq=1,
            old_live_tree=live_2k,
            old_dead_tree=None,
            key_int=target_k,
            seed32=SEED,
        )
        self.assertLess(env_first.wire_bytes, 1200)
        self.assertTrue(sr.verify_dual_tree_deletion_proof(env_first.to_bytes(), public_key=PUB))


class TestPorticoCell(unittest.TestCase):
    def setUp(self) -> None:
        self.P = pc.Policy(_key16(100), pc.digest(b"portico fixture"), 2)
        self.A = pc.Fact(_key16(1), "study alpha", "alpha", (32767, 0), 127)
        self.B = pc.Fact(_key16(2), "study beta", "beta", (0, 32767), 127)
        self.C = pc.Fact(_key16(3), "study gamma", "gamma", (-32767, 0), 127)
        self.D = pc.Fact(_key16(4), "study delta", "delta", (0, -32767), 127, False)
        self.E = pc.Fact(_key16((1 << 127) + 5), "study epsilon", "epsilon", (20000, -20000), 1)
        self.F = pc.Fact(_key16(6), "study zeta", "zeta", (-20000, 20000), 127)
        self.G = pc.Fact(_key16(7), "study eta", "eta", (15000, 15000), 63)

    def test_01_byzantine_quorum_bounds_oracle_9216_grid(self) -> None:
        t, g = pc.TAU, pc.GAP
        intervals = [
            (t - 1, t - 1),
            (t - 1, t),
            (t, t),
            (t, t + g),
            (t + g, t + g),
            (t + g - 1, t + g + 1),
            (t + g * 2, t + g * 2),
            (t - g, t + 2 * g),
        ]
        masks = (0, 1, 3, 7, 15, 31, 63, 127, 85, 42, 112, 124)
        for left, right, x, y in product(intervals, intervals, masks, masks):
            bounds = [(*left, x), (*right, y)]
            self.assertEqual(pc.decide(bounds), _enumeration_oracle(bounds), bounds)
        self.assertEqual(pc.decide([]), ("no", None))

    def test_02_quantization_and_vector_guards(self) -> None:
        a = np.array([3.0, 4.0])
        self.assertEqual(pc.quantize(a), (19660, 26213))
        self.assertEqual(pc.quantize(np.ldexp(a, -1022)), pc.quantize(a))
        self.assertEqual(pc.quantize(np.array([-1.0, 0.0])), (-32767, 0))
        for bad in (np.zeros(2), np.array([np.nan]), np.array([np.inf]), np.array([[1.0]]), np.array([True])):
            with self.assertRaises(ValueError):
                pc.quantize(bad)
        for bad_v in ((0, 0), (True, 1), (-32768, 0), (32767, 1), (1.0, 0)):
            with self.assertRaises(ValueError):
                pc.vector(bad_v, 2)  # type: ignore[arg-type]

    def test_03_splice_dual_tree_transition_and_zero_ledger_deepcopy(self) -> None:
        cell = pc.PorticoCell(self.P)
        # Prove ZERO CStarTwoPhaseSemilattice.from_dict / to_dict full-ledger copies on write!
        with mock.patch.object(
            CStarTwoPhaseSemilattice,
            "from_dict",
            side_effect=RuntimeError("Forbidden O(|C*|) ledger deep copy detected!"),
        ):
            cell.enroll_batch((self.E, self.D, self.A, self.B, self.C))
            previous = cell.audit_head()
            entry_b = pc.prepare(self.P, self.B)

            # Bad signer rolls back atomically with ZERO mutation
            with self.assertRaises(ValueError):
                cell.hot_excise(self.B.key, lambda _: bytes(64), PUB)
            self.assertEqual(previous, cell.audit_head())

            proof = cell.hot_excise(self.B.key, _sign, PUB)
            self.assertLess(len(proof), 800)  # Compact SPLICE dual-tree receipt (~450 B for N=5 vs 8,492 B!)
            new_head = cell.audit_head()

            self.assertTrue(pc.verify(self.P, previous, new_head, self.B.key, entry_b.commitment, PUB, proof))
            self.assertFalse(pc.verify(self.P, previous, new_head, self.A.key, entry_b.commitment, PUB, proof))
            self.assertFalse(pc.verify(self.P, previous, new_head, self.B.key, bytes(32), PUB, proof))
            self.assertFalse(
                pc.verify(replace(self.P, cell=_key16(200)), previous, new_head, self.B.key, entry_b.commitment, PUB, proof)
            )
            self.assertFalse(pc.verify(self.P, previous, new_head, self.B.key, entry_b.commitment, PUB_ALT, proof))
            self.assertFalse(pc.verify(self.P, previous, new_head, self.B.key, entry_b.commitment, PUB, proof[:-1]))
            self.assertFalse(pc.verify(self.P, previous, new_head, self.B.key, entry_b.commitment, PUB, proof + b"0"))
            for idx in (0, 20, len(proof) // 2, len(proof) - 1):
                mut = bytearray(proof)
                mut[idx] ^= 1
                self.assertFalse(pc.verify(self.P, previous, new_head, self.B.key, entry_b.commitment, PUB, bytes(mut)))

            # Verify Hot == Cold roots independently via splice_cold
            expected_live = sr.splice_root(
                cell.live_tree_config,
                sr.splice_cold(
                    [
                        sr.splice_tip(pc.portico_splice_key(f.key), pc.prepare(self.P, f).commitment, 0)
                        for f in (self.A, self.C, self.D, self.E)
                    ]
                ),
            )
            expected_dead = sr.splice_root(
                cell.dead_tree_config,
                sr.splice_cold([sr.splice_tip(pc.portico_splice_key(self.B.key), pc.PORTICO_BLOCKED_VALUE, 0)]),
            )
            self.assertEqual(new_head.live, expected_live)
            self.assertEqual(new_head.dead, expected_dead)

            # Second excision advances dead tree 1 -> 2 and blocks re-enrollment of B
            prev2 = cell.audit_head()
            entry_e = pc.prepare(self.P, self.E)
            proof2 = cell.hot_excise(self.E.key, _sign, PUB)
            head2 = cell.audit_head()
            self.assertTrue(pc.verify(self.P, prev2, head2, self.E.key, entry_e.commitment, PUB, proof2))
            self.assertFalse(pc.verify(self.P, previous, head2, self.B.key, entry_b.commitment, PUB, proof))
            with self.assertRaises(ValueError):
                cell.enroll_fact(self.B)

    def test_04_720_six_factorial_permutations_and_legacy_parity(self) -> None:
        hot = pc.PorticoCell(self.P)
        all_7 = (self.E, self.D, self.A, self.B, self.C, self.F, self.G)
        hot.enroll_batch(all_7)
        hot.hot_excise(self.B.key, _sign, PUB)
        self.assertIsNone(hot.snapshot().lookup(self.B.key))

        legacy = TwoWorldHybridMemory(2)
        for f in all_7:
            self.assertTrue(
                legacy.enroll_fact(
                    f.key.hex(),
                    f.text,
                    embedding=np.array(f.v),
                    answer=f.answer,
                    role_key="d06/" + f.key.hex(),
                )
            )
        self.assertTrue(legacy.hot_excise(self.B.key.hex()))
        legacy_dig = legacy.canonical_digest()
        self.assertEqual(legacy_dig, hot.compatibility_digest())

        survivors = (self.A, self.C, self.D, self.E, self.F, self.G)
        hot_snap = hot.snapshot()
        hot_packed = pc.PackedView(hot_snap)
        perm_count = 0
        for perm in permutations(survivors):
            cold = pc.PorticoCell(self.P)
            cold.enroll_batch(perm)
            cold_snap = cold.snapshot()
            self.assertEqual(cold_snap, hot_snap)
            self.assertNotEqual(cold.audit_head().dead, hot.audit_head().dead)
            if perm_count < 12:
                self.assertEqual(cold.compatibility_digest(), legacy_dig)
                cold_packed = pc.PackedView(cold_snap)
                for f in (self.A, self.B, self.C, self.D, self.E, self.F, self.G):
                    self.assertEqual(cold_snap.retrieve(f.text, f.v), hot_snap.retrieve(f.text, f.v))
                    self.assertEqual(cold_packed.retrieve(f.text, f.v), hot_packed.retrieve(f.text, f.v))
            perm_count += 1
        self.assertEqual(perm_count, 720)

    def test_05_lookup_vs_retrieve_cell_isolation_and_rollback(self) -> None:
        a = pc.PorticoCell(self.P)
        b = pc.PorticoCell(replace(self.P, cell=_key16(200)))
        a.enroll_batch((self.A, self.D))
        b.enroll_fact(replace(self.A, answer="other cell"))
        self.assertEqual(a.snapshot().lookup(self.A.key), "alpha")
        self.assertEqual(b.snapshot().lookup(self.A.key), "other cell")
        # D has prose=False -> visible to lookup(), invisible to retrieve()!
        self.assertEqual(a.snapshot().lookup(self.D.key), "delta")
        self.assertIsNone(a.snapshot().retrieve(self.D.text, self.D.v))
        self.assertIsNone(pc.PackedView(a.snapshot()).retrieve(self.D.text, self.D.v))
        self.assertEqual(a.snapshot().retrieve("study alpha plus annotation 2026", self.A.v), "alpha")
        self.assertEqual(pc.PackedView(a.snapshot()).lookup(self.D.key), "delta")

        old_b = b.snapshot()
        a.hot_excise(self.A.key, _sign, PUB)
        self.assertEqual(old_b, b.snapshot())
        self.assertFalse(hasattr(old_b, "ledger"))
        with self.assertRaises(ValueError):
            old_b.lookup("0001")  # type: ignore[arg-type]

        # Commit-or-rollback on duplicate within batch or duplicate against active
        store = pc.PorticoCell(self.P)
        store.enroll_fact(self.A)
        before = store.audit_head()
        with self.assertRaises(ValueError):
            store.enroll_batch((self.B, self.A))
        self.assertEqual(before, store.audit_head())
        self.assertIsNone(store.snapshot().lookup(self.B.key))
        with self.assertRaises(ValueError):
            store.enroll_batch((self.B, self.B))
        self.assertEqual(before, store.audit_head())
        store.enroll_fact(self.B)
        with self.assertRaises(ValueError):
            store.enroll_fact(replace(self.D, owners=True))  # type: ignore[arg-type]
        self.assertEqual(store.snapshot().lookup(self.B.key), self.B.answer)

    def test_06_packed_view_exact_binary64_dgemv_parity_and_high_dim(self) -> None:
        rng = np.random.default_rng(654)
        for dim, radius in ((8, 0), (8, 1 << 20), (8, 1 << 31), (512, 1 << 20)):
            p = replace(self.P, dim=dim, radius=radius)
            s = pc.PorticoCell(p)
            v = (32767,) + (0,) * (dim - 1)
            self.assertIsNone(pc.PackedView(s.snapshot()).retrieve("sample", v))
            vecs = [pc.quantize(rng.normal(size=dim)) for _ in range(24)]
            rows = tuple(
                pc.Fact(_key16(i), f"publication {i}", str(i), q, int(rng.integers(1, 128)), i % 7 != 0)
                for i, q in enumerate(vecs)
            )
            s.enroll_batch(rows)
            base = s.snapshot()
            packed = pc.PackedView(base)
            # Immutability check on cached float64 matrix
            with self.assertRaises(ValueError):
                packed._mat_f64[0, 0] = 0.0
            for f in rows[:12]:
                for q in (f.v, pc.quantize(rng.normal(size=dim))):
                    self.assertEqual(base.retrieve(f.text, q), packed.retrieve(f.text, q))
        tied = pc.PorticoCell(self.P)
        tied.enroll_batch((self.A, replace(self.A, key=self.B.key, answer="other")))
        self.assertIsNone(pc.PackedView(tied.snapshot()).retrieve(self.A.text, self.A.v))
        one = pc.PorticoCell(self.P)
        one.enroll_fact(self.A)
        self.assertEqual(pc.PackedView(one.snapshot()).retrieve(self.A.text, self.A.v), "alpha")

    def test_07_scale_n2000_compact_receipt_and_concurrent_readers(self) -> None:
        rng = np.random.default_rng(2026)
        p = replace(self.P, dim=16)
        cell = pc.PorticoCell(p)
        facts = tuple(
            pc.Fact(
                _key16(i + 1),
                f"enterprise record {i}",
                f"ans-{i}",
                pc.quantize(rng.normal(size=16)),
                127,
            )
            for i in range(2000)
        )
        cell.enroll_batch(facts)
        # Excise 10 records sequentially and check every single receipt is < 1,600 B and verifies!
        for idx in range(10):
            target = facts[idx * 100]
            old_h = cell.audit_head()
            entry = pc.prepare(p, target)
            wire = cell.hot_excise(target.key, _sign, PUB)
            new_h = cell.audit_head()
            self.assertLess(len(wire), 1600, f"PorticoCell proof at N=2,000 was {len(wire)} B!")
            t0 = time.perf_counter()
            ok = pc.verify(p, old_h, new_h, target.key, entry.commitment, PUB, wire)
            _elapsed_us = (time.perf_counter() - t0) * 1e6
            self.assertTrue(ok)
            self.assertIsNone(cell.snapshot().lookup(target.key))

        # Concurrent readers observe atomic snapshots during batch enrollment
        c = pc.PorticoCell(self.P)
        c.enroll_fact(self.A)

        def read(_: int) -> tuple[str | None, str | None, str | None]:
            v = c.snapshot()
            return (v.lookup(self.A.key), v.lookup(self.B.key), v.lookup(self.C.key))

        with ThreadPoolExecutor(max_workers=6) as pool:
            before = [pool.submit(read, i) for i in range(60)]
            w = pool.submit(c.enroll_batch, (self.B, self.C))
            after = [pool.submit(read, i) for i in range(60)]
            w.result()
            for fut in before + after:
                self.assertIn(fut.result(), (("alpha", None, None), ("alpha", "beta", "gamma")))
        self.assertEqual(read(0), ("alpha", "beta", "gamma"))

    def test_08_zero_asserts_in_src_and_tests(self) -> None:
        src_dir = Path(__file__).resolve().parent.parent / "src" / "jubilee_ai"
        targets = (
            src_dir / "splice_radix.py",
            src_dir / "portico_cell.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Forbidden assert statement in {path.name}: {asserts}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
