"""Permanent Regression Suite: Breaker 10 Concurrency, WAL, RCU & SIGKILL Harness Hardening.

Locks in every fix from the hostile WAL / RCU / SR-47 crash-recovery audit:
  1. `AtomicWALStore` codec validation: rejects negative/overflow/bool/float/str `epoch` & `tx_id`
     with `ValueError`, fails closed (`None`) on non-bytes inputs, preserves `tx_id` binding.
  2. `AtomicWALStore` anti-rollback & crash matrix: rejects `tx_id != epoch` desync, rejects
     conflicting equal-epoch overwrites (commit & recover), recovers unapplied `wal.log` before
     commit (never clobbering committed WAL), refuses to overwrite corrupted `state.bin`, and
     `TwoWorldLedger.load()` fails closed on corrupted `state.bin` (never wiping sticky tombstones).
  3. `AtomicWALStore` multi-threaded concurrency: zero `PermissionError` / `FileNotFoundError`
     and zero TOCTOU silent epoch regressions under concurrent `commit_image()` and `recover()`.
  4. `ThreeSlotRCUPool` & `RCUReadGuard`: thread-safe under 8 readers + 2 writers (0 overwritten
     pinned slots, 0 obstructions, 0 pin leaks), single-use pool-bound tokens blocking double-release
     pin theft, cross-epoch stale-guard kills, negative-index (`slot_id=-1`) forgery, cross-pool
     injection, `None` payload support, and instant fail-closed self-pin deadlock detection.
  5. `run_sigkill_wal_crash_harness`, `run_atomic_wal_crash_cuts`, `simulate_rcu_stress` & `NEG_03`:
     fair positive control (`READY` before write, zero sleeps, matched payload), real production
     `TwoWorldLedger`/`AtomicWALStore` worker, genuine `lost_committed`/`uncommitted_leak` checks,
     and `NEG_03` rejection of vacuous `inflight_temp_or_wal_interrupts == 0` receipts.
"""

from __future__ import annotations

import hashlib
import struct
import sys
import tempfile
import threading
import time
import unittest
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai.audit_ledger import (
    IMG_MAGIC,
    WAL_MAGIC,
    AtomicWALStore,
    RootCredential,
    TwoWorldLedger,
    sha256_bytes,
)
from jubilee_ai.silicon import (
    RCUReadGuard,
    ThreeSlotRCUPool,
    audit_silicon_receipt,
    compute_kernel_source_sha256,
    run_atomic_wal_crash_cuts,
    run_sigkill_wal_crash_harness,
    simulate_rcu_stress,
)


@dataclass(frozen=True)
class _TaggedPayload:
    writer_id: int
    seq: int


class TestBreaker10WalRcuConcurrencyHardening(unittest.TestCase):
    def test_01_wal_binary_codec_validation_and_bounds(self) -> None:
        for bad in (-1, -2**63, 2**64, 2**128, True, False, 3.9, "42", None):
            with self.assertRaises(ValueError):
                AtomicWALStore.encode_image(bad, b"x")  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                AtomicWALStore.encode_wal_record(bad, b"x")  # type: ignore[arg-type]

        valid_img = AtomicWALStore.encode_image(7, b"payload")
        valid_wal = AtomicWALStore.encode_wal_record(7, valid_img)

        for bad_buf in (None, "CATHIMG1" + "a" * 60, 12345, [1, 2, 3]):
            self.assertIsNone(AtomicWALStore.decode_image(bad_buf))  # type: ignore[arg-type]
            self.assertIsNone(AtomicWALStore.parse_valid_wal(bad_buf))  # type: ignore[arg-type]

        dec_ba = AtomicWALStore.decode_image(bytearray(valid_img))  # type: ignore[arg-type]
        dec_mv = AtomicWALStore.decode_image(memoryview(valid_img))  # type: ignore[arg-type]
        self.assertEqual(dec_ba, (7, b"payload"))
        self.assertIs(type(dec_ba[1]), bytes)  # type: ignore[index]
        self.assertEqual(dec_mv, (7, b"payload"))
        self.assertIs(type(dec_mv[1]), bytes)  # type: ignore[index]
        self.assertEqual(AtomicWALStore.parse_valid_wal_with_tx(valid_wal), (7, valid_img))

        hdr = IMG_MAGIC + struct.pack("<QI", 1, 0xFFFFFFFF)
        self.assertIsNone(AtomicWALStore.decode_image(hdr + hashlib.sha256(hdr).digest()))
        self.assertIsNone(AtomicWALStore.decode_image(valid_img + b"\x00"))
        self.assertIsNone(AtomicWALStore.parse_valid_wal(valid_wal + b"JUNK"))
        self.assertEqual(AtomicWALStore.decode_image(AtomicWALStore.encode_image(0, b"")), (0, b""))

    def test_02_wal_anti_rollback_tx_desync_and_corrupt_state_tombstone_preservation(self) -> None:
        with tempfile.TemporaryDirectory(prefix="jubilee_b10_wal_") as td:
            base = Path(td)
            img3 = AtomicWALStore.encode_image(3, b"ep3")
            img5a = AtomicWALStore.encode_image(5, b"ep5_a")
            img5b = AtomicWALStore.encode_image(5, b"ep5_b_conflict")
            img6 = AtomicWALStore.encode_image(6, b"ep6")
            img10 = AtomicWALStore.encode_image(10, b"ep10")

            # Conflicting equal-epoch commit & WAL replay rejected; identical retry allowed
            s5 = AtomicWALStore(base / "m5")
            s5.commit_image(5, img5a)
            with self.assertRaises(ValueError):
                s5.commit_image(5, img5b)
            s5.commit_image(5, img5a)
            s5.wal_path.write_bytes(AtomicWALStore.encode_wal_record(5, img5b))
            self.assertEqual(s5.recover(), img5a)

            # tx_id != image_epoch rejected on both commit and recover
            sd = AtomicWALStore(base / "desync")
            with self.assertRaises(ValueError):
                sd.commit_image(10, img3)
            sd.commit_image(3, img3)
            sd.wal_path.write_bytes(AtomicWALStore.encode_wal_record(999, img6))
            self.assertEqual(sd.recover(), img3)

            # Unrecovered committed wal(10) + state(5): commit(6) recovers 10 and blocks rollback
            s7 = AtomicWALStore(base / "m7")
            s7.state_path.write_bytes(img5a)
            s7.wal_path.write_bytes(AtomicWALStore.encode_wal_record(10, img10))
            with self.assertRaises(ValueError):
                s7.commit_image(6, img6)
            self.assertEqual(s7.recover(), img10)

            # 1-bit flip in state.bin -> recover() is None, TwoWorldLedger.load() & commit_image() fail closed
            d6 = base / "m6"
            root = RootCredential.from_seed(b"b10_tombstone_root")
            led = TwoWorldLedger(root_credential=root, wal_dir=d6)
            led.enroll_skill("poisoned_skill", sha256_bytes(b"v1"))
            led.excise_skill("poisoned_skill")
            raw = bytearray((d6 / "state.bin").read_bytes())
            raw[24] ^= 0x01
            (d6 / "state.bin").write_bytes(bytes(raw))

            st6 = AtomicWALStore(d6)
            self.assertIsNone(st6.recover())
            self.assertTrue(st6.has_corrupt_state())
            with self.assertRaises(ValueError):
                TwoWorldLedger.load(d6, root_credential=root)
            with self.assertRaises(ValueError):
                st6.commit_image(1, AtomicWALStore.encode_image(1, b"overwrite"))

    def test_03_wal_concurrent_commits_recover_and_toctou_anti_rollback(self) -> None:
        with tempfile.TemporaryDirectory(prefix="jubilee_b10_wal_conc_") as td:
            base = Path(td)

            # Concurrent commit_image() across 2 threads -> zero OS/IO errors AND nonzero verified progress (VF-0334)
            sc = AtomicWALStore(base / "conc")
            sc.commit_image(0, AtomicWALStore.encode_image(0, b"init"))
            unexpected = Counter()
            accepted_epochs: list[int] = []
            accepted_payloads: dict[int, bytes] = {}
            rejected_epochs: list[int] = []
            rec_lock = threading.Lock()
            barrier = threading.Barrier(2)

            def writer(tid: int) -> None:
                barrier.wait()
                for i in range(1, 61):
                    ep = i * 2 + tid
                    body = f"t{tid}_{i}".encode() * 32
                    img = AtomicWALStore.encode_image(ep, body)
                    try:
                        sc.commit_image(ep, img)
                        with rec_lock:
                            accepted_epochs.append(ep)
                            accepted_payloads[ep] = body
                    except ValueError:
                        with rec_lock:
                            rejected_epochs.append(ep)
                    except Exception as exc:
                        with rec_lock:
                            unexpected[type(exc).__name__] += 1

            t1, t2 = threading.Thread(target=writer, args=(0,)), threading.Thread(target=writer, args=(1,))
            t1.start(); t2.start(); t1.join(); t2.join()
            self.assertEqual(dict(unexpected), {})
            self.assertGreater(len(accepted_epochs), 0, "Zero writer progress accepted in concurrent WAL test (VF-0334)")
            self.assertEqual(len(accepted_epochs) + len(rejected_epochs), 120)
            self.assertEqual(max(accepted_epochs), 121, "Maximum epoch 121 must be accepted")
            rec_conc = sc.recover()
            self.assertIsNotNone(rec_conc)
            dec_conc = AtomicWALStore.decode_image(rec_conc)  # type: ignore[arg-type]
            self.assertIsNotNone(dec_conc)
            self.assertEqual(dec_conc[0], max(accepted_epochs))  # type: ignore[index]
            self.assertEqual(dec_conc[1], accepted_payloads[max(accepted_epochs)])  # type: ignore[index]

            # Concurrent TOCTOU anti-rollback: large slow epoch 10 vs fast epoch 20 -> NEVER regresses to 10!
            img_low = AtomicWALStore.encode_image(10, b"A" * (4 * 1024 * 1024))
            img_high = AtomicWALStore.encode_image(20, b"HIGH_20")
            for trial in range(6):
                st = AtomicWALStore(base / f"toctou_{trial}")
                st.commit_image(5, AtomicWALStore.encode_image(5, b"base_5"))
                b2 = threading.Barrier(2)

                def c_low() -> None:
                    b2.wait()
                    try:
                        st.commit_image(10, img_low)
                    except ValueError:
                        pass

                def c_high() -> None:
                    b2.wait()
                    time.sleep(0.002 * (trial % 3))
                    st.commit_image(20, img_high)

                ta, tb = threading.Thread(target=c_low), threading.Thread(target=c_high)
                ta.start(); tb.start(); ta.join(); tb.join()
                rec = st.recover()
                self.assertIsNotNone(rec)
                dec = AtomicWALStore.decode_image(rec)  # type: ignore[arg-type]
                self.assertIsNotNone(dec)
                self.assertEqual(dec[0], 20)  # type: ignore[index]

    def test_04_rcu_guard_double_release_cross_epoch_forgery_and_none_payload(self) -> None:
        # Double-release must NEVER steal another live reader's pin
        pool = ThreeSlotRCUPool("SECRET_E0", n_slots=3)
        ga = pool.acquire_reader()
        gb = pool.acquire_reader()
        pool.stage_and_commit("E1")
        pool.release_reader(ga)
        with self.assertRaises(RuntimeError):
            pool.release_reader(ga)
        self.assertEqual(pool._slots[0].pin_count, 1)
        self.assertFalse(pool._slots[0].canary_poisoned)
        pool.release_reader(gb)
        self.assertEqual(pool._slots[0].state, "FREE")
        self.assertTrue(pool._slots[0].canary_poisoned)

        # Cross-epoch stale guard cannot release recycled slot
        pool_c = ThreeSlotRCUPool("E0", n_slots=3)
        stale = pool_c.acquire_reader()
        pool_c.release_reader(stale)
        pool_c.stage_and_commit("E1")
        pool_c.stage_and_commit("E2")
        live = pool_c.acquire_reader()
        pool_c.stage_and_commit("E3")
        with self.assertRaises(RuntimeError):
            pool_c.release_reader(stale)
        self.assertEqual(pool_c._slots[live.slot_id].pin_count, 1)
        pool_c.release_reader(live)

        # Forged OOB (999), negative (-1), and cross-pool guards all raise ValueError
        pool_a = ThreeSlotRCUPool("A0", n_slots=3)
        pool_b = ThreeSlotRCUPool("B0", n_slots=3)
        ga2 = pool_a.acquire_reader()
        pool_a.stage_and_commit("A1")
        gb2 = pool_b.acquire_reader()
        for bad_g in (
            RCUReadGuard(slot_id=999, epoch=0, payload=None),
            RCUReadGuard(slot_id=-1, epoch=999, payload=None),
            gb2,
        ):
            with self.assertRaises(ValueError):
                pool_a.release_reader(bad_g)
        self.assertEqual(pool_a._slots[0].pin_count, 1)
        pool_a.release_reader(ga2)
        pool_b.release_reader(gb2)

        # None payload does not brick acquire_reader
        pool_n: ThreeSlotRCUPool[object] = ThreeSlotRCUPool(None, n_slots=3)
        with pool_n.read_guard() as gn:
            self.assertIsNone(gn.payload)
        pool_n.stage_and_commit(None)
        with pool_n.read_guard() as gn2:
            self.assertIsNone(gn2.payload)
            self.assertEqual(gn2.epoch, 1)

    def test_05_rcu_multithreaded_8readers_2writers_torture(self) -> None:
        pool = ThreeSlotRCUPool(_TaggedPayload(-1, 0), n_slots=3)
        barrier = threading.Barrier(10)
        anomalies = Counter()
        lock = threading.Lock()
        committed_epochs: list[int] = []
        reader_lifetimes = [0] * 8

        def reader(rid: int) -> None:
            try:
                barrier.wait()
                for i in range(600):
                    g = pool.acquire_reader()
                    try:
                        slot = pool._slots[g.slot_id]
                        if g.payload is None or g.epoch < 0 or slot.epoch != g.epoch or slot.canary_poisoned:
                            with lock:
                                anomalies["READER_CORRUPT"] += 1
                        if i % 11 == 0:
                            pool.reclaim_retired()
                    finally:
                        pool.release_reader(g)
                    reader_lifetimes[rid] += 1
            except Exception as exc:
                with lock:
                    anomalies[f"reader_{rid}_{type(exc).__name__}"] += 1

        def writer(wid: int) -> None:
            try:
                barrier.wait()
                for i in range(1, 601):
                    ep = pool.stage_and_commit(_TaggedPayload(wid, i))
                    with lock:
                        committed_epochs.append(ep)
            except Exception as exc:
                with lock:
                    anomalies[f"commit_{type(exc).__name__}"] += 1

        threads = [threading.Thread(target=reader, args=(r,)) for r in range(8)]
        threads += [threading.Thread(target=writer, args=(w,)) for w in range(2)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()

        self.assertEqual(dict(anomalies), {})
        self.assertEqual(reader_lifetimes, [600] * 8, "Every reader must complete all 600 guard lifetimes (VF-0335)")
        self.assertEqual(len(committed_epochs), 1200)
        self.assertEqual(len(set(committed_epochs)), 1200)
        self.assertEqual(pool.total_commits, 1200)
        self.assertEqual(sum(1 for s in pool._slots if s.state == "ACTIVE"), 1)
        self.assertTrue(all(s.pin_count == 0 for s in pool._slots))

    def test_06_sigkill_and_crash_cut_harnesses_and_neg03_non_vacuous_gate(self) -> None:
        res_cuts = run_atomic_wal_crash_cuts(cuts_per_phase=12, control_cuts=12, seed=901)
        self.assertEqual(res_cuts["status"], "PASS")
        self.assertEqual(res_cuts["unclean_gc_leaks"], 0)
        self.assertTrue(res_cuts["temp_cleanup_ok"])

        res_sig = run_sigkill_wal_crash_harness(
            cycles=12, control_cycles=10, seed=902, max_kill_delay_ms=10.0, max_workers=4
        )
        self.assertEqual(res_sig["status"], "PASS", f"SIGKILL harness failed: {res_sig}")
        self.assertEqual(res_sig["torn_states"], 0)
        self.assertEqual(res_sig["lost_committed_txns"], 0)
        self.assertEqual(res_sig["uncommitted_leaks"], 0)
        self.assertTrue(res_sig["post_recovery_clean_all"])
        self.assertTrue(res_sig["temp_cleanup_ok"])
        self.assertGreater(res_sig["inflight_temp_or_wal_interrupts"], 0)
        self.assertGreater(res_sig["control_torn_states"], 0)

        # NEG_03 must reject vacuous LIVE_SUBPROCESS_SIGKILL_WAL_C6 receipt with 0 in-flight interrupts
        msha = "a" * 64
        vacuous_receipt = {
            "manifest_sha256": msha,
            "environment_anchors": {
                "kernel_source_sha256": compute_kernel_source_sha256(),
                "python_version": sys.version,
            },
            "tests": {
                "c6": {
                    "protocol": "LIVE_SUBPROCESS_SIGKILL_WAL_C6",
                    "status": "PASS",
                    "torn_states": 0,
                    "lost_committed_txns": 0,
                    "uncommitted_leaks": 0,
                    "inflight_temp_or_wal_interrupts": 0,
                    "total_txns_advanced": 0,
                    "control_torn_states": 10,
                    "control_failed": True,
                }
            },
        }
        aud = audit_silicon_receipt(vacuous_receipt, expected_manifest_sha=msha)
        self.assertEqual(aud["verdict"], "REJECT_ABSTAIN")
        self.assertIn("NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL", aud["reason_codes"])

        # simulate_rcu_stress exercises real ThreeSlotRCUPool cleanly
        s3 = simulate_rcu_stress(n_slots=3, n_interleavings=120, seed=903)
        s2 = simulate_rcu_stress(n_slots=2, n_interleavings=120, seed=904)
        self.assertEqual(s3["poisoned_reads"], 0)
        self.assertEqual(s3["mixed_epoch_reads"], 0)
        self.assertEqual(s3["restage_obstructions"], 0)
        self.assertGreater(s2["restage_obstructions"], 0)


if __name__ == "__main__":
    unittest.main()
