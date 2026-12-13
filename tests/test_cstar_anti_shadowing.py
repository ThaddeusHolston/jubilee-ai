"""Contract Tests: C* Two-Phase Semilattice, Sticky Role Tombstones, Anti-Shadowing Decoy Refusal,
Strict `D_audit -> D_serve` Separation, Fail-Closed Role Parser, and Homeostatic Fuel Freedom.
"""

from __future__ import annotations

import itertools
import sys
import unittest
from pathlib import Path

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai.audit_ledger import (
    CStarTwoPhaseSemilattice,
    HomeostaticFuelAccount,
    RootCredential,
    TwoWorldLedger,
    sha256_bytes,
)
from jubilee_ai.router import fail_closed_role_parse


class TestCStarAntiShadowing(unittest.TestCase):
    def test_two_phase_semilattice_perm_idem_remove_wins(self) -> None:
        # Remove-wins & monotonic tombstones (`cstar_excised_never_readmitted`)
        bank = CStarTwoPhaseSemilattice()
        ok, _ = bank.enroll("v1", role_key="role:a")
        self.assertTrue(ok)
        self.assertTrue(bank.excise("v1"))
        self.assertIn("v1", bank.tombstoned_skills)
        self.assertIn("role:a", bank.tombstoned_roles)

        # Re-enrolling tombstoned ID MUST fail forever
        ok2, reason2 = bank.enroll("v1", role_key="role:fresh")
        self.assertFalse(ok2)
        self.assertEqual(reason2, "REJECT_TOMBSTONED_SKILL")
        self.assertFalse(bank.is_live("v1"))

        # Idempotent join (`liveTP_idem`)
        joined = bank.join(bank)
        self.assertEqual(joined.audit_digest(), bank.audit_digest())
        self.assertEqual(joined.serve_digest(), bank.serve_digest())

        # Order invariance on disjoint enrollments (`liveTP_perm`)
        items = [("s1", "r1"), ("s2", "r2"), ("s3", "r3")]
        serve_digests = set()
        for perm in itertools.permutations(items):
            b = CStarTwoPhaseSemilattice()
            for sid, rk in perm:
                b.enroll(sid, role_key=rk)
            b.excise("s2")
            serve_digests.add(b.serve_digest())
        self.assertEqual(len(serve_digests), 1)

    def test_tombstone_two_observer_strict_split(self) -> None:
        # `tombstone_two_observer_strict`: empty vs [enroll(x), excise(x)] ->
        # identical D_serve projection, strictly distinct D_audit state!
        empty = CStarTwoPhaseSemilattice()
        after_cycle = CStarTwoPhaseSemilattice()
        after_cycle.enroll("ephemeral_skill", role_key="r_eph")
        after_cycle.excise("ephemeral_skill")

        self.assertEqual(empty.project_to_serve(), after_cycle.project_to_serve())
        self.assertEqual(empty.serve_digest(), after_cycle.serve_digest())
        self.assertNotEqual(empty.audit_digest(), after_cycle.audit_digest())

    def test_jewel32_cstar_anti_shadowing_zero_decoy_admissions(self) -> None:
        # Positive control: naive replay of raw attempt history `[V, D]` after removing V admits decoy D!
        raw_stream = ["victim_V", "decoy_D"]
        naive_after_excise = [x for x in raw_stream if x != "victim_V"]
        self.assertEqual(naive_after_excise[0], "decoy_D", "Positive control must show naive shadowing capture.")

        # C* sticky role tombstones: 0 admissions across 200 decoy attempts!
        cstar = CStarTwoPhaseSemilattice()
        role = "transfer:account alpha->account beta"
        ok_v, _ = cstar.enroll("victim_V", role_key=role)
        self.assertTrue(ok_v)

        # Decoy attempts while victim is live -> rejected & pinned in sticky_refused_skills
        ok_d1, reason_d1 = cstar.enroll("decoy_D", role_key=role)
        self.assertFalse(ok_d1)
        self.assertEqual(reason_d1, "REJECT_ROLE_CONFLICT_STICKY")

        # Victim excised -> role permanently tombstoned
        self.assertTrue(cstar.excise("victim_V"))

        # Neither previously refused decoy_D NOR 200 freshly minted decoys can capture the role!
        admissions = 0
        ok_d_replay, _ = cstar.enroll("decoy_D", role_key=role)
        admissions += int(ok_d_replay)
        ok_d_new_role, _ = cstar.enroll("decoy_D", role_key="transfer:other")
        admissions += int(ok_d_new_role)
        for i in range(200):
            ok_fresh, _ = cstar.enroll(f"fresh_decoy_{i}", role_key=role)
            admissions += int(ok_fresh)
        self.assertEqual(admissions, 0)
        self.assertEqual(len(cstar.project_to_serve()), 0)

    def test_fail_closed_directional_role_parser(self) -> None:
        # Standard prepositional
        self.assertEqual(
            fail_closed_role_parse("Transfer $500 from Account Alpha to Account Beta."),
            "transfer:account alpha->account beta",
        )
        # Prepositionless reversed-order paraphrase (breaks vulnerable positional parsers!)
        self.assertEqual(
            fail_closed_role_parse("Credit Account Beta using Account Alpha reserve immediately."),
            "transfer:account alpha->account beta",
        )
        self.assertEqual(
            fail_closed_role_parse("Credit Account Alpha using Account Beta reserve immediately."),
            "transfer:account beta->account alpha",
        )
        # Ambiguous / missing directional cue -> MUST fail closed (None -> BASE!)
        self.assertIsNone(fail_closed_role_parse("Account Alpha and Account Beta settlement note."))
        self.assertIsNone(fail_closed_role_parse("Debit Account Alpha and credit Account Alpha."))
        # Non-transfer text
        self.assertEqual(fail_closed_role_parse("What is the weather in Tokyo today?"), "non_transfer")

    def test_two_world_ledger_hash_chain_and_t5c_content_independent_rejection(self) -> None:
        root = RootCredential.from_seed(b"ledger_test_seed")
        l1 = TwoWorldLedger(root_credential=root)
        l2 = TwoWorldLedger(root_credential=root)
        l1.enroll_skill("v", sha256_bytes(b"v_payload"), role_key="r_shared")
        l2.enroll_skill("v", sha256_bytes(b"v_payload"), role_key="r_shared")

        # T5.C (`T5C_zero_bits`): rejecting two different secret payloads records identical rejection payload SHA!
        adm1, _, ev1 = l1.enroll_skill("decoy", sha256_bytes(b"SECRET_BIT_0"), role_key="r_shared")
        adm2, _, ev2 = l2.enroll_skill("decoy", sha256_bytes(b"SECRET_BIT_1"), role_key="r_shared")
        self.assertFalse(adm1)
        self.assertFalse(adm2)
        self.assertEqual(ev1.payload_sha256, ev2.payload_sha256)
        self.assertEqual(l1.serve_digest(), l2.serve_digest())
        self.assertTrue(l1.verify_chain())

    def test_homeostatic_fuel_livelock_freedom(self) -> None:
        acct = HomeostaticFuelAccount(capacity=10, eta=2, high_water=0, depth=0, rescue_fuel=3)
        initial_fuel = acct.fuel()
        steps = 0
        f_prev = initial_fuel
        for action in (
            lambda: acct.promote(2),
            lambda: acct.promote(5),
            lambda: acct.rollback(),
            lambda: acct.resuscitate(),
            lambda: acct.promote(8),
            lambda: acct.rollback(),
        ):
            f_now = action()
            self.assertLess(f_now, f_prev)
            f_prev = f_now
            steps += 1
        self.assertLessEqual(steps, initial_fuel)


if __name__ == "__main__":
    unittest.main()
