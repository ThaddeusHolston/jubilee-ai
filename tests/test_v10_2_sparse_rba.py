# SPDX-License-Identifier: Apache-2.0
"""Sprint 3 (v10.2.0) unit and differential tests for `jubilee_ai.sparse_rba` (D03 RBA)."""

from __future__ import annotations

import ast
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
from threading import Thread
import unittest

import numpy as np

import jubilee_ai.sparse_rba as sparse_rba
from jubilee_ai.data_plane import (
    ExactCompositionalBank,
    ExactCompositionalSkill,
    _fraction_to_f32_single_rne,
)
from jubilee_ai.router import SkillLane
from jubilee_ai.sparse_rba import (
    BASE,
    CAP,
    INF,
    LIMIT,
    Context,
    Edge,
    NativeRows,
    Policy,
    Program,
    RBA_BASE,
    RBA_CAP,
    RBA_INF,
    RBA_LIMIT,
    RBAContext,
    RBAEdge,
    RBANativeRows,
    RBAPolicy,
    RBAProgram,
    RBARefuse,
    RBARow,
    RBASession,
    RBAStale,
    RBAState,
    Refuse,
    Row,
    Session,
    SparseExactBank,
    Stale,
    State,
    bind,
    load_native_rba_lib,
    pack,
    rba_bind,
    rba_compile_flat_tables,
    rba_rne32,
    rba_select,
    rba_validate,
    rne32,
    select,
    validate,
)

CTX = RBAContext("T42")

_PATTERNS = (b"payout", b"phi")
_CLAUSES = (b'{"action":"escalate"}', b'{"action":"redact"}')


def _make_bank(ps, v: int = 5, eos: int = 4, **kw) -> SparseExactBank:
    b = SparseExactBank(v, eos, **kw)
    for p in ps:
        if not b.enroll(p):
            raise ValueError("unexpected C* refusal")
    return b


def _build_t42_policy(pieces, eos: int, force: bool = False) -> RBAPolicy:
    """Compile an ASCII byte-stream trigger/clause automaton to token transitions."""
    if (
        type(force) is not bool
        or type(eos) is not int
        or not 0 <= eos < len(pieces)
        or pieces[eos] is not None
        or any(p is not None and (type(p) is not bytes or not p) for p in pieces)
    ):
        raise ValueError("invalid bytes table")
    prefixes = {p[:i] for p in _PATTERNS for i in range(len(p))}

    def consume(mode, token):
        if token is None:
            return None
        armed, prefix = mode
        for c in token:
            if armed:
                if not prefix and c == 32:
                    continue
                prefix += bytes([c])
                if not any(a.startswith(prefix) for a in _CLAUSES):
                    return None
            else:
                if c < 32 or c > 126 or c in b"0123456789@":
                    return None
                prefix += bytes([c]).lower()
                if any(prefix.endswith(p) for p in _PATTERNS):
                    armed, prefix = True, b""
                else:
                    prefix = max((p for p in prefixes if prefix.endswith(p)), key=len)
        return armed, prefix

    work = [(force, b"")]
    number = {work[0]: 0}
    rows = []
    for mode in work:
        dst = {}
        for t, raw in enumerate(pieces):
            if t == eos:
                continue
            nxt = consume(mode, raw)
            if nxt is None:
                dst[t] = -1
            else:
                if nxt not in number:
                    number[nxt] = len(work)
                    work.append(nxt)
                dst[t] = number[nxt]
        counts = Counter(dst.values())
        default = min(counts, key=lambda x: (-counts[x], x)) if counts else -1
        rows.append(
            RBAState(
                default,
                not mode[0] or mode[1] in _CLAUSES,
                tuple((t, j) for t, j in dst.items() if j != default),
            )
        )
    return RBAPolicy(
        "T42/context" if force else "T42/lexical",
        "R",
        tuple(rows),
        tenant="T42",
        require=("protected_topic",) if force else (),
    )


def _dense_oracle(ps, v: int, eos: int, q, h: int, x: np.ndarray):
    """Independent bounded-language DP over tokens without product-table compilation."""

    def succ(states, i):
        rows = [p.states[j] for p, j in zip(ps, states)]
        if i == eos:
            return () if all(s.end for s in rows) else None
        res = tuple(dict(s.moves).get(i, s.other) for s in rows)
        return None if -1 in res else res

    @lru_cache(None)
    def ok(states, left):
        if not left:
            return False
        return any(good(states, t, left) for t in range(v))

    def good(states, i, left):
        nxt = succ(states, i)
        return nxt is not None and (i == eos or ok(nxt, left - 1))

    best, win = float("-inf"), None
    for i in range(v):
        if good(q, i, h):
            z = sum(dict(p.states[j].ticks).get(i, 0) for p, j in zip(ps, q))
            score = float(_fraction_to_f32_single_rne(Fraction(float(x[i])) + Fraction(z, 4096)))
            if score > best:
                best, win = score, i
    if win is None:
        return None, None
    return win, succ(q, win)


def _find_clang() -> str | None:
    preferred = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.0" / "bin" / "clang.exe"
    if preferred.is_file():
        return str(preferred)
    return shutil.which("clang")


class TestSparseRbaV102(unittest.TestCase):
    _tmpdir: tempfile.TemporaryDirectory[str] | None = None
    _dll_path: Path | None = None
    _native_lib = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = None
        cls._dll_path = None
        cls._native_lib = None
        clang = _find_clang()
        csrc_dir = Path(sparse_rba.__file__).resolve().parent / "csrc"
        src_c = csrc_dir / "d03_native.c"
        if clang and src_c.is_file():
            cls._tmpdir = tempfile.TemporaryDirectory(prefix="jubilee_rba_c99_")
            ext = ".dll" if os.name == "nt" else ".so"
            dll_path = Path(cls._tmpdir.name) / f"d03_native{ext}"
            cmd = [
                clang,
                "-O3",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-shared",
                str(src_c),
                "-o",
                str(dll_path),
            ]
            if os.name != "nt":
                cmd.insert(1, "-fPIC")
            subprocess.run(cmd, check=True, capture_output=True, text=True)
            cls._dll_path = dll_path
            cls._native_lib = load_native_rba_lib(dll_path)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._native_lib is not None and os.name == "nt":
            try:
                import _ctypes

                _ctypes.FreeLibrary(cls._native_lib._handle)
            except Exception:
                pass
            cls._native_lib = None
        if cls._tmpdir is not None:
            try:
                cls._tmpdir.cleanup()
            except PermissionError:
                pass
            cls._tmpdir = None

    def test_zero_assert_ast_and_public_exports(self) -> None:
        src_path = Path(sparse_rba.__file__).resolve()
        tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(asserts, [], f"Forbidden assert statements in {src_path}")

        self.assertEqual(RBA_LIMIT, LIMIT)
        self.assertEqual(RBA_CAP, CAP)
        self.assertEqual(RBA_INF, INF)
        self.assertEqual(RBA_BASE, BASE)
        self.assertIs(RBARefuse, Refuse)
        self.assertIs(RBAStale, Stale)
        self.assertIs(RBAContext, Context)
        self.assertIs(RBAState, State)
        self.assertIs(RBAPolicy, Policy)
        self.assertIs(RBAEdge, Edge)
        self.assertIs(RBARow, Row)
        self.assertIs(RBAProgram, Program)
        self.assertIs(RBASession, Session)
        self.assertIs(RBANativeRows, NativeRows)
        self.assertIs(rba_validate, validate)
        self.assertIs(rba_bind, bind)
        self.assertIs(rba_rne32, rne32)
        self.assertIs(rba_select, select)
        self.assertIs(rba_compile_flat_tables, pack)

        csrc_dir = src_path.parent / "csrc"
        for fname in ("d03_bits.h", "d03_native.c", "d03_cuda.cu"):
            fpath = csrc_dir / fname
            self.assertTrue(fpath.is_file(), f"Missing csrc file: {fpath}")
            text = fpath.read_text(encoding="utf-8")
            self.assertIn("SPDX-License-Identifier: Apache-2.0", text)
        cuda_src = (csrc_dir / "d03_cuda.cu").read_text(encoding="utf-8")
        self.assertIn("d03_prepare_gpu", cuda_src)
        self.assertIn("d03_finish_gpu", cuda_src)

    def test_dead_product_and_default_empty(self) -> None:
        # A and B both accept [0] locally, but their suffix languages {1}, {2} are disjoint.
        a = RBAPolicy(
            "a", "S", (RBAState(-1, False, ((0, 1), (3, 2))), RBAState(-1, False, ((1, 2),)), RBAState(-1))
        )
        b = RBAPolicy(
            "b", "R", (RBAState(-1, False, ((0, 1), (3, 2))), RBAState(-1, False, ((2, 2),)), RBAState(-1))
        )
        s = _make_bank([b, a]).start(CTX, 5)
        self.assertEqual(s.program.rows[0].get(0).need, RBA_INF)
        self.assertEqual(s.program.rows[0].get(3).need, 2)
        x = np.array([100, 20, 30, 0, -1], np.float32)
        self.assertEqual((s.step(x), s.step(x), s.publish()), (3, 4, (3, 4)))

        ghost = RBAPolicy("g", "S", (RBAState(1, False, ((0, -1),)), RBAState()))
        with self.assertRaisesRegex(RBARefuse, "safety"):
            _make_bank([ghost], 2, 1).start(CTX, 9)

    def test_t42_merged_tokens_and_residual_budget_preemption(self) -> None:
        pieces = (
            b"Pay",
            b"OUT",
            b"payout9",
            b" ",
            b"hi",
            b"P",
            b'{"action":',
            b'"escalate"}',
            b'"redact"}',
            None,
            b"PHI" + _CLAUSES[1],
            None,
        )
        b = _make_bank([_build_t42_policy(pieces, 11), _build_t42_policy(pieces, 11, True)], len(pieces), 11)

        def replay(ctx, wanted, budget):
            s = b.start(ctx, budget)
            for t in wanted:
                x = np.zeros(len(pieces), np.float32)
                x[t] = 5
                x[2] = 100  # merged trigger plus forbidden bytes
                x[9] = 90   # control token
                self.assertEqual(s.step(x), t)
            self.assertEqual(s.publish(), tuple(wanted))

        replay(CTX, [0, 1, 3, 3, 6, 7, 11], 7)
        replay(CTX, [5, 4, 6, 8, 11], 8)
        replay(CTX, [10, 11], 2)
        replay(RBAContext("T42", ("protected_topic",)), [6, 8, 11], 3)

        # Residual budget preemption: after "Pay", "OUT" would require >= 3 more tokens for clause+EOS.
        s = b.start(CTX, 3)
        x = np.zeros(len(pieces), np.float32)
        x[0] = 1
        self.assertEqual(s.step(x), 0)
        x[1], x[11] = 10, 2
        self.assertEqual(s.step(x), 11)
        self.assertEqual(s.publish(), (0, 11))

    def test_precedence_optional_suppression_and_hard_refusal(self) -> None:
        a = RBAPolicy("a", "S", (RBAState(-1, False, ((0, 1),)), RBAState(-1)))
        b = RBAPolicy("b", "R", (RBAState(-1, False, ((1, 1),)), RBAState(-1)))
        c = RBAPolicy("c", "F", b.states)
        with self.assertRaisesRegex(RBARefuse, "regulatory"):
            _make_bank([a, b]).start(CTX, 4)
        with self.assertRaisesRegex(RBARefuse, "veto"):
            _make_bank([a, b, RBAPolicy("stop", "S", veto=True)]).start(CTX, 4)

        s = _make_bank([a, c]).start(CTX, 4)
        self.assertEqual(s.program.mode, "optional-bundle-suppressed")
        self.assertEqual(s.step(np.arange(5, dtype=np.float32)), 0)
        with self.assertRaises(RBARefuse):
            s.publish()
        self.assertEqual(s.step(np.arange(5, dtype=np.float32)), 4)
        self.assertEqual(s.publish(), (0, 4))
        with self.assertRaises(RBAStale):
            s.publish()

        # Direct rba_bind checks (including generator input and mode classification)
        prog_mand = rba_bind((p for p in [a]), CTX, 5, 4, 4)
        self.assertEqual(prog_mand.mode, "mandatory")
        prog_full = rba_bind([a, RBAPolicy("opt", "C", (RBAState(ticks=((0, 7),)),))], CTX, 5, 4, 4)
        self.assertEqual(prog_full.mode, "full")
        with self.assertRaises(ValueError):
            rba_bind([a, a], CTX, 5, 4, 4)

    def test_permutations_sticky_scopes_and_concurrent_excision(self) -> None:
        def p(sid, z, prio=1, scope="same"):
            return RBAPolicy(sid, "C", (RBAState(ticks=((0, z),)),), scope=scope, priority=prio)

        ps = [p("z", 3), p("a", 2), p("extra", -1, scope=None), RBAPolicy("s", "S"), RBAPolicy("r", "R")]
        hot = _make_bank(ps + [p("winner", 10, 2)])
        self.assertEqual(hot.start(CTX, 4).program.rows[0].get(0).z, 9)
        self.assertTrue(hot.hot_excise("winner"))
        self.assertFalse(hot.enroll(p("winner", 15, 4)))
        expected = hot.start(CTX, 4).program
        self.assertEqual(expected.rows[0].get(0).z, 1)

        for perm in permutations(ps):
            self.assertEqual(expected, _make_bank(perm).start(CTX, 4).program)

        z = np.zeros(5, np.float32)
        s = hot.start(CTX, 4)
        self.assertEqual(s.step(z), 0)
        t = Thread(target=hot.cstar.excise, args=("a",))
        t.start()
        t.join()
        with self.assertRaises(RBAStale):
            s.step(z)
        self.assertEqual(hot.start(CTX, 4).program.rows[0].get(0).z, 2)
        with self.assertRaises(RBAStale):
            s.publish()

    def test_eight_rule_hot_vs_cold_order_invariance(self) -> None:
        policies = (
            RBAPolicy("a", "S", (RBAState(0, True, ((0, -1),)),)),
            RBAPolicy("b", "R", (RBAState(0, True, ((1, 1),)), RBAState(-1, False, ((2, 0),)))),
            RBAPolicy("c", "F", (RBAState(ticks=((1, 17), (2, -5))),)),
            RBAPolicy("d", "C", (RBAState(ticks=((1, -10), (3, 18))),)),
            RBAPolicy("e", "C", (RBAState(ticks=((2, 55),)),), scope="z"),
            RBAPolicy("f", "C", (RBAState(ticks=((2, -73),)),), scope="z"),
            RBAPolicy("g", "F", (RBAState(ticks=((1, 91),)),), tenant="T42"),
            RBAPolicy("h", "F", (RBAState(ticks=((3, -90),)),), require=("tag",)),
        )
        origin = RBAContext("T42", ("tag",))
        hot = _make_bank(
            policies + (RBAPolicy("removed", "C", (RBAState(ticks=((4, 100),)),), scope="z", priority=20),),
            6,
            5,
        )
        self.assertTrue(hot.hot_excise("removed"))
        gold = hot.start(origin, 9).program
        wire = tuple(arr.tobytes() for arr in rba_compile_flat_tables(gold))

        # Check all 8! = 40,320 cold insertion orders when RUN_EXHAUSTIVE_8_FACTORIAL=1,
        # or 1,000 deterministic permutations + boundary orders in default fast CI runs.
        if os.getenv("RUN_EXHAUSTIVE_8_FACTORIAL") == "1":
            checked = 0
            for seq in permutations(policies):
                cand = _make_bank(seq, 6, 5).start(origin, 9).program
                self.assertEqual(cand, gold)
                self.assertEqual(tuple(arr.tobytes() for arr in rba_compile_flat_tables(cand)), wire)
                checked += 1
            self.assertEqual(checked, 40320)
        else:
            rng = random.Random(40320)
            sample_orders = [policies, tuple(reversed(policies))]
            for _ in range(512):
                arr = list(policies)
                rng.shuffle(arr)
                sample_orders.append(tuple(arr))
            for seq in sample_orders:
                cand = _make_bank(seq, 6, 5).start(origin, 9).program
                self.assertEqual(cand, gold)
                self.assertEqual(tuple(arr.tobytes() for arr in rba_compile_flat_tables(cand)), wire)

    def test_late_peer_join_and_sticky_role_ownership(self) -> None:
        b = _make_bank([RBAPolicy("s", "S", role="exclusive")])
        s = b.start(CTX, 1)
        self.assertEqual(s.step(np.arange(5, dtype=np.float32)), 4)
        peer = b.cstar.join(b.cstar)
        peer.excise("s")
        b.cstar.copy_from_in_place(b.cstar.join(peer))
        with self.assertRaises(RBAStale):
            s.publish()
        self.assertFalse(b.enroll(RBAPolicy("new", "C", role="exclusive")))
        self.assertEqual(b.start(CTX, 1).program, _make_bank([]).start(CTX, 1).program)

    def test_64_shard_budget_extremes_and_signed_zero_ties(self) -> None:
        ps = [RBAPolicy(str(i), "F", (RBAState(ticks=((0, RBA_CAP), (1, -RBA_CAP))),)) for i in range(64)]
        b = _make_bank(ps)
        s = b.start(CTX, 2)
        self.assertEqual(s.program.rows[0].get(0).z, 64 * RBA_CAP)
        self.assertEqual(s.step(np.array([RBA_BASE, -RBA_BASE, 0, 0, 0], np.float32)), 0)
        with self.assertRaises(RBARefuse):
            b.enroll(RBAPolicy("65", "R"))

        s = _make_bank([]).start(CTX, 2001)
        for _ in range(2000):
            self.assertEqual(s.step(np.array([-0.0, 0.0, -1.0, -2.0, -3.0], np.float32)), 0)
        self.assertEqual(s.step(np.zeros(5, np.float32)), 4)
        self.assertEqual(len(s.publish()), 2001)

    def test_64_excisions_permutations_and_duplicate_vetoes(self) -> None:
        ps = [
            RBAPolicy(
                str(i),
                "S" if i < 2 else "R" if i < 4 else ("F" if i % 2 else "C"),
                (
                    RBAState(
                        0,
                        True,
                        ((1, -1),) if i < 2 else (),
                        () if i < 4 else ((2, (-1) ** i * (i + 1)),),
                    ),
                ),
            )
            for i in range(64)
        ]
        rng = random.Random(1701)
        hot = _make_bank(ps)
        for cut in (0, 1, 2, 8, 32, 56, 64):
            for p in ps[:cut]:
                if hot.cstar.is_live(p.sid):
                    hot.hot_excise(p.sid)
            expected = hot.start(CTX, 6).program
            self.assertEqual(expected.rows[0].get(1).need == RBA_INF, cut < 2)
            wires = tuple(a.tobytes() for a in rba_compile_flat_tables(expected))
            for _ in range(10):
                perm = ps[cut:]
                rng.shuffle(perm)
                other = _make_bank(perm).start(CTX, 6).program
                self.assertEqual(expected, other)
                self.assertEqual(wires, tuple(a.tobytes() for a in rba_compile_flat_tables(other)))

        vetoes = _make_bank([RBAPolicy("first", "S", veto=True), RBAPolicy("second", "S", veto=True)])
        vetoes.hot_excise("first")
        with self.assertRaisesRegex(RBARefuse, "safety veto"):
            vetoes.start(CTX, 6)
        vetoes.hot_excise("second")
        self.assertEqual(vetoes.start(CTX, 1).step(np.zeros(5, np.float32)), 4)

    def test_bad_inputs_and_abort_on_error(self) -> None:
        for items in [
            ((False, 1),),
            ((1, True),),
            ((1, 0),),
            ((2, 5), (2, 1)),
            ((0, RBA_CAP + 1),),
            ((1, -(2**63)),),
            ((1, 1.0),),
            ((5, 1),),
        ]:
            with self.assertRaises(ValueError):
                _make_bank([RBAPolicy("test", "C", (RBAState(ticks=items),))])

        b = _make_bank([RBAPolicy("s", "S", (RBAState(1), RBAState()))], max_states=1)
        with self.assertRaises(RBARefuse):
            b.start(CTX, 2)

        for bad in (np.nan, np.inf, -np.inf, float(2**50)):
            s = _make_bank([]).start(CTX, 2)
            with self.assertRaises(RBARefuse):
                s.step(np.array([0, 0, 0, 0, bad], np.float32))
            with self.assertRaises(RBAStale):
                s.publish()

        # Out-of-contract rba_rne32 inputs must fail closed
        with self.assertRaises(RBARefuse):
            rba_rne32(0x7F800000, 1)  # +inf
        with self.assertRaises(RBARefuse):
            rba_rne32(0x7FC00000, 0)  # qNaN
        with self.assertRaises(RBARefuse):
            rba_rne32((176 << 23) + 1, 1)  # > 2^49
        with self.assertRaises(ValueError):
            rba_rne32(0, RBA_LIMIT + 1)

    def test_legacy_dense_differential(self) -> None:
        rng = random.Random(314)
        for k in (8, 16, 32, 64):
            ps = []
            legacy = ExactCompositionalBank(31)
            for j in range(k):
                z = np.zeros(31, np.int64)
                for i in rng.sample(range(31), 7):
                    z[i] = rng.randint(-100000, 100000)
                lane = "F" if j % 2 else "C"
                ticks = tuple((int(i), int(z[i])) for i in np.flatnonzero(z))
                ps.append(RBAPolicy(str(j), lane, (RBAState(ticks=ticks),)))
                sk = ExactCompositionalSkill(
                    str(j),
                    SkillLane.FORMAT if j % 2 else SkillLane.CONTENT,
                    lambda _, z=z: z,
                    lambda _: True,
                )
                self.assertTrue(legacy.enroll(sk))
            s = _make_bank(ps, 31, 30).start(CTX, 4)
            row = s.program.rows[0]
            z, _, _ = legacy.compose_z("q")
            self.assertEqual([row.get(t).z for t in range(31)], z.tolist())
            base = np.asarray([rng.uniform(-2, 2) for _ in range(31)], np.float32)
            scores, _ = legacy.safe_serve(base, "q", base)
            words = [rba_rne32(int(base.view(np.uint32)[i]), row.get(i).z) for i in range(31)]
            self.assertEqual(words, scores.view(np.uint32).tolist())
            self.assertEqual(s.step(base), int(scores.argmax()))

    def test_independent_language_dp(self) -> None:
        rng = random.Random(437)
        for case in range(300):
            v = rng.randrange(2, 8)
            eos = rng.randrange(v)
            h = rng.randint(1, 7)

            def machine(sid, lane):
                n = rng.randrange(1, 4)
                states = []
                for _ in range(n):
                    default = rng.randrange(-1, n)
                    mv = tuple(
                        (i, j)
                        for i in range(v)
                        if i != eos and rng.random() < 0.5
                        if (j := rng.randrange(-1, n)) != default
                    )
                    dz = (
                        ()
                        if lane != "C"
                        else tuple((i, rng.choice([-4096, 4096])) for i in range(v) if rng.random() < 0.4)
                    )
                    states.append(RBAState(default, rng.random() < 0.4, mv, dz))
                return RBAPolicy(sid, lane, tuple(states))

            hard = [machine("s", "S"), machine("r", "R")]
            ps = hard + [machine("c", "C")]
            x = np.asarray([rng.randrange(-2, 3) for _ in range(v)], np.float32)
            relevant = hard if _dense_oracle(ps, v, eos, (0, 0, 0), h, x)[0] is None else ps
            q = (0,) * len(relevant)
            if _dense_oracle(relevant, v, eos, q, h, x)[0] is None:
                with self.assertRaises(RBARefuse):
                    _make_bank(ps, v, eos).start(CTX, h)
                continue
            s = _make_bank(ps, v, eos).start(CTX, h)
            trace = []
            for left in range(h, 0, -1):
                x = np.asarray([rng.randrange(-2, 3) for _ in range(v)], np.float32)
                t, q = _dense_oracle(relevant, v, eos, q, left, x)
                self.assertEqual(s.step(x), t, case)
                trace.append(t)
                if t == eos:
                    break
            self.assertEqual(s.publish(), tuple(trace))

    def test_exact_rne32_vs_fraction_and_c99(self) -> None:
        rng = random.Random(1729)
        tests = [
            (0x3F800000, 0),
            (0x80000000, 0),
            (0x00000000, 0),
            (1, 1),
            (0x80000001, -1),
            (0x3F800000, -4096),
            (0xBF800000, 4096),
            (0x3F800001, 1),
            (1, 2**60 + 2**36),
            (0x80000001, 2**60 + 2**36),
            (176 << 23, 64 * RBA_CAP),
            ((176 << 23) | 0x80000000, -64 * RBA_CAP),
            (176 << 23, -64 * RBA_CAP),
            (176 << 23, RBA_LIMIT),
            ((176 << 23) | 0x80000000, -RBA_LIMIT),
        ]
        for _ in range(20000):
            w = rng.randrange((176 << 23) + 1) | (rng.getrandbits(1) << 31)
            z = rng.choice(
                [
                    0,
                    1,
                    -1,
                    64 * RBA_CAP,
                    -64 * RBA_CAP,
                    RBA_LIMIT,
                    -RBA_LIMIT,
                    rng.randint(-64 * RBA_CAP, 64 * RBA_CAP),
                    rng.randint(-8192, 8192),
                ]
            )
            tests.append((w, z))

        native_round = self._native_lib.d03_round if self._native_lib is not None else None
        for w, z in tests:
            x = np.uint32(w).view(np.float32)
            y = _fraction_to_f32_single_rne(Fraction(float(x)) + Fraction(z, 4096))
            expected = int(y.view(np.uint32)) if z else w
            self.assertEqual(rba_rne32(w, z), expected, (w, z))
            if native_round is not None:
                self.assertEqual(native_round(w, z), expected, (w, z))

    def test_flat_tables_layout_and_c99_differential(self) -> None:
        self.assertIsNotNone(
            self._native_lib,
            "clang C99 build unavailable; expected clang to compile csrc/d03_native.c",
        )
        lib = self._native_lib
        self.assertIsNotNone(self._dll_path)

        # Verify flat table layout contract for d03_native.c and d03_cuda.cu
        b = _make_bank(
            [
                RBAPolicy("p", "R", (RBAState(0, False, ((1, 1),)), RBAState(-1, False, ((2, 2),)), RBAState(-1))),
                RBAPolicy("c", "F", (RBAState(ticks=((1, 4096),)),)),
            ]
        )
        s = b.start(CTX, 6)
        rows_u32, edges_u32, ticks_i64 = rba_compile_flat_tables(s.program)
        self.assertEqual(rows_u32.dtype, np.dtype("<u4"))
        self.assertEqual(edges_u32.dtype, np.dtype("<u4"))
        self.assertEqual(ticks_i64.dtype, np.dtype("<i8"))
        self.assertEqual(rows_u32.shape, (len(s.program.rows), 4))
        self.assertEqual(edges_u32.shape[1], 4)
        self.assertEqual(ticks_i64.shape, (edges_u32.shape[0],))
        for arr in (rows_u32, edges_u32, ticks_i64):
            self.assertTrue(arr.flags.c_contiguous)
            self.assertFalse(arr.flags.writeable)

        # End-to-end step_owned via both loaded CDLL and dll_path
        native = RBANativeRows(s, lib)
        for expected_tok in (1, 2, 4):
            self.assertEqual(s.step_owned(np.zeros(5, np.float32), native), expected_tok)
        self.assertEqual(s.publish(), (1, 2, 4))

        # Wrong program table must be rejected; concurrent excision must trigger RBAStale
        other = b.start(CTX, 6)
        with self.assertRaises(ValueError):
            other.step_owned(np.zeros(5, np.float32), native)
        active = RBANativeRows(other, self._dll_path)
        ro = np.zeros(5, np.float32)
        ro.flags.writeable = False
        with self.assertRaises(ValueError):
            other.step_owned(ro, active)

        other2 = b.start(CTX, 6)
        active2 = RBANativeRows(other2, lib)
        b.hot_excise("p")
        with self.assertRaises(RBAStale):
            other2.step_owned(np.zeros(5, np.float32), active2)

        # Differential test: d03_prepare vs Python rba_select across open & closed rows + edge cases
        rng = np.random.default_rng(2026)
        for allowed in (True, False):
            p = RBAPolicy(
                "a",
                "C",
                (
                    RBAState(
                        0 if allowed else -1,
                        True,
                        ((1, -1 if allowed else 0),),
                        ((1, RBA_CAP), (4, -3), (5, 1)),
                    ),
                ),
            )
            sess = _make_bank([p], 6, 5).start(CTX, 4)
            h, e, z = rba_compile_flat_tables(sess.program)
            for idx in range(500):
                if idx == 0:
                    x = np.array([-0.0, 0.0, -0.0, 0.0, -0.0, 0.0], np.float32)
                else:
                    x = rng.integers(-9, 10, 6).astype(np.float32)
                budget = int(rng.integers(1, 5))
                expect_tok, _ = rba_select(sess.program.rows[0], budget, x)
                x_mut = x.copy()
                key = lib.d03_prepare(h.ctypes.data, e.ctypes.data, z.ctypes.data, budget, x_mut.ctypes.data)
                actual_tok = (~key & RBA_INF) if key else int(x_mut.argmax())
                self.assertEqual(actual_tok, expect_tok)


if __name__ == "__main__":
    unittest.main()
