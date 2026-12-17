"""Exact finite-law routing. Standard library and NumPy only.

Use Fraction, integer or decimal strings for exact model inputs. A binary64
float is read through its shortest decimal spelling. Laws must sum to one
exactly. The index of a symbol in its probe's alphabet is the wire format.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from decimal import Context, Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from typing import Callable, Iterable, NamedTuple, Sequence

import numpy as np

ZERO, ONE = F(0), F(1)


def _r(x: object) -> F:
    if type(x) is F:
        return x
    if type(x) is int or isinstance(x, np.integer):
        return F(int(x))
    if type(x) in (str, float, Decimal) or isinstance(x, np.floating):
        try:
            return F(str(x))
        except (ValueError, OverflowError, ZeroDivisionError) as exc:
            raise ValueError("expected a finite rational") from exc
    raise TypeError("use integer, decimal, rational string or Fraction")


def _numbers(xs: Iterable) -> tuple[F, ...]:
    if isinstance(xs, (str, bytes, set, frozenset, dict)):
        raise TypeError("expected an ordered vector")
    return tuple(_r(x) for x in xs)


def _unit(x: object) -> F:
    x = _r(x)
    if not ZERO <= x <= ONE:
        raise ValueError("probability outside [0,1]")
    return x


def _dot(xs, ys) -> F:
    return sum((x * y for x, y in zip(xs, ys, strict=True)), ZERO)


class PassiveSolution(NamedTuple):
    f: tuple[F, ...]
    lambda_star: F
    beta_star: F
    gap_zero: bool


class ExactPassiveNPDual:
    @staticmethod
    def solve_passive_np(p: Sequence, q: Sequence, r: object) -> PassiveSolution:
        """Nonnegative masses need not be normalized. Empty input allows only r=0."""
        p, q, r = _numbers(p), _numbers(q), _r(r)
        if len(p) != len(q) or any(x < 0 for x in p + q):
            raise ValueError("misaligned or negative masses")
        if not ZERO <= r <= sum(p, ZERO):
            raise ValueError("infeasible recall mass")
        f = [ZERO] * len(p)
        price, left = ZERO, r
        for ratio, i in sorted((b / a, i) for i, (a, b) in enumerate(zip(p, q)) if a):
            if not left:
                break
            price = ratio
            f[i] = min(ONE, left / p[i])
            left -= f[i] * p[i]
        beta = _dot(q, f)
        dual = price * r - sum((max(price * a - b, ZERO) for a, b in zip(p, q)), ZERO)
        if left or _dot(p, f) != r or price < 0 or beta != dual or not all(0 <= z <= 1 for z in f):
            raise ArithmeticError("invalid passive certificate")
        return PassiveSolution(tuple(f), price, beta, beta == dual)


solve_passive_np = ExactPassiveNPDual.solve_passive_np


def _decimal(x: F) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def _kl(p: tuple[F, ...], q: tuple[F, ...], *, prec: int = 80) -> Decimal:
    """Cancellation-free directional KL in nats using Bregman identity `sum b_i * ((1+x_i) ln(1+x_i) - x_i)`.

    Every summand is strictly non-negative (`>= 0`), eliminating linear cancellation even for
    arbitrarily small perturbations `|x_i| = |a_i - b_i| / b_i = 10^-81` (`B03-20`).
    """
    if p == q:
        return Decimal(0)
    work_prec = max(80, int(prec)) + 24
    with localcontext(Context(prec=work_prec)):
        total = Decimal(0)
        tol = Decimal(10) ** (-(work_prec - 6))
        for a, b in zip(p, q, strict=True):
            if a and not b:
                return Decimal("Infinity")
            if a == b:
                continue
            if not a:
                # 0 * ln(0/b) - (0 - b) = +b
                total += _decimal(b)
                continue
            x_q = (a - b) / b
            if abs(x_q) <= F(1, 10_000):
                # Alternating series for (1 + x) ln(1 + x) - x = sum_{k>=2} (-1)^k x^k / (k * (k - 1))
                x_d = _decimal(x_q)
                pow_x = x_d * x_d
                sign = Decimal(1)
                series = Decimal(0)
                for k in range(2, work_prec + 64):
                    term = sign * pow_x / Decimal(k * (k - 1))
                    series += term
                    if abs(term) <= tol * max(Decimal(0), abs(series)):
                        break
                    pow_x *= x_d
                    sign = -sign
                total += _decimal(b) * series
            else:
                total += _decimal(a) * _decimal(a / b).ln() - _decimal(a - b)
    with localcontext(Context(prec=max(80, int(prec)))):
        return max(Decimal(0), +total)


@dataclass(frozen=True, slots=True)
class Probe:
    name: str
    live: tuple[F, ...]
    orphan: tuple[F, ...]
    cost: F = ONE
    kl_live: Decimal = field(init=False, repr=False)
    kl_orphan: Decimal = field(init=False, repr=False)

    def __post_init__(self):
        if type(self.name) is not str or not self.name.strip():
            raise ValueError("a nonblank probe name is required")
        a, b, c = _numbers(self.live), _numbers(self.orphan), _r(self.cost)
        if not a or len(a) != len(b) or min(a + b) < 0 or sum(a) != 1 or sum(b) != 1:
            raise ValueError("expected two aligned finite probability laws")
        if c < 0:
            raise ValueError("negative sampling cost")
        for name, val in (("live", a), ("orphan", b), ("cost", c),
                          ("kl_live", _kl(a, b)), ("kl_orphan", _kl(b, a))):
            object.__setattr__(self, name, val)

    @classmethod
    def binary(cls, name: str, accuracy: object, cost=ONE) -> Probe:
        p = _unit(accuracy)
        if not F(1, 2) < p < 1:
            raise ValueError("binary lattice requires 1/2 < p < 1")
        return cls(name, (p, 1-p), (1-p, p), cost)


class Route(NamedTuple):
    decision: str | None
    samples: int
    log_lr: float
    reason: str


def _log(odds: F) -> float:
    if odds == 0:
        return -math.inf
    if F(1, 2) <= odds <= 2:
        return math.log1p(float(odds - 1))
    if abs(odds.numerator.bit_length() - odds.denominator.bit_length()) < 1000:
        return math.log(float(odds))
    return math.log(odds.numerator) - math.log(odds.denominator)


@dataclass(frozen=True, slots=True)
class WaldActiveRouter:
    """Immutable snapshot. A callback receives the selected Probe, returns an index.

    The stopping statistic is the exact product representation of the LLR.
    The reported floating log is diagnostic. None is an abstention and never a
    successful binary decision. Set max_steps=None only with a stopping model.
    """
    probes: tuple[Probe, ...]
    threshold: F
    _best: tuple[Probe | None, Probe | None] = field(init=False, repr=False)

    def __post_init__(self):
        ps = tuple(self.probes)
        if any(type(z) is not Probe for z in ps) or len({z.name for z in ps}) != len(ps):
            raise ValueError("expected uniquely named probes")
        t = _r(self.threshold)
        if t <= 1:
            raise ValueError("threshold must be likelihood odds > 1")
        ps = tuple(sorted(ps, key=lambda z: z.name))
        good = [z for z in ps if z.live != z.orphan]

        def _pick_best(direction: str) -> Probe | None:
            if not good:
                return None
            cands = list(good)
            cur_vals = {z.name: getattr(z, direction) for z in cands}
            for prec in (80, 160, 320):
                if prec > 80:
                    for z in cands:
                        cur_vals[z.name] = _kl(z.live, z.orphan, prec=prec) if direction == "kl_live" else _kl(z.orphan, z.live, prec=prec)
                top_val = max(cur_vals[z.name] for z in cands)
                cands = [z for z in cands if cur_vals[z.name] == top_val]
                if len(cands) == 1 or top_val.is_infinite():
                    return cands[0]
            return cands[0]

        best = (_pick_best("kl_orphan"), _pick_best("kl_live"))
        object.__setattr__(self, "probes", ps)
        object.__setattr__(self, "threshold", t)
        object.__setattr__(self, "_best", best)

    @classmethod
    def symmetric(cls, p: object, m: int) -> WaldActiveRouter:
        if type(m) is not int or m < 1:
            raise ValueError("positive integer boundary required")
        z = Probe.binary("sign", p)
        return cls((z,), (z.live[0] / z.live[1]) ** m)

    def without(self, excluded: Iterable[str]) -> WaldActiveRouter:
        if isinstance(excluded, str):
            raise TypeError("supply an iterable of probe names")
        removed = frozenset(excluded)
        if any(type(x) is not str or not x.strip() for x in removed):
            raise ValueError("invalid probe name")
        return WaldActiveRouter(tuple(z for z in self.probes if z.name not in removed), self.threshold)

    def select(self, odds=ONE) -> Probe | None:
        """Maximize KL from the currently favored hypothesis. Live wins a prior tie."""
        odds = _r(odds)
        if odds <= 0:
            raise ValueError("interior odds must be positive")
        return self._best[int(odds >= 1)]

    def route(self, draw: Callable[[Probe], int | None], *, max_steps: int | None = 256) -> Route:
        if max_steps is not None and (type(max_steps) is not int or max_steps < 0):
            raise ValueError("invalid probe budget")
        odds, n = ONE, 0
        while max_steps is None or n < max_steps:
            z = self.select(odds)
            if z is None:
                return Route(None, n, _log(odds), "no-information")
            try:
                k = draw(z)
            except StopIteration:
                k = None
            if k is None:
                return Route(None, n, _log(odds), "unavailable")
            if not (type(k) is int or isinstance(k, np.integer)) or not 0 <= int(k) < len(z.live):
                return Route(None, n, _log(odds), "invalid-symbol")
            n += 1
            a, b = z.live[int(k)], z.orphan[int(k)]
            if not a and not b:
                return Route(None, n, _log(odds), "impossible-symbol")
            if not b:
                return Route("live", n, math.inf, "exclusive")
            odds *= a / b
            if odds >= self.threshold:
                return Route("live", n, _log(odds), "boundary")
            if odds * self.threshold <= 1:
                return Route("orphan", n, _log(odds), "boundary" if a else "exclusive")
        return Route(None, n, _log(odds), "budget")

    def solve_horizon(self, horizon: int, miss: object, false_alarm: object, *,
                      state_limit: int = 100000, column_limit: int = 1024) -> Certificate:
        """Exact min max conditional cost under two error caps. No abstentions."""
        return _solve(self.probes, horizon, _unit(miss), _unit(false_alarm), state_limit, column_limit)


class Stats(NamedTuple):
    miss: F
    false_alarm: F
    live_cost: F
    orphan_cost: F


@dataclass(frozen=True, slots=True)
class Policy:
    action: str | None
    decision: str | None
    branches: tuple[Policy, ...] = ()


LIVE = Policy(None, "live")
ORPHAN = Policy(None, "orphan")
STOPS = ((ORPHAN, Stats(ONE, ZERO, ZERO, ZERO)), (LIVE, Stats(ZERO, ONE, ZERO, ZERO)))


def _branch(z: Probe, sub: Sequence[Stats]) -> Stats:
    return Stats(_dot(z.live, (s.miss for s in sub)), _dot(z.orphan, (s.false_alarm for s in sub)),
                 z.cost + _dot(z.live, (s.live_cost for s in sub)),
                 z.cost + _dot(z.orphan, (s.orphan_cost for s in sub)))


def evaluate(tree: Policy, probes: Sequence[Probe], horizon: int) -> Stats:
    """Recompute the conditional error/cost vector from the actual tree."""
    if type(horizon) is not int or horizon < 0:
        raise ValueError("invalid horizon")
    menu = {z.name: z for z in probes}
    if len(menu) != len(probes):
        raise ValueError("duplicate action")
    memo = {}

    def visit(t, h):
        key = (id(t), h)
        if key in memo:
            return memo[key]
        if t.action is None:
            if t == LIVE:
                return STOPS[1][1]
            if t == ORPHAN:
                return STOPS[0][1]
            raise ValueError("invalid terminal action")
        z = menu.get(t.action)
        if h == 0 or z is None or t.decision is not None or len(t.branches) != len(z.live):
            raise ValueError("policy violates horizon, menu or alphabet")
        memo[key] = _branch(z, tuple(visit(s, h - 1) for s in t.branches))
        return memo[key]

    return visit(tree, horizon)


def _price(ps, h, weights, limit):
    """Bellman minimization of a linear functional of the four conditional metrics."""
    a, b, c, d = weights
    count = 0

    @lru_cache(maxsize=None)
    def visit(n, x, y):
        nonlocal count
        count += 1
        if count > limit:
            raise RuntimeError("DP state limit reached")
        w = (a*x, b*y, c*x, d*y)
        best = min(STOPS, key=lambda pair: _dot(w, pair[1]))
        low = _dot(w, best[1])
        if n and low > 0:
            for z in ps:
                if z.cost * (c*x + d*y) >= low:
                    continue
                kids = [visit(n-1, x*i, y*j) for i, j in zip(z.live, z.orphan)]
                s = _branch(z, [pair[1] for pair in kids])
                v = _dot(w, s)
                if v < low:
                    low, best = v, (Policy(z.name, None, tuple(pair[0] for pair in kids)), s)
        return best

    try:
        return visit(h, ONE, ONE)
    finally:
        visit.cache_clear()


def _solve5(columns, rhs):
    """Fraction Gauss-Jordan on a five-equation basis."""
    rows = [list(row) + [v] for row, v in zip(zip(*columns, strict=True), rhs, strict=True)]
    for i in range(5):
        j = next((k for k in range(i, 5) if rows[k][i]), None)
        if j is None:
            raise ArithmeticError("singular LP basis")
        rows[i], rows[j] = rows[j], rows[i]
        t = rows[i][i]
        rows[i] = [x / t for x in rows[i]]
        for k in range(5):
            if k != i and rows[k][i]:
                t = rows[k][i]
                rows[k] = [x - t*y for x, y in zip(rows[k], rows[i])]
    return tuple(row[-1] for row in rows)


def _master(entries, miss, false_alarm):
    # Variables are one artificial, four slacks, the worst cost and policy masses.
    cols = [tuple(F(i == j) for i in range(5)) for j in range(5)]
    cols.append((ZERO, ZERO, ZERO, -ONE, -ONE))
    cols.extend((ONE, *s) for _, s in entries)
    rhs = (ONE, miss, false_alarm, ZERO, ZERO)
    basis = list(range(5))
    for phase in (1, 2):
        obj = tuple(F(i == (0 if phase == 1 else 5)) for i in range(len(cols)))
        while True:
            B = [cols[j] for j in basis]
            sol = _solve5(B, rhs)
            if min(sol) < 0:
                raise ArithmeticError("primal feasibility lost")
            pi = _solve5(tuple(zip(*B)), (obj[j] for j in basis))
            # Bland's pivot order, including the leaving variable on ties.
            e = next((i for i in range(0 if phase == 1 else 1, len(cols))
                      if i not in basis and obj[i] < _dot(pi, cols[i])), None)
            if e is None:
                break
            move = _solve5(B, cols[e])
            choices = [(v / d, basis[i], i) for i, (v, d) in enumerate(zip(sol, move)) if d > 0]
            if not choices:
                raise ArithmeticError("unbounded restricted LP")
            basis[min(choices)[2]] = e
        val = _dot(pi, rhs)
        if phase == 2 or val > 0:
            return phase, val, pi, dict(zip(basis, sol))
        if 0 in basis:
            i = basis.index(0)
            basis[i] = next(j for j in range(1, len(cols))
                            if j not in basis and _solve5(B, cols[j])[i])
    raise ArithmeticError("LP phase error")


class Infeasible(ValueError):
    """Separating hyperplane, with a positive lower bound on weighted excess error."""
    def __init__(self, weights, separation):
        self.weights = weights
        self.separation = separation
        super().__init__(f"infeasible error caps, separating gap {separation}")


@dataclass(frozen=True, slots=True)
class Certificate:
    horizon: int
    caps: tuple[F, F]
    mixture: tuple[tuple[F, Policy], ...]
    stats: Stats
    weights: Stats
    value: F
    dual: F
    columns: int

    def verify(self, probes: Sequence[Probe], *, state_limit: int = 100000) -> bool:
        if (any(type(v) is not F for v in (*self.caps, *self.weights, *self.stats, self.value, self.dual))
                or any(type(w) is not F for w, _ in self.mixture)):
            return False
        if not self.mixture or sum(w for w, _ in self.mixture) != 1 or min(w for w, _ in self.mixture) < 0:
            return False
        a, b, c, d = self.weights
        if min(self.weights) < 0 or c+d != 1 or not all(0 <= v <= 1 for v in self.caps):
            return False
        actual = _mixture(self.mixture, probes, self.horizon)
        if actual != self.stats or any(u > v for u, v in zip(actual[:2], self.caps)):
            return False
        _, optimum = _price(probes, self.horizon, self.weights, state_limit)
        lower = _dot(self.weights, optimum) - _dot((a, b), self.caps)
        return lower == self.dual == self.value == max(actual[2:])


def _mixture(mixture, ps, h):
    values = [(w, evaluate(t, ps, h)) for w, t in mixture]
    return Stats(*(sum((w*s[i] for w, s in values), ZERO) for i in range(4)))


def _solve(ps, h, miss, false_alarm, state_limit, column_limit):
    if type(h) is not int or h < 0:
        raise ValueError("invalid horizon")
    if any(type(k) is not int or k < 1 for k in (state_limit, column_limit)):
        raise ValueError("positive integer computational limits required")
    entries = list(STOPS)
    while len(entries) <= column_limit:
        phase, val, pi, sol = _master(entries, miss, false_alarm)
        weights = Stats(*(-v for v in pi[1:]))
        if min(weights) < 0 or sum(weights[2:]) > (phase-1):
            raise ArithmeticError("invalid master dual")
        tree, s = _price(ps, h, weights, state_limit)
        if _dot(s, weights) < pi[0]:
            if any(t == s for _, t in entries):
                raise ArithmeticError("negative reduced cost on an existing column")
            entries.append((tree, s))
            continue
        if phase == 1:
            raise Infeasible(weights, val)
        # For zero optimum the worst-cost variable can be nonbasic. Nonnegative
        # costs let us increase the sum of its two dual prices to one.
        weights = weights._replace(orphan_cost=ONE-weights.live_cost)
        mix = tuple((sol[j], entries[j-6][0]) for j in sorted(sol) if j >= 6 and sol[j])
        result = Certificate(h, (miss, false_alarm), mix, _mixture(mix, ps, h),
                             weights, val, pi[0]-weights.miss*miss-weights.false_alarm*false_alarm,
                             len(entries))
        if not result.verify(ps, state_limit=state_limit):
            raise ArithmeticError("policy certificate did not verify")
        return result
    raise RuntimeError("policy column limit reached")
