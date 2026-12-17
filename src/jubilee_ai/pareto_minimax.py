"""V3-A01. Exact deterministic finite-machine synthesis, Python 3.10+.

[DERIVED-ANALYTIC] Costs count mutable labels only. All static tables are free.
Policies are explicit tables over reachable states. Loss is in nonnegative
integer units (use a common denominator for finite rational test suites).
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from functools import lru_cache
from math import comb
from typing import Iterable


def _nat(x, name):
    if type(x) is not int or x < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return x


def bits(n: int) -> int:
    if not _nat(n, "label count"):
        raise ValueError("empty alphabet")
    return (n - 1).bit_length()


def names(items):
    seen = {}
    return tuple(seen.setdefault(item, len(seen)) for item in items)


Table = tuple[tuple[int, ...], ...]
Label = tuple[int, int]
Point = tuple[int, int, int]


@dataclass(frozen=True)
class Reference:
    """D is the kernel of disclosure. Each action has a pre-state reply.
    Keep triples (state, action, query) constrain unrelated updates.
    Cold triples (state, action, survivor) compare entire future responses.
    """
    step: Table
    serve: tuple[int, ...]
    disclosure: tuple[int, ...]
    start: int = 0
    keep: tuple[tuple[int, int, int], ...] = ()
    cold: tuple[tuple[int, int, int], ...] = ()

    def __post_init__(self):
        n = len(self.step)
        if not n or len(self.disclosure) != n or _nat(self.start, "start") >= n:
            raise ValueError("invalid state space")
        m = len(self.step[0])
        if any(len(row) != m or any(_nat(y, "target") >= n for y in row)
               for row in self.step):
            raise ValueError("transition table is not total")
        if any(_nat(q, "query") >= m for q in self.serve) or len(set(self.serve)) != len(self.serve):
            raise ValueError("bad serve actions")
        for group, bound in ((self.keep, m), (self.cold, n)):
            for x, a, z in group:
                if _nat(x, "state") >= n or _nat(a, "action") >= m or _nat(z, "index") >= bound:
                    raise ValueError("constraint outside machine")
        for code in self.disclosure:
            _nat(code, "disclosure")
        todo, visited = [self.start], {self.start}
        while todo:
            for y in self.step[todo.pop()]:
                if y not in visited:
                    visited.add(y)
                    todo.append(y)
        if len(visited) != n:
            raise ValueError("remove unreachable states first")


@dataclass(frozen=True)
class Policy:
    output: Table
    loss: int = 0

    def __post_init__(self):
        _nat(self.loss, "loss")


def _shape(h, p):
    if len(p.output) != len(h.step) or any(len(row) != len(h.step[0]) for row in p.output):
        raise ValueError("incomplete policy")
    if any(type(v) is not int for row in p.output for v in row):
        raise ValueError("response symbols must be integers")


def refine(h: Reference, p: Policy, serve) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return stable block IDs and block counts, including the initial partition."""
    _shape(h, p)
    if len(serve) != len(h.step):
        raise ValueError("incomplete partition")
    j = names(zip(serve, p.output))
    counts = [max(j) + 1]
    for _ in h.step:
        new = names((j[x], tuple(j[y] for y in row)) for x, row in enumerate(h.step))
        if j == new:
            return j, tuple(counts)
        counts.append(max(new) + 1)
        if counts[-1] <= counts[-2]:
            raise ArithmeticError("non-strict split")
        j = new
    raise ArithmeticError("refinement did not stabilize")


def admissible(h: Reference, p: Policy) -> bool:
    _shape(h, p)
    if any(p.output[x][q] != p.output[h.step[x][a]][q] for x, a, q in h.keep):
        return False
    if h.cold:
        beh, _ = refine(h, p, (0,) * len(h.step))
        if any(beh[h.step[x][a]] != beh[z] for x, a, z in h.cold):
            return False
    return True


def _reads(h, p):
    return tuple(tuple(row[q] for q in h.serve) for row in p.output)


def partitions(h: Reference, p: Policy):
    """Enumerate each permitted partition once by restricted growth on D blocks."""
    if not admissible(h, p):
        return
    atoms = names(h.disclosure)
    required = {}
    for atom, obs in zip(atoms, _reads(h, p)):
        if required.setdefault(atom, obs) != obs:
            return
    # Stack entries contain a D-to-S map and the required observation of each S.
    stack = [((), ())]
    while stack:
        assigned, reads = stack.pop()
        if len(assigned) == len(required):
            yield tuple(assigned[i] for i in atoms)
            continue
        obs = required[len(assigned)]
        stack.append((assigned + (len(reads),), reads + (obs,)))
        for i in range(len(reads) - 1, -1, -1):
            if reads[i] == obs:
                stack.append((assigned + (i,), reads))


@dataclass(frozen=True)
class Machine:
    """Static tables. The only mutable state of an execution is one Label."""
    initial: Label
    read: tuple[dict[int, int], ...]
    reply: dict[Label, tuple[int, ...]]
    tick: dict[Label, tuple[Label, ...]]

    def response(self, z: Label, a: int) -> int:
        if a in self.read[z[0]]:
            return self.read[z[0]][a]
        return self.reply[z][a]

    def run(self, actions: Iterable[int]):
        z = self.initial
        for a in actions:
            if _nat(a, "action") >= len(self.tick[z]):
                raise ValueError("unknown action")
            yield self.response(z, a)
            z = self.tick[z][a]


@dataclass(frozen=True)
class Solution:
    machine: Machine
    encode: tuple[Label, ...]  # synthesis certificate, never consulted by run()
    fibers: tuple[int, ...]
    levels: tuple[int, ...]
    loss: int

    @property
    def counts(self):
        return len(self.machine.tick), len(self.fibers), max(self.fibers)

    @property
    def point(self):
        _, v, t = self.counts
        return bits(v), bits(t), self.loss


def synthesize(h: Reference, p: Policy, serve) -> Solution:
    if not admissible(h, p):
        raise ValueError("failed protected or cold condition")
    s = names(serve)
    if len(s) != len(h.step):
        raise ValueError("incomplete partition")
    mandatory, query = {}, {}
    for d, v, out in zip(h.disclosure, s, _reads(h, p)):
        if mandatory.setdefault(d, v) != v or query.setdefault(v, out) != out:
            raise ValueError("illegal disclosure or ambiguous serving response")
    j, counts = refine(h, p, s)
    ranks = [{} for _ in query]
    enc = tuple((v, ranks[v].setdefault(c, len(ranks[v]))) for v, c in zip(s, j))
    tick, emit = {}, {}
    for x, z in enumerate(enc):
        row = tuple(enc[y] for y in h.step[x])
        if tick.setdefault(z, row) != row or emit.setdefault(z, p.output[x]) != p.output[x]:
            raise ArithmeticError("unstable class")
    read = tuple(dict(zip(h.serve, query[v])) for v in range(len(ranks)))
    m = Machine(enc[h.start], read, emit, tick)
    return Solution(m, enc, tuple(map(len, ranks)), counts, p.loss)


def dominates(x: Point, y: Point) -> bool:
    return x != y and all(a <= b for a, b in zip(x, y))


def frontier(h: Reference, policies: Iterable[Policy]) -> dict[Point, Solution]:
    """The iterable defines the permitted policy family, including response restrictions."""
    best = {}
    for p in policies:
        for s in partitions(h, p):
            sol = synthesize(h, p, s)
            z = sol.point
            if z in best or any(dominates(x, z) for x in best):
                continue
            best = {x: w for x, w in best.items() if not dominates(z, x)}
            best[z] = sol
    return dict(sorted(best.items()))


def key_problem(n: int, q: int, sticky=True):
    """Independent coordinates. -2 unseen, -1 removed, 0..q-1 live.
    Per key actions in order: read, erase, put(0), ..., put(q-1).
    In collapse mode both inactive states allow the same unconditional write.
    """
    _nat(n, "keys")
    if _nat(q, "values") == 0:
        raise ValueError("at least one live answer required")
    states = list(product(range(-2, q), repeat=n))
    idx = {w: i for i, w in enumerate(states)}
    reads = tuple(i * (q + 2) for i in range(n))
    step, output, keep, cold = [], [], [], []
    for x, w in enumerate(states):
        nxt, replies = [], []
        for i, value in enumerate(w):
            def replace(v):
                return idx[w[:i] + (v,) + w[i + 1:]]
            nxt.extend((x, replace(-1)))
            replies.extend((max(-1, value), 0))
            cold.append((x, reads[i] + 1, replace(-1)))
            for v in range(q):
                accepted = not sticky or value != -1
                nxt.append(replace(v) if accepted else x)
                replies.append(int(accepted))
            keep.extend((x, a, b) for a in range(reads[i] + 1, reads[i] + q + 2)
                        for b in reads if b != reads[i])
        step.append(tuple(nxt))
        output.append(tuple(replies))
    s = names(tuple(max(-1, v) for v in w) for w in states)
    return Reference(tuple(step), reads, s, 0, tuple(keep), tuple(cold)), Policy(tuple(output)), s


def _indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def _find_cover(d, r, k, balls, counter):
    """[DERIVED-ANALYTIC] Normalize a closest pair, then a third point by its two weights."""
    size = 1 << d
    all_words = (1 << size) - 1
    vol = balls[0].bit_count()
    if k * vol < size:
        return None
    if k == 1:
        return (0,) if balls[0] == all_words else None
    for gap in range(d, 0, -1):
        other = (1 << gap) - 1
        avail = [sum(1 << y for y in range(size) if (x ^ y).bit_count() >= gap)
                 for x in range(size)]
        free = avail[0] & avail[other]
        left = all_words ^ (balls[0] | balls[other])
        if not left:
            return (0, other)
        if k == 2 or left.bit_count() > (k - 2) * vol:
            continue

        def visit(todo, choices, slots):
            counter[0] += 1
            if not todo:
                return ()
            need = todo.bit_count()
            if need > slots * vol or choices.bit_count() < slots:
                return None
            if slots == 1:
                pivot = (todo & -todo).bit_length() - 1
                for x in _indices(choices & balls[pivot]):
                    if not (todo & ~balls[x]):
                        return (x,)
                return None
            gains = [(todo & balls[x]).bit_count() for x in _indices(choices)]
            gains.sort(reverse=True)
            if sum(gains[:slots]) < need:
                return None
            minimum = need - sum(gains[:slots - 1])
            if minimum > 1:
                choices = sum(1 << x for x in _indices(choices)
                              if (todo & balls[x]).bit_count() >= minimum)
            branch = min((balls[y] & choices for y in _indices(todo)), key=int.bit_count)
            for x in sorted(_indices(branch), key=lambda z: -(todo & balls[z]).bit_count()):
                choices ^= 1 << x
                rest = visit(todo & ~balls[x], choices & avail[x], slots - 1)
                if rest is not None:
                    return (x,) + rest
            return None

        for i in range(gap + 1):
            for j in range(d - gap + 1):
                x = (1 << i) - 1 | (((1 << j) - 1) << gap)
                if (free >> x) & 1:
                    tail = visit(left & ~balls[x], free & avail[x], k - 3)
                    if tail is not None:
                        return (0, other, x) + tail
    return None


@lru_cache(None)
def cover(d, r):
    """Return exact centers, first volume candidate and search node counts for each k."""
    if type(d) is not int or type(r) is not int or not 0 <= r <= d <= 7:
        raise ValueError("require integer 0 <= r <= d <= 7")
    size = 1 << d
    vol = sum(comb(d, i) for i in range(r + 1))
    first = (size + vol - 1) // vol
    if r == 0:
        return tuple(range(size)), first, ()
    balls = [sum(1 << y for y in range(size) if (x ^ y).bit_count() <= r)
             for x in range(size)]
    nodes = []
    for k in range(first, size + 1):
        count = [0]
        code = _find_cover(d, r, k, balls, count)
        nodes.append(count[0])
        if code is not None:
            if len(code) != k or any(min((x ^ c).bit_count() for c in code) > r
                                     for x in range(size)):
                raise ArithmeticError("invalid cover")
            return tuple(sorted(code)), first, tuple(nodes)
    raise ArithmeticError("cube has no cover")


def cover_table(limit=7):
    if _nat(limit, "limit") > 7:
        raise ValueError("supported dimensions end at seven")
    return {(d, r): cover(d, r)[0] for d in range(limit + 1) for r in range(d + 1)}


def source_problem(d: int, r: int):
    """Read, erase, register(x). Repeated registration while active is rejected.
    History 0 is empty, 1 is revoked, 2+x is the raw word x.
    """
    code, _, _ = cover(d, r)
    size = 1 << d
    pred = tuple(min(code, key=lambda c: ((x ^ c).bit_count(), c)) for x in range(size))
    loss = max((x ^ c).bit_count() for x, c in enumerate(pred))
    step, out = [], []
    for x in range(size + 2):
        step.append((x, 1) + (tuple(range(2, size + 2)) if x == 0 else (x,) * size))
        out.append(((-1 if x < 2 else pred[x - 2]), 0) + (int(x == 0),) * size)
    ref = Reference(tuple(step), (0,), (0, 0) + tuple(range(1, size + 1)),
                    cold=tuple((x, 1, 1) for x in range(size + 2)))
    return ref, Policy(tuple(out), loss), names(row[0] for row in out)


def independent(left, right):
    """Asynchronous product. Cross-component updates preserve all other reads."""
    h, p, s = left
    k, f, t = right
    m, w = len(h.step[0]), len(k.step)
    pairs = tuple(product(range(len(h.step)), range(w)))
    step = tuple(tuple(u * w + y for u in h.step[x]) + tuple(x * w + v for v in k.step[y])
                 for x, y in pairs)
    g = Policy(tuple(p.output[x] + f.output[y] for x, y in pairs), max(p.loss, f.loss))
    serve = h.serve + tuple(m + a for a in k.serve)
    d = names((h.disclosure[x], k.disclosure[y]) for x, y in pairs)
    cold = (tuple((x * w + y, a, z * w + y) for x, a, z in h.cold for y in range(w)) +
            tuple((x * w + y, m + a, x * w + z) for y, a, z in k.cold for x in range(len(h.step))))
    keep = (tuple((x * w + y, a, q) for x, a, q in h.keep for y in range(w)) +
            tuple((x * w + y, m + a, m + q) for y, a, q in k.keep for x in range(len(h.step))))
    # Cross-component preservation follows from the two transition comprehensions.
    return (Reference(step, serve, d, h.start * w + k.start, keep, cold), g,
            names((s[x], t[y]) for x, y in pairs))


def transfer_frontier(n: int, q: int, d: int):
    """All radii, with exact product counts; remove ties after field rounding."""
    if _nat(d, "dimension") > 7 or not _nat(q, "values"):
        raise ValueError("unsupported dimension or empty live alphabet")
    _nat(n, "keys")
    candidates = {}
    for r in range(d + 1):
        k = len(cover(d, r)[0])
        counts = ((q + 2) ** n * (k + 2), (q + 1) ** n * (k + 1), 2 ** (n + 1))
        candidates[(bits(counts[1]), bits(counts[2]), r)] = counts
    return {x: v for x, v in sorted(candidates.items())
            if not any(dominates(y, x) for y in candidates)}
