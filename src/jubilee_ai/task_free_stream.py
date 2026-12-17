"""V3-A07. Integer-code online controller. Single writer, offline audit journal.
[DERIVED-ANALYTIC] Discovery reads x only. The CTT1 expert reads labels after prediction.
The two features at the end are the local regression coordinates.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from struct import pack
from typing import NamedTuple

import numpy as np
from jubilee_ai import continual_ttt as ct

Q = ct.Q
D, P, CLASSES = 3, 7, 3
MAX_T = ct.MAX_T
ALPHA = Fraction(1, 20)
X = tuple[int, int, int, int]
Anchor = tuple[int, X]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def integer(n, lo, hi):
    return ct.integer(n, lo, hi)


def codes(x) -> X:
    if isinstance(x, np.ndarray):
        check(x.shape == (4,) and x.dtype.kind in "iu", "expected 4 signed/unsigned integer codes")
    else:
        check(isinstance(x, (list, tuple)) and len(x) == 4, "expected four integer codes")
    return tuple(integer(a, -Q, Q) for a in x)


def distance(x: X, a: X) -> int:
    """[DERIVED-ANALYTIC] Squared diagonal Mahalanobis score times 256."""
    return 256 * ((x[0]-a[0])**2 + (x[1]-a[1])**2) + (x[2]-a[2])**2 + (x[3]-a[3])**2


def nearest(bank, x):
    return min(((distance(x, a), i) for i, a in bank), default=None)


class Event(NamedTuple):
    tick: int
    x: X
    y: int | None


class Control(NamedTuple):
    bank: tuple[Anchor, ...] = ()
    attempts: int = 0
    power: int = 0

    def capital(self):
        """Remaining risk in probability units after any threshold payout."""
        j = self.attempts
        return ALPHA / (j+1) + (ALPHA * self.power / (j*(j+1)) if j else 0)


class Record(NamedTuple):
    event: Event
    before: Control
    nearest_pair: tuple[int, int] | None
    after: Control
    dest: int | None


def gate(j: int, power: int, novel: bool):
    """Start after the first uncovered sample. Bet on subsequent surprises."""
    if not novel:
        return j, 0, False
    if power == 0:
        return j+1, 1, False
    w = power * 16
    if w >= 20*j*(j+1):
        return j, 0, True
    return j, w, False


def advance(c: Control, e: Event, pair, radius2, limit):
    if not c.bank:
        return Record(e, c, None, Control(((e.tick, e.x),)), e.tick)
    novel = pair[0] > radius2
    j, w, born = gate(c.attempts, c.power, novel and len(c.bank) < limit)
    if born:
        return Record(e, c, pair, Control(c.bank + ((e.tick, e.x),), j, 0), e.tick)
    return Record(e, c, pair, Control(c.bank, j, w), None if novel else pair[1])


def leaf_summary(e):
    # Last four outputs are a self-supervised identity target, including when y is absent.
    targets = [Q * int(e.y == k) for k in range(CLASSES)] + list(e.x)
    return ct.singleton(((Q, e.x[2], e.x[3]), targets, 0), D, P)


@dataclass(frozen=True, slots=True, eq=False)
class Node:
    lo: int
    hi: int
    data: ct.Summary
    left: Node | None = None
    right: Node | None = None

    @property
    def bit(self):
        return (self.lo ^ self.hi).bit_length()


def join(a, b):
    if a is None:
        return b
    if b is None:
        return a
    check(a.hi < b.lo, "chronology")
    return Node(a.lo, b.hi, ct.merge(a.data, b.data), a, b)


def put(root, leaf):
    """Path-compressed dyadic tree keyed by immutable stream time."""
    if root is None:
        return leaf
    t = leaf.lo
    b = root.bit
    if (t ^ root.lo).bit_length() > b:
        return join(leaf, root) if t < root.lo else join(root, leaf)
    check(b != 0, "duplicate leaf")
    if t & (1 << (b-1)):
        return join(root.left, put(root.right, leaf))
    return join(put(root.left, leaf), root.right)


def find_leaf(node, tick):
    while node.bit:
        node = node.right if tick & (1 << (node.bit-1)) else node.left
    check(node.lo == tick, "missing posting")
    return node


def cut(node, lo, hi):
    """[DERIVED-ANALYTIC] Inclusive range, at most 1+4h visits per root."""
    if node is None or hi < node.lo or node.hi < lo:
        return node, 1
    if lo <= node.lo and node.hi <= hi:
        return None, 1
    left, a = cut(node.left, lo, hi)
    right, b = cut(node.right, lo, hi)
    if left is node.left and right is node.right:
        return node, a+b+1
    return join(left, right), a+b+1


def logits(root, x):
    """[DERIVED-ANALYTIC] Integer numerators and common positive denominator
    for the first three CTT1 logits. Specialized symmetric 3x3 ridge solve.
    """
    if root is None:
        return (0, 0, 0), 1
    z = root.data.z
    a, b, c = map(int, z[0])
    _, d, e = map(int, z[1])
    f = int(z[2, 2]) + ct.LAMBDA
    a += ct.LAMBDA
    d += ct.LAMBDA
    u, v, w = d*f-e*e, c*e-b*f, b*e-c*d
    det = a*u + b*v + c*w
    check(det > 0, "invalid ridge determinant")
    q, r, s = Q, x[2], x[3]
    k = u*q + v*r + w*s
    m = v*q + (a*f-c*c)*r + (b*c-a*e)*s
    n = w*q + (b*c-a*e)*r + (a*d-b*b)*s
    scale = 4*Q*Q*(1 << ct.H)
    # Only these rows of the dyadic window contribute to classification.
    recent = [0, 0, 0]
    for age, gain, outer in root.data.table[0].active:
        t = gain << (ct.H-1-age)
        for i in range(CLASSES):
            recent[i] += t*(int(outer[i, 0])*q + int(outer[i, 1])*r + int(outer[i, 2])*s)
    scores = []
    for i in range(CLASSES):
        h, j, l = map(int, z[D+i])
        scores.append((h*k + j*m + l*n)*scale + recent[i]*det)
    return tuple(scores), det*scale*Q


def classify(root, x):
    nums, _ = logits(root, x)
    return max(range(CLASSES), key=nums.__getitem__)


def summary_wire(data):
    yield data.z.astype("<i8", copy=False).tobytes()
    yield pack("<I", data.veto)
    for row in data.table:
        yield pack("<BBB", row.dst, row.shift, len(row.active))
        for age, gain, outer in row.active:
            yield pack("<BB", age, gain)
            yield outer.astype("<i8", copy=False).tobytes()


def tree_wire(node):
    yield pack("<II", node.lo, node.hi)
    yield from summary_wire(node.data)
    if node.left is not None:
        yield from tree_wire(node.left)
        yield from tree_wire(node.right)


def normalize_ranges(spans):
    items = []
    for a, b in spans:
        a, b = integer(a, 0, MAX_T-1), integer(b, 0, MAX_T-1)
        check(a <= b, "reversed cut")
        items.append((a, b))
    merged = []
    for a, b in sorted(items):
        if merged and a <= merged[-1][1]+1:
            merged[-1] = merged[-1][0], max(b, merged[-1][1])
        else:
            merged.append((a, b))
    return merged


class Controller:
    """Input is x (four codes), optional class y and an optional monotone audit clock.
    No class, time, prediction error or externally supplied partition enters the gate.
    """
    def __init__(self, radius=710, capacity=16):
        self.radius = integer(radius, 1, 16384)
        self.radius2 = 256*self.radius**2
        self.capacity = integer(capacity, 1, 256)
        self._ctrl = Control()
        self._roots = {}
        self._records = {}
        self._ticks = []
        self._clock = -1

    @property
    def births(self):
        return tuple(i for i, _ in self._ctrl.bank)

    @property
    def control(self):
        return self._ctrl

    def observe(self, x):
        """Total prediction. The nearest expert can serve even outside admission."""
        x = codes(x)
        pair = nearest(self._ctrl.bank, x)
        key = None if pair is None else pair[1]
        return classify(self._roots.get(key), x), key

    def predict(self, x):
        return self.observe(x)[0]

    def scores(self, x):
        x = codes(x)
        pair = nearest(self._ctrl.bank, x)
        nums, den = logits(self._roots.get(pair[1]) if pair else None, x)
        return tuple(Fraction(a, den) for a in nums)

    def prototype(self, key):
        z = self._roots[key].data.z
        return tuple(Fraction(int(u)*Q, int(z[0, 0])) for u in z[D+CLASSES:, 0])

    def ingest(self, x, y=None, *, tick=None):
        t = integer(self._clock+1 if tick is None else tick, self._clock+1, MAX_T-1)
        e = Event(t, codes(x), None if y is None else integer(y, 0, CLASSES-1))
        rec = advance(self._ctrl, e, nearest(self._ctrl.bank, e.x), self.radius2, self.capacity)
        k = rec.dest
        if k is not None:
            root = put(self._roots.get(k), Node(t, t, leaf_summary(e)))
            self._roots[k] = root
        self._records[t] = rec
        self._ticks.append(t)
        self._clock, self._ctrl = t, rec.after
        return rec.dest

    def excise_event(self, t):
        return self.excise([(t, t)])

    def excise_window(self, first, last):
        return self.excise([(first, last)])

    def excise(self, spans):
        """Transactional for validation/computation errors, single writer.
        Jump over equal-input stretches. A changed winner moves its own leaf.
        Victims vanish from the journal. Retain the external clock high-water.
        """
        ranges = normalize_ranges(spans)
        work = dict(removed=0, control_steps=0, new_distances=0, reused_winners=0,
                    changed_postings=0, cuts=0, visits=0, reused_roots=0, jumped=0)
        ticks, old = self._ticks, self._records
        groups = []
        for a, b in ranges:
            i, j = bisect_left(ticks, a), bisect_right(ticks, b)
            if i < j:
                groups.append((i, j))
        if not groups:
            work["reused_roots"] = len(self._roots)
            return work
        roots = self._roots.copy()
        patches, deleted = {}, set()
        cursor = groups[0][0]
        control = old[ticks[cursor]].before
        memo = {}
        for i, j in groups + [(len(ticks), len(ticks))]:
            while cursor < i:
                t = ticks[cursor]
                rec = old[t]
                if control == rec.before:
                    work["jumped"] += i-cursor
                    control = old[ticks[i-1]].after
                    cursor = i
                    break
                pair = rec.nearest_pair
                if control.bank != rec.before.bank:
                    key = (rec.before.bank, control.bank)
                    if key not in memo:
                        former = dict(rec.before.bank)
                        memo[key] = (dict(control.bank),
                                     tuple(z for z in control.bank if z[0] not in former))
                    live, added = memo[key]
                    if pair is not None and pair[1] in live:
                        # The old minimizer still wins among the common anchors.
                        work["reused_winners"] += 1
                        work["new_distances"] += len(added)
                        other = nearest(added, rec.event.x)
                        if other is not None and other < pair:
                            pair = other
                    else:
                        work["new_distances"] += len(control.bank)
                        pair = nearest(control.bank, rec.event.x)
                else:
                    work["reused_winners"] += 1
                updated = advance(control, rec.event, pair, self.radius2, self.capacity)
                patches[t] = updated
                work["control_steps"] += 1
                if updated.dest != rec.dest:
                    work["changed_postings"] += 1
                    if rec.dest is not None:
                        leaf = find_leaf(roots[rec.dest], t)
                        self._drop(roots, rec.dest, t, t, work)
                    elif updated.dest is not None:
                        leaf = Node(t, t, leaf_summary(rec.event))
                    if updated.dest is not None:
                        roots[updated.dest] = put(roots.get(updated.dest), leaf)
                control = updated.after
                cursor += 1
            if i < j:
                victims = ticks[i:j]
                deleted.update(victims)
                for k in {old[t].dest for t in victims} - {None}:
                    self._drop(roots, k, victims[0], victims[-1], work)
                cursor = j
        check(set(roots) == {a for a, _ in control.bank}, "root set mismatch")
        work["removed"] = len(deleted)
        work["reused_roots"] = sum(v is self._roots.get(k) for k, v in roots.items())
        # The live-time index is a flat list. Compaction is distinct from causal evaluations.
        new_ticks = [t for t in ticks if t not in deleted]
        for t in deleted:
            del old[t]
        old.update(patches)
        self._ctrl, self._roots, self._ticks = control, roots, new_ticks
        return work

    @staticmethod
    def _drop(roots, k, a, b, work):
        root, visits = cut(roots[k], a, b)
        check(visits <= 1+4*roots[k].bit, "cut accounting")
        work["cuts"] += 1
        work["visits"] += visits
        if root is None:
            del roots[k]
        else:
            roots[k] = root

    def snapshot(self):
        """Inference-only CTT1 bank, ordered by birth, without audit identities."""
        return pack("<4sH", b"TFS1", len(self._roots)) + b"".join(
            pack("<4h", *x) + ct.snapshot(self._roots[i].data) for i, x in self._ctrl.bank)

    def active_bytes(self):
        # Inference plus two uint64 gate fields, capacity and radius.
        return len(self.snapshot()) + 20

    def audit_chunks(self):
        """Canonical encoding of all retained facts and caches. The wall clock
        is environment metadata. Each 'before' is the previous 'after'.
        """
        yield pack("<4sHHI", b"TFA1", self.radius, self.capacity, len(self._ticks))
        prev = Control()
        for t in self._ticks:
            r = self._records[t]
            check(prev == r.before and r.event.tick == t, "inconsistent journal")
            e, c = r.event, r.after
            dist, win = r.nearest_pair if r.nearest_pair is not None else (-1, -1)
            yield pack("<I4hbqiiQQH", t, *e.x, -1 if e.y is None else e.y,
                       dist, win, -1 if r.dest is None else r.dest, c.attempts, c.power, len(c.bank))
            yield b"".join(pack("<I", k) for k, _ in c.bank)
            prev = c
        check(prev == self._ctrl and len(self._ticks) == len(self._records), "inconsistent final control")
        for k in self.births:
            yield from tree_wire(self._roots[k])

    def verify(self, cold, probes):
        """Independent cold caller supplies the expected live events at original times."""
        hot_bytes, cold_bytes = self.snapshot(), cold.snapshot()
        a, b = b"".join(self.audit_chunks()), b"".join(cold.audit_chunks())
        hot, ref = hashlib.sha256(a).digest(), hashlib.sha256(b).digest()
        delta = 0.0
        n = 0
        for x in probes:
            l, r = self.scores(x), cold.scores(x)
            delta = max(delta, max(float(abs(v-w)) for v, w in zip(l, r)))
            check(l == r and self.observe(x) == cold.observe(x), "probe mismatch")
            n += 1
        check(n > 0 and a == b and hot_bytes == cold_bytes and self._ctrl == cold._ctrl,
              "survivor states differ")
        return dict(max_abs_diff=delta, DelSHA=sum((i^j).bit_count() for i, j in zip(hot, ref)),
                    sha256=hot.hex(), serving_sha256=hashlib.sha256(hot_bytes).hexdigest(),
                    audit_bytes=len(a), probes=n)
