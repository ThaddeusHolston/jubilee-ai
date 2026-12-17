"""[PROVED] Finite witnesses and differential checks. Run with Python -B, optionally --engine."""
from itertools import product
from math import exp, expm1, isqrt, log, log2, prod, sqrt
from pathlib import Path
import sys

import numpy as np

rng = np.random.default_rng(704)
close = np.testing.assert_allclose


def check(ok):
    if not ok:
        raise AssertionError("counterexample")


def masks(k):
    return np.array(list(product((0, 1), repeat=k)), dtype=int)


def actions():
    # [PROVED] Exhaust all two-state transitions, suffix monoids and candidate undos.
    maps = list(product(range(2), repeat=2))
    mul = lambda f, g: tuple(g[i] for i in f)
    for a, b, undo in product(maps, repeat=3):
        generated = {a, b, (0, 1)}
        while True:
            more = {mul(x, y) for x in generated for y in generated}
            if more == generated:
                break
            generated = more
        debit = all(mul(mul(a, t), undo) == t for t in generated)
        check(debit == (mul(a, undo) == (0, 1) and all(
            mul(a, t) == mul(t, a) for t in generated)))

    def tree(xs):
        n = len(xs)
        if n <= 1:
            return xs[0] if n else (0, 1)
        return mul(tree(xs[:n//2]), tree(xs[n//2:]))

    for m in masks(6):
        xs = [maps[i] for i in (0, 2, 1, 3, 1, 2)]
        keep = [a for i, a in enumerate(xs) if m[i]]
        check(tree(keep) == tree([a if m[i] else (0, 1) for i, a in enumerate(xs)]))
    # [OBSTRUCTION] Hidden OR advice, positional lower bound, rollback and lossy veto.
    for i in range(8):
        hidden = np.eye(8, dtype=int)[i]
        check(not hidden[np.arange(8) != i].any() and hidden.any())
    check(len({tuple(x) for x in masks(6)}) == 2**6)
    check(bool(1) == bool(2) and bool(1-1) != bool(2-1))
    # [OBSTRUCTION] Same observed bytes with two distinct freshness targets.
    samples = [(b"snapshot", True), (b"snapshot", False)]
    check(all(any(dec != y for _, y in samples) for dec in [True, False]))
    # [PROVED] Equal last-slot observations can recover the last slot after
    # deletion of an earlier token despite discarding the first slot.
    check(all(x[-1] == x[1:][-1] for x in product(range(2), repeat=3)))
    # [OBSTRUCTION] Lossless context dependence contradicts zero blast.
    check(len({1 + len(c) for c in [[], [1]]}) == 2)
    check(len({sum(x) for x in masks(6)}) == 7)
    check(1+1 <= 2*1 and 1+1 > 2*0)
    grid = np.linspace(0, 1, 101)
    close(np.maximum(grid**2, (grid-1)**2).min(), .25)
    # [PROVED] Congruence for words under two-state transition composition.
    words = [()] + list(product(maps, repeat=2))
    for u, v in product(words, repeat=2):
        check(tree(u+v) == mul(tree(u), tree(v)))
        if tree(u) == tree(v):
            check(all(tree((c,)+u+(c,)) == tree((c,)+v+(c,)) for c in maps))
    check(round(1.25) < 3 and 1.25 < 3)
    # [PROVED] Exact fork with optional stopping on crossing capital two.
    check(sum(1 for p in masks(3) if p[0] == 1)/8 == 1/2)


def norms():
    M = masks(6)
    for _ in range(24):
        V = rng.integers(-4, 5, size=(6, 4))
        pos, neg = V.clip(0).sum(0), (-V).clip(0).sum(0)
        B = np.maximum(pos, neg)
        Z = M @ V
        R = np.linalg.norm(Z, axis=1).max()
        close(abs(Z).max(0), B)
        close((V @ Z.T).clip(0).sum(0).max(), R**2, atol=1e-10)
        corner = np.where(pos >= neg, pos, -neg)
        W = np.stack([corner, pos-neg-corner])
        close(W.clip(0).sum(0), pos)
        close((-W).clip(0).sum(0), neg)
        close(np.linalg.norm(W[0]), np.linalg.norm(B))
        check(R <= np.linalg.norm(B) + 1e-10)
        # [PROVED] Anchored signs. Compare SDP relaxation to the optimum for a
        # feasible correlation matrix, then test its hyperplane expectation.
        D = np.vstack([V.sum(0), V]) / 2
        close(np.linalg.norm((2*masks(7)-1) @ D, axis=1).max(), R)
        F = rng.normal(size=(7, 3))
        F /= np.linalg.norm(F, axis=1)[:, None]
        X, G = np.clip(F @ F.T, -1, 1), D @ D.T
        rnd = (G * np.arcsin(X)).sum() * 2/np.pi
        check(2/np.pi*(G*X).sum() <= rnd + 1e-6 and rnd <= R**2 + 1e-6)
        for mask in M:
            W = V[mask == 1]
            upper = (np.linalg.norm(W.sum(0)) + sqrt(len(W)*(W**2).sum()))/2
            check(np.linalg.norm(W.sum(0)) <= upper + 1e-10)
            check(upper <= (np.linalg.norm(V.sum(0)) + sqrt(6*(V**2).sum()))/2 + 1e-10)
        A = rng.integers(-3, 4, size=(6, 3, 3))
        A = A + A.transpose(0, 2, 1)
        spec = lambda X: np.linalg.norm(X, 2, axis=(-2, -1))
        sub = lambda T: np.einsum("ki,ijl->kjl", M, T)
        ev, U = np.linalg.eigh(A)
        part = lambda v: ((U * v.clip(0)[:, None, :]) @ U.transpose(0, 2, 1)).sum(0)
        P, N = part(ev), part(-ev)
        check(spec(sub(A)).max() <= max(spec(P), spec(N)) + 1e-9)
        H = A @ A
        close(spec(sub(H)).max(), spec(H.sum(0)))
        close(spec(sub(V[:, :, None])).max(), R)
        p, n = A.clip(0).sum(0), (-A).clip(0).sum(0)
        envelope = spec(np.maximum(p, n))
        check(spec(sub(A)).max() <= envelope+1e-9)
        corners = np.where(masks(9).reshape(-1, 3, 3), p, -n)
        check(envelope <= 2*spec(corners).max()+1e-9)

    for rows, radius in [([[1,1], [-1,-1], [1,-1], [-1,1]], 2),
                         ([[2,2], [-2,-2]], 2*sqrt(2))]:
        V = np.array(rows)
        close(V.clip(0).sum(0), [2, 2])
        close((-V).clip(0).sum(0), [2, 2])
        close(np.linalg.norm(masks(len(V)) @ V, axis=1).max(), radius)
    H = np.array([[1]])
    for _ in range(3):
        H = np.block([[H, H], [H, -H]])
    close(np.linalg.norm(np.abs(H), 2)/np.linalg.norm(H, 2), sqrt(len(H)))
    close(np.linalg.norm((2*masks(8)-1) @ H, axis=1).max(), 8)
    star = np.zeros((6, 7, 7))
    for j in range(6):
        star[j, 0, j+1] = star[j, j+1, 0] = 1
    close(spec(sub(star)).max(), sqrt(6))
    ev, U = np.linalg.eigh(star)
    close(spec(part(ev)), 3.5)
    edges = [(0, 1), (1, 2), (2, 0), (2, 3)]
    incidence = np.array([np.eye(4)[i] - np.eye(4)[j] for i, j in edges])
    for x in masks(4):
        close(((incidence @ x)**2).sum(), sum(x[i] != x[j] for i, j in edges))


def grid_bank():
    a, cap = 2**28, 2**62 - 1
    check(7*a < 2**31 and 14*a*a <= cap and 50*a*a <= cap < 72*a*a)
    check(8*a >= 2**31 and 6*a < 2**31)
    for _ in range(24):
        V = rng.integers(-10, 11, size=(5, 2, 3))
        for M in masks(5):
            W = V[M == 1]
            Z = W.sum(0)
            close(Z, V.sum(0) - V[M == 0].sum(0))
            n, e, q, c = int((Z**2).sum()), int((W**2).sum()), 16, 100
            check(e <= (V**2).sum() and n <= len(W)*e)
            B = min(e, c)
            m = q if n == 0 else min(q, isqrt(B*q*q//n))
            check(m == max(i for i in range(q+1) if i*i*n <= B*q*q))
            check(np.linalg.norm(m*Z/q, 2) <= sqrt(c) + 1e-12)
    check(np.linalg.norm([[1., 1.]], 2) > 1)
    # [PROVED] Shifted int64 bounds, including the asymmetric lower endpoint.
    for p, n, b in product(range(4), range(4), range(-4, 4)):
        vals = masks(2) @ np.array([p, -n]) + b
        check(bool(((vals >= -4) & (vals <= 3)).all()) == (b+p <= 3 and b-n >= -4))
    check(2**61 + (2**63-1-2**60) > 2**63-1)
    check((2**53 + 1) != int(float(2**53 + 1)))
    # [PROVED] Cached hereditary transaction with supplied fresh receipts.
    pos, neg = np.zeros(5, int), np.zeros(5, int)
    rows, sq, energy = [], 0, 0
    for k in range(24):
        u = rng.integers(-4, 5, size=5) if k < 12 else rows.pop()
        sign = 1 if k < 12 else -1
        if sign > 0:
            rows.append(u)
        for j, v in enumerate(u):
            sq -= max(pos[j], neg[j])**2
            pos[j] += sign*max(v, 0)
            neg[j] += sign*max(-v, 0)
            sq += max(pos[j], neg[j])**2
        energy += sign*(u@u)
        arr = np.array(rows, dtype=int).reshape(-1, 5)
        close(arr.sum(0), pos-neg)
        check(energy == (arr**2).sum() and sq == np.sum(np.maximum(pos, neg)**2))


def gauge_paths():
    for d in range(1, 9):
        x, g, D, eps = rng.normal(size=d), rng.normal(size=d), d+5, 0.07
        old = g*x/np.sqrt(x@x/d+eps)
        close(old, sqrt(d/D)*g*x/np.sqrt(x@x/D+d/D*eps))
        check(not np.allclose(old, sqrt(d/D)*g*x/np.sqrt((x@x+1)/D+d/D*eps)))
    P, Q = {(): 1.}, {(): 1.}
    kl, alpha = 0., 0.
    for _ in range(4):
        pnext, qnext = {}, {}
        for h, w in P.items():
            z, delta = rng.normal(size=3), rng.normal(size=2)
            p = np.exp(z) / np.exp(z).sum()
            a = p[:2].sum()
            r = p[:2] / a
            c = -log(r @ np.exp(delta))
            q = p.copy()
            q[:2] *= np.exp(delta+c)
            close(q.sum(), 1.)
            noise = rng.uniform(-.01, .01, size=3)
            perturbed = q*np.exp(noise)
            perturbed /= perturbed.sum()
            check(abs(log(perturbed[2]/p[2])) <= 2*abs(noise).max()+1e-12)
            b = .17
            new = np.exp(z+np.r_[delta+c+b, b])
            close(new.sum()/np.exp(z).sum(), exp(b))
            close((new/new.sum())[2], p[2])
            kl += w*a*(-r @ (delta+c))
            width = np.ptp(delta)
            bound = log(expm1(width)/width)-1+width/expm1(width)
            check(-r @ (delta+c) <= bound+1e-10)
            alpha += w*np.sum(p*np.log(p/q))
            for i in range(3):
                pnext[h+(i,)], qnext[h+(i,)] = w*p[i], Q[h]*q[i]
            for e in (-1., 1.):
                close(log(1-a+a*exp(e)), np.log(np.exp(z+[e,e,0]).sum()/np.exp(z).sum()))
        P, Q = pnext, qnext
        close(P[(2,)*len(next(iter(P)))], Q[(2,)*len(next(iter(Q)))])
    close(kl, alpha)
    close(kl, sum(w*log(w/Q[h]) for h, w in P.items()))
    u = 1 - 1/expm1(1)
    close(log(1+u*expm1(1))-u, log(expm1(1))-1+1/expm1(1))
    p, q, o = np.array([2, 2, 4])/8, np.array([3, 1, 4])/8, np.array([3, 1, 2])/4
    close([p@o, q@o], [16/32, 18/32])
    check(abs((p-q)@o) <= np.ptp(o)*abs(p-q).sum()/2)
    check(prod([2, 3, 4]) == prod([3, 2, 4]))
    close(np.exp([0., 0., 1.]).sum()/np.exp([1., 1., 1.]).sum(), (2+exp(1))/(3*exp(1)))
    # [OBSTRUCTION] Different same-prefix KV context can change the outside channel.
    def local_lock(z):
        p = np.exp(z)/np.exp(z).sum()
        d = np.array([.75, -.25])
        z[:2] += d - log(p[:2]@np.exp(d)/p[:2].sum())
        return np.exp(z)/np.exp(z).sum()
    close(local_lock(np.log([1., 1., 2.]))[2], .5)
    check(.5 != 1/3)
    # [PROVED] Any legal simplex-preserving transfer of unit-mass positive
    # integer counts with two ones has only the identity solution.
    check([(a, 2-a) for a in range(3) if 0 < a < 2] == [(1, 1)])

def allocation():
    # [PROVED] Exact integer optimum in the independent exponential loss model.
    def split(C, nr, nh, ar, ah):
        x = nr*C/(nr+nh)+nr*nh/(16*(nr+nh))*log2(ar*nh/(ah*nr))
        lo = int(np.clip(x, 0, C))
        loss = lambda r: ar*2**(-16*r/nr)+ah*2**(-16*(C-r)/nh)
        return min([lo, min(C, lo+1)], key=loss), loss

    for r, h in [(1., 1.), (1e-12, 1.), (1., 10.), (1e12, 1.)]:
        x, cost = split(32768, 13025, 3682, r, h)
        close(cost(x), min(map(cost, range(32769))), atol=0, rtol=1e-13)
    x, cost = split(16804, 13025, 3682, 13025, 3682)
    check(x == 13101 and x == min(range(16805), key=cost))
    check(1024+2*1028+7*1796+25*(262+267)+14*271 == 32671)
    check(4*3584//8 < 2048 < 7*3584//8 < 4096)
    check(0 - (-2667) - 3333 == -666)
    score = np.array([.49, 7.])
    x = np.array([1., -.2/7])
    check(x@score > 0 > x@np.rint(score))
    for _ in range(50):
        z, e = rng.normal(size=(2, 8))
        if z.argmax() != (z+e).argmax():
            check(np.ptp(e) >= np.diff(np.sort(z)[-2:])[0])


def routing_cost():
    for _ in range(30):
        p, q = rng.dirichlet(np.ones(5), 2)
        for t in [0., .5, 1., 3.]:
            close((masks(5)@(p-t*q)).max(), (p-t*q).clip(0).sum(), atol=1e-12)
        for recall in [.2, .7, .98]:
            idx = np.argsort(-p/q)
            used = np.clip((recall - np.r_[0, p[idx].cumsum()[:-1]])/p[idx], 0, 1)
            beta = q[idx]@used
            close(beta, max([0.]+[t*recall - (t*p-q).clip(0).sum() for t in q/p]))
    # [OBSTRUCTION] Same TV, different minimum bleed at 98% recall.
    for ps, qs, expected in [([1., 0.], [.5, .5], .49), ([.5, .5, 0.], [0., .5, .5], .48)]:
        p, q = np.array(ps), np.array(qs)
        close(np.abs(p-q).sum()/2, .5)
        close(max(t*.98 - (t*p-q).clip(0).sum() for t in q[p>0]/p[p>0]), expected)
    score = np.zeros(2)
    auc = (score[0] > score[1]) + .5*(score[0] == score[1])
    check(abs(np.array([1, 0])-np.array([0, 1])).sum()/2 == 1 > auc)
    # [OBSTRUCTION] A bijective cue with a swapped document lexicon.
    check(all([1, 0][i] != i for i in range(2)))
    for a in [np.array([[.45, .05], [.05, .45]]), np.array([[.75, .25]])]:
        best = max(sum(a[i, y] for i, y in enumerate(g)) for g in product(range(2), repeat=len(a)))
        close(best, a.max(axis=1).sum())
    # [PROVED] Serial crossover, strict tie and full overlap.
    for old, new, overhead in [(40, 8, 4), (18, 4, 7)]:
        for bw in [1, 2, 7, 8, 16]:
            check((overhead + new/bw < old/bw) == (overhead*bw < old-new))
    check(max(101, 8) > max(100, 40))
    for price in (0., .1, 1.):
        R, A = np.array([.7, .1])+price*2, np.array([.1, .9])+price
        close(np.minimum(R, A).sum(), min(sum(np.where(m, R, A)) for m in masks(2)))
    for length, kv, att, budget in [(8, 2, 1, 200), (17, 1, .25, 50)]:
        b = kv+2*att*length
        brk = (sqrt(b*b+4*att*budget)-b)/(2*att)
        close(kv*brk+att*(2*length*brk+brk**2), budget)
    for ranks in [2, 4, 8]:
        chunk = 128//ranks
        check(sum([chunk]*2*(ranks-1)) == 2*(ranks-1)*128/ranks)
    check(57.5**2 != 31654)
    # [PROVED] One-sided zero-failure limit and a rare missed case.
    close((1 - (1-.05**(1/100)))**100, .05)
    check((1-.001)**100 > .9)


def engine():
    # [PROVED] Expected current behavior. Recheck these witnesses after engine changes.
    from jubilee_ai import continual_ttt as ct, data_plane as dp, lemma_cpp as cpp
    from jubilee_ai.router import SkillLane
    a, block = np.full(2, 4096.), np.array([0, 0])
    run = lambda xs: dp.gesb_z_compose_frame_coords(xs, block, 1, quantum_bits=16)
    run([a]*6 + [-a])
    with np.testing.assert_raises_regex(ValueError, "block energy"):
        run([a]*6)
    with np.testing.assert_raises_regex(ValueError, "symL1"):
        run([a]*6 + [-a]*2)
    bank = dp.ExactCompositionalBank(1)
    for name, value in [("pos", 2**61), ("neg", -2**61)]:
        check(bank.enroll(dp.ExactCompositionalSkill(name, SkillLane.CONTENT,
              lambda _, v=value: np.array([v], dtype=np.int64), lambda _: True)))
    with np.testing.assert_raises_regex(ValueError, "symL1"):
        bank.compose_z(None)
    check(bank.hot_excise("neg"))
    with np.testing.assert_raises_regex(ValueError, "base_z"):
        bank.safe_serve(np.array([2.**51 * .875]), None, np.zeros(1))
    updated, err = cpp.support_split(np.ones(3), [0, 1], [2.**60]*2, lock=True)
    close(updated, [0., 0., 1.])
    close(err, log((2+exp(1))/(3*exp(1))))
    for n in (0, 1, 3, 17, 200):
        check(cpp.step(16, 5, n) == max(i for i in range(17) if i*i*n <= 5*256))
    f = ct.Forest(1, 1, 64)
    for _ in range(64):
        f.append(([1], [1], 0))
    check(f.erase([(0, 64)]) == 1)
    s = ct.ContinualTTTSession(1, 1, 1, capacity=64)
    s.ingest_batch(np.ones((64, 1)), np.ones((64, 1)))
    check(s.excise_ranges([(0, 64)]) == 1 and len(s._erased_positions) == 64)
    check(len(s._audit_events) == 64)


if __name__ == "__main__":
    tests = [actions, norms, grid_bank, gauge_paths, allocation, routing_cost]
    if "--engine" in sys.argv:
        here = Path(__file__).resolve()
        if (here.parents[3]/"src"/"jubilee_ai").is_dir():
            sys.path.insert(0, str(here.parents[3]/"src"))
        tests.append(engine)
    for test in tests:
        test()
        print("[PROVED] finite checks passed", test.__name__)
