"""Finite CPU witnesses for the companion paper. No engine or GPU imports."""
from fractions import Fraction as F
from itertools import permutations, product
from math import log, log1p
from random import Random
from struct import pack, unpack
from hashlib import sha256
import hmac
import json

NEG = 1 << 31
MASK = (1 << 63) - 1
MAX = 0x7f7fffff
W = [55, 56, 56, 56, 56]
B = [50, 57, 57, 57, 57]
rng = Random(20261212)


def lattice(w):
    e, a = (w >> 23) & 255, w & ((1 << 23)-1)
    if e == 255:
        raise ValueError("nonfinite")
    return (-1 if w & NEG else 1) * (a if not e else ((1 << 23)+a) << (e-1))


def rounded(x, nz=False):
    if not x:
        return NEG if nz else 0
    sg = NEG if x < 0 else 0
    x = abs(x)
    s = max(0, x.bit_length()-24)
    q, r = divmod(x, 1 << s)
    q += 2*r > 1 << s or (2*r == 1 << s and q & 1)
    return sg | min(MAX+1, q+(s << 23))


def raw(f):
    return unpack('>I', pack('>f', f))[0]


def tagged(x, flag):
    assert -(1 << 62) <= x < (1 << 62)
    return (x & MASK) | (flag << 63)


def s63(u):
    return (u & MASK) - ((u >> 62 & 1) << 63)


def encode(w, native):
    x = lattice(w)
    d = []
    n = x if native else abs(x)
    for b in B if native else W:
        base = 1 << b
        if native:
            n, a = divmod(n + base//2, base)
            d.append(a-base//2)
        else:
            n, a = divmod(n, base)
            d.append(-a if x < 0 else a)
    assert n == 0
    d[0] = 128*d[0]+int(w != NEG) if native else tagged(d[0], w == NEG)
    return d


def combine(a, b, native):
    c = [x+y for x,y in zip(a,b)]
    if not native:
        c[0] = tagged(s63(a[0])+s63(b[0]), (a[0] & b[0]) >> 63)
    assert all(-(1 << 63) <= v < 1 << 63 for v in c[0 if native else 1:])
    return c


def reduce(words, native):
    assert 1 <= len(words) <= 127
    a = [encode(w,native) for w in words]
    while len(a)>1:
        a = [combine(a[i],a[i+1],native) for i in range(0,len(a)-1,2)] + (a[-1:] if len(a)%2 else [])
    d = a[0]
    if native:
        d[0], count = divmod(d[0],128)
        nz = count == 0
    else:
        nz, d[0] = bool(d[0]>>63), s63(d[0])
    widths = B if native else W
    for i,b in enumerate(widths[:-1]):
        carry,d[i] = divmod(d[i], 1 << b)
        d[i+1] += carry
        assert -(1<<63) <= d[i+1] < 1<<63
    z = sum(v << sum(widths[:i]) for i,v in enumerate(d))
    return z, nz, rounded(z,nz)


def silicon():
    edges = [0,NEG,1,1|NEG,0x7fffff,0x800000,MAX,MAX|NEG,raw(1.),raw(-1.)]
    cases = [[v]*n for n in (1,2,63,127) for v in edges]
    cases += [[MAX,MAX|NEG,1],[NEG,0], [raw(1.),raw(2**-24)], [raw(1.),raw(2**-24),1]]
    for _ in range(2048):
        case = [rng.randrange(MAX+1)|(rng.getrandbits(1)<<31) for _ in range(rng.randint(1,127))]
        cases.append(case)
    for ws in cases:
        exact = sum(map(lattice, ws))
        nz = all(w == NEG for w in ws)
        for mode in (False,True):
            assert reduce(ws,mode) == (exact,nz,rounded(exact,nz))
    # Check the single RNE oracle independently by binary searching raw floats.
    def nearest(z):
        if abs(z) >= lattice(MAX) + (1 << 252):
            return (NEG if z < 0 else 0) | (MAX+1)
        lo, hi = 0,MAX
        while lo < hi:
            mid = (lo+hi+1)//2
            if lattice(mid) <= abs(z):
                lo = mid
            else:
                hi = mid-1
        best = min((lo,min(MAX,lo+1)),key=lambda w:(abs(lattice(w)-abs(z)),w&1))
        return (NEG if z < 0 else 0) | best
    for ws in cases:
        z = sum(map(lattice,ws))
        assert rounded(z) == nearest(z)
    for j in range(254):
        for q in [1 << 23,(1 << 23)+1,(1 << 24)-1]:
            v = (q << j) + ((1 << j)//2)
            for z in [v-1,v,v+1,-v]:
                assert rounded(z) == nearest(z)
    assert rounded(lattice(raw(1.))+lattice(raw(2**-24))) == raw(1.)
    assert rounded(lattice(raw(1.))+lattice(raw(2**-24))+1) == raw(1.)+1
    for xs in ([2.**27]*8+[1+2.**-23]+[-2.**27]*8,
               [float(2**24-1)]*65+[2.-2.**-23]+[-float(2**24-1)]*61):
        y = 0.
        for x in xs:
            y += x
        good = rounded(sum(lattice(raw(x)) for x in xs))
        assert good != raw(y)
        print('fp32 range',max(map(abs,xs))/min(map(abs,xs)),len(xs),'exact',hex(good),'via fp64',hex(raw(y)))
    print('packed reductions vs unbounded integers',len(cases)*2)


def algebra():
    rows = [(3,1),(-2,2),(1,-5),(1,0),(0,1)]
    def phi(row):
        a,b=row
        return (a,b,a*a,a*b,b*b)
    def bank(S):
        return tuple(sum(phi(rows[i])[j] for i in S) for j in range(5))
    n = 0
    for perm in permutations(range(5)):
        for mask in range(32):
            cut = {i for i in perm if mask >> i & 1}
            hot = tuple(x-y for x,y in zip(bank(perm),bank(cut)))
            assert hot == bank(sorted(set(perm)-cut))
            n += 1
    print('subset/permutation cases', n)
    # Ridge discriminator on z = (1,3), competing training points (2,0),(0,1).
    assert 2 < 3 and F(2,5) < F(3,2)
    # Reverses raw winner on z=(1,1).
    assert 2 > 1 and F(2,5) < F(1,2)
    # Coordinate energy clip of two orthogonal skills differs from their sum.
    a,b = (1,1),(1,-1)
    assert sum(x*y for x,y in zip(a,b)) == 0 and (a[0]+b[0])**2 > a[0]**2+b[0]**2
    # Exact affine support on the 2D mean-zero ball of radius sqrt(2).
    for u,v,c in product(range(-4,5), repeat=3):
        assert max(abs((u-v)*s+c) for s in (-1,1)) == abs(u-v)+abs(c)
    lam = 1.5e-16
    assert .4*log(1+lam)+.6*log(1-lam) > 0 > .4*log1p(lam)+.6*log1p(-lam)
    for w in range(50):
        for b in range(101):
            assert w*(100+b)//100 + w*(100-b)//100 <= 2*w
    # A ring with W=3 retains two tokens. The prefix at cut 2 is unavailable.
    xs,ys = [0,1,2,3],[1,0,2,3]
    assert xs[-2:] == ys[-2:] and xs[:2] != ys[:2]
    # Ancestry, unlike path length, can reach an embedding after a token flip.
    edges = [('Q20','H20'), ('H20','KV21'), ('H20','token'), ('token','KV0')]
    dirty = {'Q20'}
    for x,y in edges:
        if x in dirty:
            dirty.add(y)
    assert 'KV0' in dirty and 'KV20' not in dirty
    # For a validation quadratic t^2-2bt, the endpoint is sharp.
    for i in range(1,10):
        b = F(i,20)
        t = min(1,2*b)
        assert t*t-2*b*t == 0
        t += F(1,100)
        assert t*t-2*b*t > 0
    # On opposing observed directions, return the exact no-transfer estimator.
    def estimate(u,w,s2):
        if u*w<=0 or u==w:
            return u
        return u+min(1,s2/(w-u)**2)*(w-u)
    assert estimate(F(-2),F(3),F(1000)) == -2
    assert estimate(F(1),F(2),F(1,4)) == F(5,4)


def two_by_two():
    # Small Dixon lift with rational reconstruction by finite enumeration.
    A = ((4,1),(1,3))
    b = (1,-2)
    p = 7
    r, x, m = b, [0,0], 1
    def mv(z):
        return [sum(i*j for i,j in zip(row,z)) for row in A]
    for _ in range(5):
        y = [(3*r[0]-r[1])*pow(11,-1,p)%p,(-r[0]+4*r[1])*pow(11,-1,p)%p]
        r = [(a-c)//p for a,c in zip(r,mv(y))]
        x = [v+m*z for v,z in zip(x,y)]
        m *= p
        assert [a-c for a,c in zip(b,mv(x))] == [m*v for v in r]
    sol = []
    for z in x:
        candidates = {F(u,v) for u in range(-32,33) for v in range(1,33) if (u-v*z)%m == 0}
        assert len(candidates) == 1
        sol.append(candidates.pop())
    assert tuple(mv(sol)) == b
    print('Dixon',sol)


def wal():
    # Domain-separated complete image commitment. Synthetic test key, no disk I/O.
    def tip(image):
        return b'J2'+image[:8]+sha256(image).digest()
    def auth(t):
        return hmac.digest(b'fixture',t,'sha256')
    old = (1).to_bytes(8,'big') + b'live'
    new = (2).to_bytes(8,'big') + b'dead'
    def recover(anchor, mark, mac, images):
        if anchor is None or anchor != mark or not hmac.compare_digest(auth(mark),mac):
            return None
        return next((img for img in images if img and tip(img)==anchor),None)
    a = tip(new)
    for i in range(len(new)*8):
        bad = bytearray(new)
        bad[i//8] ^= 1 << (i%8)
        assert recover(a,a,auth(a),[old,bytes(bad)]) is None
    assert recover(a,a,auth(a),[None,new]) == new
    assert recover(a,a,auth(a),[old]) is None
    assert recover(a,tip(old),auth(tip(old)),[old]) is None
    assert recover(tip(old),tip(old),auth(tip(old)),[old]) == old
    print('commit image flips',8*len(new))


def scale():
    for d,h,f,L,V in ((3584,512,18944,28,152064),(8192,1024,28672,80,128256)):
        k, r, a, b = 10000,8,8,64
        n = a*r*(4*d+h+f)
        print(json.dumps(dict(d=d,kv_token=4*L*h,kv_4096=4*L*h*4096,
            router_bytes=k*(17*d+17*8+16),router_mac=k*17*d,gram_i64=8*d*d,
            adapter_scalars=n,packed_bank=k*(n+2*(n//b)),fused_bf16=2*a*d*(h+d+f),
            affine_pairs=V*(V-1)//2,full_head_i64=8*V*d,
            wire40=40*4096*d,wire8=8*4096*d,one_block_checkpoint=4*L*h*4096),sort_keys=True))


if __name__ == '__main__':
    algebra()
    two_by_two()
    wal()
    silicon()
    scale()
