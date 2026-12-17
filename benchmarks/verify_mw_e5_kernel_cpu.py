"""Offline, bitwise V3-A09 verification. Requires NumPy, CPU torch and Jubilee.
No CUDA, network or filesystem writes. 'python -O -B' is intentional.
"""
import argparse
import queue
import sys
import threading
import types
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import torch

B = 256
SEED = 9032026
I = np.int64
MASK = (1 << 48) - 1
TAG = "[EMPIRICAL CPU]"


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def same(a, b, reason):
    if not np.array_equal(a, b):
        raise ArithmeticError(f"{reason}: {np.asarray(a).shape}, {np.asarray(b).shape}")


def oracle_u32(raw):
    """Independent unbounded Kulisch and division-based rounding, no Jubilee calls."""
    out = []
    for col in raw.T.tolist():
        acc = 0
        nz = True
        special = set()
        for w in col:
            nz &= w == 0x80000000
            e, f = (w >> 23) & 255, w & 0x7fffff
            if e == 255:
                special.add(0 if f else (-1 if w >> 31 else 1))
                continue
            v = f if not e else (8388608 + f) * 2**(e - 1)
            acc += -v if w >> 31 else v
        if special:
            out.append(0x7fc00000 if 0 in special or len(special) == 2 else
                       (0xff800000 if -1 in special else 0x7f800000))
            continue
        shift = max(abs(acc).bit_length() - 24, 0)
        unit = 2**shift
        q, r = divmod(abs(acc), unit)
        if 2*r > unit or (2*r == unit and q % 2):
            q += 1
        out.append((int(acc < 0 or nz) << 31) | min(0x7f800000, q + shift*8388608))
    return np.array(out, dtype=np.uint32)


# Minimal eager CPU semantics for the integer Triton subset in the implementation.
# Execute the same function bodies and host orchestration. No IR/PTX compilation.
class Ptr:
    def __init__(self, data, idx=0):
        self.data, self.idx = data.view(-1), idx

    def __add__(self, v):
        return Ptr(self.data, self.idx + v)


def _load(p, mask=None, other=0):
    if mask is None:
        return p.data[p.idx]
    return torch.where(mask, p.data[torch.where(mask, p.idx, 0)], other)


def _store(p, value, mask=None):
    if mask is None:
        p.data[p.idx] = value
    else:
        p.data[p.idx[mask]] = value[mask].to(p.data.dtype)


class Jit:
    def __init__(self, fn):
        self.fn = fn

    def __call__(self, *args):
        return self.fn(*args)

    def __getitem__(self, grid):
        def execute(*args):
            args = [Ptr(x) if isinstance(x, torch.Tensor) else x for x in args]
            for idx in np.ndindex(grid):
                _pid.value = idx
                self.fn(*args)
        return execute


_pid = threading.local()


def cpu_module():
    import importlib.util
    tr = types.ModuleType("triton")
    tl = types.ModuleType("triton.language")
    tr.jit, tr.language = Jit, tl
    tl.constexpr, tl.int64, tl.int32 = int, torch.int64, torch.int32
    tl.static_range, tl.sum, tl.max = range, torch.sum, torch.amax
    tl.program_id = lambda dim: torch.tensor(_pid.value[dim], dtype=torch.int32)
    tl.minimum = lambda a, b: torch.minimum(torch.as_tensor(a), torch.as_tensor(b))
    tl.maximum = lambda a, b: torch.maximum(torch.as_tensor(a), torch.as_tensor(b))
    tl.where = torch.where
    tl.cdiv = lambda a, b: (a+b-1)//b
    tl.load, tl.store = _load, _store
    tl.full = lambda shape, v, dtype: torch.full(shape, v, dtype=dtype)
    tl.arange = lambda a, b: torch.arange(a, b, dtype=torch.int32)
    cand = Path(__file__).with_name("mw_e5_triton_nccl.py")
    path = cand if cand.is_file() else (Path(__file__).resolve().parents[1] / "src" / "jubilee_ai" / "mw_e5_triton_nccl.py")
    spec = importlib.util.spec_from_file_location("_cpu_mwe5", path)
    mod = importlib.util.module_from_spec(spec)
    old = {key: sys.modules.get(key) for key in ("triton", "triton.language")}
    try:
        sys.modules.update({"triton": tr, "triton.language": tl})
        spec.loader.exec_module(mod)
    finally:
        for key, val in old.items():
            if val is None:
                sys.modules.pop(key, None)
            else:
                sys.modules[key] = val
    return mod


M = cpu_module()


def torch_local(x, return_flags=False):
    w = M._check(x, torch.device("cpu"))
    enc = M._encode(w)
    out, _ = M._final(w, enc, 0, w.shape[0])
    return (out.view(torch.float32), enc[3][0]) if return_flags else out.view(torch.float32)


class Fabric:
    """Point-to-point test doubles with ordered channels, finite waits and byte counters."""
    def __init__(self, world):
        self.world = world
        self.mail = {(i, j): queue.Queue() for i in range(world) for j in range(world)}
        self.log = []
        self.head = [None]*world
        self.bar = threading.Barrier(world, timeout=20)

    def endpoint(self, rank):
        def send(t, dst):
            self.log.append((rank, dst, t.numel()*t.element_size()))
            self.mail[rank, dst].put(t.clone())

        def recv(t, src):
            msg = self.mail[src, rank].get(timeout=20)
            require(t.dtype == msg.dtype and t.shape == msg.shape, "P2P shape mismatch")
            t.copy_(msg)

        def gather(bufs, t):
            self.head[rank] = t.clone()
            self.bar.wait()
            for dst, src in zip(bufs, self.head):
                dst.copy_(src)
            self.bar.wait()
        return SimpleNamespace(get_world_size=lambda: self.world, get_rank=lambda: rank,
                               send=send, recv=recv, all_gather=gather)


def mock_operator(fabric, rank, mode, specials=True):
    op = M.DeterministicNCCLAllReduceMWE5(mode, canonical_specials=specials)
    endpoint = fabric.endpoint(rank)
    op._runtime = lambda: (endpoint, torch.device("cpu"))
    return op


def fake_world(raw, world, mode, specials=True, invalid=None):
    fabric = Fabric(world)
    chunks = np.array_split(raw, world)
    def worker(r):
        x = torch.from_numpy(chunks[r].view(np.float32))
        op = mock_operator(fabric, r, mode, specials)
        if r == 0 and invalid == "dtype":
            x = x.double()
        if r == 0 and invalid == "width":
            x = x[:, :-1].contiguous()
        try:
            return op(x, step_id=int(r == 0 and invalid == "step")).numpy().view(np.uint32)
        except ValueError:
            if invalid:
                return None
            raise
    with ThreadPoolExecutor(max_workers=world) as pool:
        out = list(pool.map(worker, range(world), timeout=45))
    require(all(q.empty() for q in fabric.mail.values()), "unconsumed P2P")
    if invalid:
        require(all(v is None for v in out) and not fabric.log, "preflight failed")
    else:
        reference = oracle_u32(raw)
        for v in out:
            same(v, reference, "world bit mismatch")
    return fabric.log


def pieces(w, s):
    e, frac = (w >> 23) & 255, w & 8388607
    neg = w >> 31
    sig = np.where(e == 255, 0, frac | ((e != 0).astype(I) << 23))
    pos = np.maximum(0, e-1)
    right = np.clip(s-pos, 0, 24)
    q = (sig >> right) << np.clip(pos-s, 0, 23)
    u = sig - ((sig >> right) << right)
    meta = (w != 0x80000000).astype(I) | ((u != 0).astype(I) << 1)
    meta |= np.where(e == 255, np.where(frac != 0, 4, 8 << neg), 0)
    return np.where(neg, -q, q), meta, np.where(neg, -u, u), pos


def digits5(x, pos):
    ds = []
    carry = np.zeros_like(x)
    for i in range(5):
        offset = pos - 48*i
        l, r = np.clip(offset, 0, 48), np.clip(-offset, 0, 63)
        z = (((x >> r) & (MASK >> l)) << l) + carry
        carry = (z + (1 << 47)) >> 48
        ds.append(z - (carry << 48))
    return ds


def _round_cpu(top, meta, shift, k, u, pos, multiplicities):
    t, m, s = map(torch.from_numpy, (top, meta, shift))
    failed = M._failed(t, m, s, k).numpy()
    ids = np.unique(np.flatnonzero(failed)//B)
    replay = np.isin(np.arange(top.size)//B, ids)
    center = M._round_pair(t.abs(), t*0, t != t, s, t < 0)
    parts = []
    if ids.size:
        parts = digits5(u[:, replay], pos[:, replay])
        summed = tuple(torch.from_numpy(multiplicities @ d) for d in parts)
        pick = torch.from_numpy(replay)
        norm = M._normal(t[pick], s[pick], summed + (t[pick]*0,))
        center[pick] = M._wide_word(norm)
    out = M._special(center, m).numpy().astype(np.uint32)
    return out, failed, ids, replay, parts


def simulate_triton_mw_e5_cpu(shards, *, counts=None, canonical_specials=False, retain=False):
    if not isinstance(shards, np.ndarray) or shards.dtype != np.float32 or shards.ndim != 2:
        raise TypeError("expected float32 [K,N]")
    rows, n = shards.shape
    freq = np.ones(rows, dtype=I) if counts is None else np.asarray(counts)
    if freq.shape != (rows,) or freq.dtype != I or not (1 <= n and rows and np.all((freq >= 1) & (freq <= 65536))):
        raise ValueError("bad width or multiplicities")
    k = int(freq.sum())
    if not 1 <= k <= 65536:
        raise ValueError("bad K")
    w = shards.view(np.uint32).astype(I)
    e = (w >> 23) & 255
    if not canonical_specials and np.any(e == 255):
        raise ValueError("nonfinite in finite profile")
    maxima = np.maximum.reduceat(np.where(e == 255, 0, e).max(0), np.arange(0,n,B))
    shifts = np.maximum(maxima - 24, 0)
    s = np.repeat(shifts, B)[:n]
    q, flags, u, pos = pieces(w, s)
    top = freq @ q
    meta = np.bitwise_or.reduce(flags, 0)
    out, failed, ids, replay, parts = _round_cpu(top, meta, s, k, u, pos, freq)
    sizes = np.minimum(B, n - np.arange(0,n,B))
    payload = int((1 + 8*sizes + (5 if canonical_specials else 2)*((sizes+7)//8)).sum()
                  + 8 * (((shifts[ids]+49)//48)*sizes[ids]).sum())
    state = None
    if retain:
        state = (np.concatenate([q, *parts], axis=1), flags)
    return SimpleNamespace(words=out, replay_blocks=tuple(ids.tolist()), payload_bytes=payload,
                           failed_lanes=int(failed.sum()), dirty_lanes=int(((meta & 2) != 0).sum()),
                           state=state)

REGIMES = ("uniform", "extreme_cancellation", "subnormal_1.4e-45", "mixed_huge_tiny")
WIDTHS = (1, 7, 41, 127, 255, 256, 257, 513)
KS = (8, 127, 128, 1024, 65536)


def templates(regime, rng):
    a = rng.uniform(-1, 1, (8, 8)).astype(np.float32)
    if regime == REGIMES[1]:
        a[0] = np.float32(1e30)
        a[1] = -a[0]
        a[2:4] = -a[4:6]
        a[6:] *= np.float32(1e-25)
    if regime == REGIMES[2]:
        a = (rng.integers(1, 65, a.shape, dtype=np.uint32) |
             (rng.integers(0, 2, a.shape, dtype=np.uint32) << 31)).view(np.float32)
        a[:, 0] = np.uint32(1).view(np.float32)
    if regime == REGIMES[3]:
        a[:2] *= np.float32(1e38)
        a[2:4] *= np.float32(1e-38)
        a[4] = np.uint32(1).view(np.float32)
        a[5, ::2] = -a[0, ::2]
        a[6, ::2] = -a[1, ::2]
    return a


def schedules(k, rng):
    ids = np.arange(k) % 8
    perms = [rng.permutation(ids) for _ in range(32)]
    return {w: np.array([[np.bincount(a, minlength=8) for a in np.array_split(p, w)]
                         for p in perms], dtype=I) for w in (2,4,8)}


def check_tree(hist, freq, state):
    # Exact run-length folding of equal rows at a leaf shard, then the P2P tree.
    digits, flags = state
    a = hist @ digits
    m = np.bitwise_or.reduce(np.where(hist[..., None] != 0, flags, 0), axis=2)
    while a.shape[1] > 1:
        a = a[:, ::2] + a[:, 1::2]
        m = m[:, ::2] | m[:, 1::2]
    require(np.all(a[:,0] == freq @ digits), "permuted integer tree")
    require(np.all(m[:,0] == np.bitwise_or.reduce(flags, 0)), "permuted OR tree")


def matrix():
    from jubilee_ai.mw_e5 import mw_e5_reduce_np
    rng = np.random.default_rng(SEED)
    tests = words = 0
    for k in KS:
        groups = schedules(k, rng)
        freq = np.bincount(np.arange(k)%8)
        for regime in REGIMES:
            t = templates(regime, rng)
            # Each of the eight distinct columns is compared over all K raw leaves.
            leaves = t[np.arange(k)%8]
            ref = oracle_u32(leaves.view(np.uint32))
            same(ref, mw_e5_reduce_np(leaves).values.view(np.uint32), "Jubilee matrix")
            for n in WIDTHS:
                cols = np.arange(n)%8
                local = simulate_triton_mw_e5_cpu(t[:,cols], counts=freq, retain=True)
                same(local.words, ref[cols], "matrix Kulisch")
                for hist in groups.values():
                    check_tree(hist, freq, local.state)
                    tests += len(hist)
                    words += n*len(hist)
        print(TAG, f"K={k} regimes=4 widths=8 permutations=32 worlds=2/4/8 trees=3072 mismatches=0", flush=True)
    print(TAG, f"factored matrix trees={tests} output_words={words} mismatches=0")


def fixture(k, n, seed=SEED, specials=True):
    rng = np.random.default_rng(seed)
    a = rng.integers(0, 2**32, (k,n), dtype=np.uint32)
    a[((a>>23)&255)==255] = 1
    a[:,0] = 0x80000000
    if n >= 7 and k >= 3:
        a[:,1:7] = 0
        a[:3,1:7] = [[0x7f7fffff,0x7f000000,0x3f800000,0xbf800000,1,0x7f7fffff],
                     [0xff7fffff,0x73000000,0x33800000,0xb3800000,0x80000001,0x7f7fffff],
                     [1,1,0,0,0,0]]
    if specials and n >= 13 and k >= 2:
        a[0,7:13] = [0x7f800000,0xff800000,0x7fc00001,0xff800001,0x7f800000,0xff800000]
        a[-1,11:13] = [0xff800000,0x7f800000]
    return a


def compare(raw, specials, body=False):
    from jubilee_ai.mw_e5 import mw_e5_reduce_np, reduce_words
    a = raw.view(np.float32)
    ref = oracle_u32(raw)
    sim = simulate_triton_mw_e5_cpu(a, canonical_specials=specials)
    same(sim.words, ref, "simulated bits")
    if specials:
        lib = reduce_words(raw.tolist(), lanes=1, canonical_specials=True)
        same(sim.words, lib.words, "Jubilee raw")
    else:
        lib = mw_e5_reduce_np(a)
        same(sim.words, lib.values.view(np.uint32), "Jubilee vector")
    for field in ("payload_bytes","replay_blocks","failed_lanes","dirty_lanes"):
        require(getattr(lib,field) == getattr(sim,field), field)
    if body:
        y, sticky = torch_local(torch.from_numpy(a), True)
        same(y.numpy().view(np.uint32), ref, "kernel body")
        same(np.flatnonzero(sticky.numpy()), sim.replay_blocks, "kernel replay mask")
    return sim


def adversarial():
    from jubilee_ai.mw_e5 import rne
    torch.set_num_threads(1)
    rng = np.random.default_rng(SEED + 1)
    # Force every exponent-window shift, including endpoint reduction at 42/43.
    n = 231*128
    s = np.repeat(np.arange(231,dtype=I),128)
    c = rng.integers(-(2**63 - 2**39), 2**63 - 2**39, n, dtype=I)
    c.reshape(-1,128)[:,:16] = [0,1,-1,2,-2,2**24+1,-2**24-1,2**47-1,
        -(2**47),2**39+1,2**48-1,-2**48,2**63-2**39,-(2**63-2**39),65536,-65536]
    d = rng.integers(-65536,65537,n,dtype=I)
    d[::5] = 0
    d[1::5] = 65536
    d[2::5] = -65536
    got = M._endpoint(*map(torch.from_numpy,(c,s,d))).numpy()
    want = [rne((int(t)<<int(p))+int(r),23) for t,p,r in zip(c,s,d)]
    same(got, want, "short endpoint")
    size = 10001
    vals = rng.integers(-2**63,2**63-1,(5,size),dtype=I)
    vals[:,0] = -(2**63)
    vals[:,1] = 2**63-1
    ds = tuple(torch.from_numpy(y) for y in vals) + (torch.zeros(size,dtype=torch.int64),)
    norm = M._normal(torch.from_numpy(c[:size]),torch.from_numpy(s[:size]),ds)
    result = M._wide_word(norm).numpy()
    same(result, [rne((int(c[j])<<int(s[j])) + sum(int(vals[i,j])<<(48*i) for i in range(5)),23)
                  for j in range(size)], "wide carry extremes")
    print(TAG, f"endpoint shifts=0..230 words={n} wide_normalize={size} mismatches=0")
    for w in WIDTHS:
        compare(fixture(8,w,SEED+w,False),False,True)
        compare(fixture(33,w,SEED+w),True,True)
    for k in KS:
        raw = fixture(k, 13, SEED+k, False)
        compare(raw,False,k<1024)
    compare(np.array([[0x80000000,1,0x007fffff,0x00800000,0x7f7fffff]],dtype=np.uint32),False,True)
    for p in range(231):
        a = np.zeros((8,17),dtype=np.uint32)
        a[0,0] = (p+24)<<23
        e = rng.integers(0, p+25, a.shape, dtype=np.uint32)
        a[:,1:] = ((e<<23)|(rng.integers(0,2**32,a.shape,dtype=np.uint32)&0x807fffff))[:,1:]
        a[-1,1] = 1
        a[0,1] = a[1,1] = 0
        compare(a,False,p in (0,1,46,47,48,94,95,142,143,190,191,230))
    print(TAG, "dense raw checks=253 kernel-body checks=32 all shifts, special words, ties, overflow, masks and bills mismatches=0")
    # Legal extremal finite sums, sextet padding lengths and reserved codes.
    lim = 65536*((1<<24)-1)*(1<<253)
    for width in (1,2,3,4,7,41,256,257):
        z = ([lim,-lim,0,1,-1,2**288,-2**288]*((width+6)//7))[:width]
        a = torch.tensor([[(v>>(48*i))&MASK if i<6 else v>>288 for v in z] for i in range(7)])
        packed = M._pack294((a,torch.ones(width,dtype=torch.uint8)))
        require(len(packed)==(294*width+7)//8,"294-bit size")
        dec, meta = M._unpack294(packed,width)
        require(torch.equal(a,dec) and bool((meta==1).all()),"294-bit extrema")
        expected = sum((1 + v%(2*lim+1)) << (294*j) for j,v in enumerate(z))
        require(bytes(packed.tolist())==expected.to_bytes(len(packed),"little"),"A05 cyclic bytes")
    special_meta = torch.tensor([0,9,17,5,25,1],dtype=torch.uint8)
    sentinels = M._pack294((torch.zeros((7,6),dtype=torch.int64),special_meta))
    codes = [0,2*lim+2,2*lim+3,2*lim+4,2*lim+4,1]
    expected = sum(v<<(294*j) for j,v in enumerate(codes))
    require(bytes(sentinels.tolist())==expected.to_bytes(len(sentinels),"little"),"A05 special bytes")
    d, flags = M._unpack294(sentinels,6)
    require(bool((d==0).all()) and flags.tolist()==[0,9,17,5,5,1],"A05 special round trip")
    print(TAG, "uniform294 A05 cyclic bytes, specials, extrema and padding widths=8 mismatches=0")


def transport():
    torch.set_num_threads(1)
    jobs = 0
    for world in (2,4,8):
        for n in (1,7,41,257,513):
            for mode in ("adaptive","uniform294"):
                raw = fixture(35,n,SEED+n,True)
                log = fake_world(raw,world,mode)
                if mode=="uniform294":
                    expect = (world-1)*(4*n + (294*n+7)//8)
                else:
                    sim = simulate_triton_mw_e5_cpu(raw.view(np.float32), canonical_specials=True)
                    expect = (world-1)*(4*n + sim.payload_bytes + 2*((n+255)//256))
                require(sum(b for _,_,b in log) == expect,"wire/P2P size")
                jobs += 1
        # Staggered blocks: 1 to 5 limbs, clean middle, short flagged tail.
        a = np.zeros((world*2, 5*B+7), dtype=np.uint32)
        for j,s in enumerate((2,48,0,96,144,230)):
            a[0,B*j] = (24+s)<<23
            a[-1,B*j+1] = 1
        ref = compare(a,False,True)
        log = fake_world(a,world,"adaptive",False)
        require(sum(b for _,_,b in log)==(world-1)*(ref.payload_bytes+12+4*a.shape[1]),"sparse wire")
        jobs += 1
    raw = fixture(8,41)
    for bad in ("step","width","dtype","nonfinite"):
        fake_world(raw,2,"adaptive",bad!="nonfinite",bad)
    print(TAG, f"CPU P2P worlds=2/4/8 runs={jobs} every rank and payload checked, rejected headers=4 mismatches=0")


def sweep():
    torch.set_num_threads(1)
    blocks = 2000
    n = blocks * B
    for hits in (0,1,200,2000):
        raw = np.zeros((3,n),dtype=np.uint32)
        raw[0,:] = 0x7f000000
        raw[1,:hits*B] = 0x73000000
        raw[2,:hits*B] = 1
        res = simulate_triton_mw_e5_cpu(raw.view(np.float32))
        require(res.replay_blocks == tuple(range(hits)),"sweep mask")
        # Compare both distinct columns independently to both oracles.
        tiny = compare(raw[:,[0,-1]].copy(),False,True)
        same(res.words, np.where(np.arange(n)<hits*B,tiny.words[0],tiny.words[1]),"sweep bits")
        require(res.payload_bytes == blocks*2113 + hits*40*B,"sweep wire bytes")
        print(TAG, f"midpoint={100*hits/blocks:g}% replay={hits}/{blocks} bytes={res.payload_bytes} B/el={res.payload_bytes/n:.8f} mismatches=0")



def full_rows():
    # Nonfactored four-regime stream, fresh independently drawn entries.
    rng = np.random.default_rng(SEED+2)
    trees = 0
    for k in KS:
        a = rng.uniform(-1,1,(k,7)).astype(np.float32)
        a[0,1], a[-1,1] = np.float32(1e30),np.float32(-1e30)
        a[:,2] = rng.choice(np.array([1,0x80000001],dtype=np.uint32),k).view(np.float32)
        a[::2,3] *= np.float32(1e38)
        a[1::2,3] *= np.float32(1e-38)
        a[:,4] = np.finfo(np.float32).max
        a[:,5] = -a[:,4]
        a[:,6] = -0.
        expected = compare(a.view(np.uint32),False)
        sim = simulate_triton_mw_e5_cpu(a, retain=True)
        same(sim.words, expected.words, "raw results")
        z, m = sim.state
        root_z = z.sum(axis=0)
        root_m = np.bitwise_or.reduce(m,axis=0)
        for _ in range(32):
            order = rng.permutation(k)
            zz, mm = z[order], m[order]
            for world in (2,4,8):
                starts = np.cumsum([0]+[len(v) for v in np.array_split(order,world)[:-1]])
                ranks = np.add.reduceat(zz,starts,axis=0)
                masks = np.bitwise_or.reduceat(mm,starts,axis=0)
                while len(ranks)>1:
                    ranks = ranks[::2] + ranks[1::2]
                    masks = masks[::2] | masks[1::2]
                same(ranks[0],root_z,"uncompressed integer tree")
                same(masks[0],root_m,"uncompressed metadata tree")
                trees += 1
    print(TAG, f"uncompressed K=8/127/128/1024/65536 width=7 permutations=32 trees={trees} mismatches=0")


def benchmark():
    import run_mw_e5_nccl_modal as b
    torch.set_num_threads(1)
    count = 0
    for w in (2,4):
        for mode in ("adaptive","uniform294"):
            for pattern in ("uniform","midpoint","cancellation","specials"):
                opts = b.parser().parse_args(["--dry-run","--mode",mode,"--world",str(w),
                        "--pattern",pattern,"--width","257","--iters","1"])
                config = {name:getattr(opts,name) for name in b.KEYS}
                record = b.dispatch(config)
                require(record["mismatches"]==0 and record["offline_mock"],"dry run schema")
                count += 1
    rejected = 0
    r = record["ranks"][0]
    for fun in (lambda:b.validate(dict(config,k=0)),lambda:b.validate(dict(config,world=True)),
                lambda:b.validate(dict(config,width=0)),lambda:b.validate(dict(config,extra=1)),
                lambda:b.receipt(dict(r,mismatches=1),config,True),lambda:b.receipt(r,config,False),
                lambda:b.summarize("",config,True)):
        try:
            fun()
        except ValueError:
            rejected += 1
    require(rejected==7,"expected schema failures")
    print(TAG, f"Modal offline CLI worlds=2/4 modes=2 patterns=4 mock_runs={count} schema_rejections={rejected} timings=null mismatches=0")

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--suite",choices=("matrix","adversarial","transport","sweep","full_rows","benchmark","all"),default="all")
    args = p.parse_args()
    torch.set_num_threads(1)
    if sys.flags.optimize < 1 or not sys.dont_write_bytecode:
        raise RuntimeError("use -O -B")
    print(TAG, f"seed={SEED} numpy={np.__version__} torch={torch.__version__} suite={args.suite}")
    for f in (matrix,adversarial,transport,sweep,full_rows,benchmark):
        if args.suite in ("all",f.__name__):
            f()
    print(TAG,"PASS")


if __name__ == "__main__":
    main()
