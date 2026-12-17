"""V3-A06 class-local vision packets. NumPy-only import, frozen image hook on demand."""
from __future__ import annotations
from dataclasses import dataclass
import hashlib
import math
import struct
import numpy as np

D, R, H, P, BLOCK = 768, 128, 96, 48, 8
BUDGET = 32768
MAX_TASK_ROWS = 100
MAX_ROWS = 10000
PREFIX = 104
TRAIN_CAP = 40000                 # scalar operations / example
QUERY_CAP = 60000000              # scalar operations / encoded view including projection
EMPTY = -(1 << 60)
HEADER = struct.Struct("<4sBHH")
MAGIC = b"VC06"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def uid(i):
    require(isinstance(i, (int, np.integer)) and not isinstance(i, (bool, np.bool_))
            and 0 <= i <= 65534, "invalid identifier")
    return int(i)


def matrix(x, width):
    a = np.asarray(x)
    require(a.ndim == 2 and a.shape[1] == width and a.shape[0] > 0
            and a.dtype.kind in "fiu" and np.isfinite(a).all()
            and np.max(np.abs(a.astype(np.float64))) <= 1e8, "invalid feature matrix")
    return np.ascontiguousarray(a, dtype=np.float64)


def compensated(x, width, layer=True, eps=1e-5):
    """[DERIVED-ANALYTIC] For LayerNorm center on old coordinates BEFORE padding."""
    require(type(layer) is bool and type(width) is int and math.isfinite(eps)
            and eps > 0, "bad normalization")
    x = np.asarray(x)
    require(x.ndim == 2 and 0 < x.shape[1] <= width <= 4096, "bad width")
    x = matrix(x, x.shape[1])
    d = x.shape[1]
    z = x - x.mean(axis=1, keepdims=True) if layer else x
    z = np.pad(z, ((0, 0), (0, width - d)))
    rho = d / width
    return z * math.sqrt(rho) / np.sqrt((z*z).mean(axis=1, keepdims=True) + rho*eps)


def fold(x, n):
    a = matrix(x, D)
    k, m = divmod(D, n)
    y = a[:, :n*k].reshape(len(a), k, n).sum(axis=1)
    if m:
        y[:, :m] += a[:, n*k:]
    return y


def encode(x, patch=None):
    # Identical old path for both configurations, including normalization reduction order.
    z = compensated(fold(x, R+H), R+H+P)[:, :R+H]
    if patch is not None:
        p = compensated(fold(patch, P), P, layer=False)
        require(len(z) == len(p), "view count")
        z = np.concatenate((z, p), axis=1)
    return np.clip(np.rint(16*z), -127, 127).astype(np.int8)


def dtype(grow):
    return np.dtype([("task","<u2"), ("label","<u2"), ("group","<u2"),
                     ("gate","u1"), ("bias","<i4"), ("proto","i1",R),
                     ("prec","u1",R//BLOCK), ("fisher","i1",H),
                     ("patch","i1",(P if grow else 0,))], align=False)


def work(rows, grow):
    # [DERIVED-ANALYTIC] Conservative arithmetic ceilings, MAC = two.
    k = P if grow else 0
    return dict(train_per_example=48*(R+H+k)+12*D,
                query_per_view=20000 + rows*(28*(R+k)+4*H+100))


def lock(z, ids, delta):
    """Lemma C++ support partition lock. Outside values copied exactly."""
    z = np.asarray(z, dtype=np.float64)
    a = np.asarray(ids)
    d = np.asarray(delta, dtype=np.float64)
    require(z.ndim == 1 and a.ndim == 1 and a.dtype.kind in "iu" and len(a)
            and len(np.unique(a)) == len(a) and a.min() >= 0 and a.max() < len(z)
            and a.shape == d.shape and np.isfinite(z).all() and np.isfinite(d).all()
            and max(np.max(np.abs(z)),np.max(np.abs(d))) < 1e6, "bad support")
    out = z.copy()
    v = z[a]+d
    out[a] = v + (np.logaddexp.reduce(z[a])-np.logaddexp.reduce(v))
    require(abs(np.logaddexp.reduce(out[a])-np.logaddexp.reduce(z[a])) < 1e-8,
            "lock drift")
    return out


def _features(a, growth):
    require(isinstance(a, np.ndarray) and a.ndim == 2 and a.dtype == np.int8
            and a.shape[1] == R+H+P*growth and len(a) and not np.any(a == -128),
            "invalid code")
    return a


def _prototype(a, slot, gate):
    z = a.astype(np.float64)
    mu = z.mean(0)
    var = z.var(0)
    slot["proto"] = np.rint(mu[:R])
    # Gaussian mean Fisher diagonal with a fixed unit (16^2) shrinkage target.
    variances = var[:R].reshape(-1,BLOCK).mean(1)
    slot["prec"] = np.clip(np.rint(8*256/(128+0.5*variances)),1,16)
    m = mu[R:R+H]
    f = 8*256/(128+0.5*var[R:R+H])
    w = np.clip(np.rint(m*f/4), -127,127)
    slot["fisher"] = w
    slot["bias"] = -int(np.rint(np.dot(m,w)))
    slot["gate"] = gate
    if gate:
        slot["patch"] = np.rint(mu[R+H:])


def _arrays(a, rows, grow):
    q, v = a[:,:R], rows["proto"]
    w = np.repeat(rows["prec"], BLOCK, axis=1)
    if grow:
        q = np.column_stack((q, a[:,R+H:]))
        v = np.column_stack((v, rows["patch"]))
        w = np.column_stack((w, np.repeat(rows["gate"][:,None],P,axis=1)))
    return tuple(np.ascontiguousarray(x, dtype=np.float64) for x in (q,v,w))


def _distance(q, v, w):
    # [DERIVED-ANALYTIC] All intermediates are exact integer-valued binary64.
    return ((q*q) @ w.T - 2*(q @ (v*w).T) + ((v*v)*w).sum(1)).astype(np.int64)


def bnb(q, v, w, scan=False):
    """ExactBnB v4 specialization to a class-dependent diagonal metric."""
    if scan:
        dist = _distance(q,v,w)
        return dist.argmin(1), dist.size
    pre = _distance(q[:,:PREFIX], v[:,:PREFIX], w[:,:PREFIX])
    seed = pre.argmin(1)
    tail = q[:,PREFIX:]-v[seed,PREFIX:]
    upper = pre[np.arange(len(q)),seed]+((tail*tail)*w[seed,PREFIX:]).sum(1)
    live = pre <= upper[:,None]
    count = int(live.sum())
    if count * 8 < live.size:
        i,j = np.nonzero(live)
        dif = q[i,PREFIX:]-v[j,PREFIX:]
        pre[i,j] += ((dif*dif)*w[j,PREFIX:]).sum(1).astype(np.int64)
        pre[~live] = -EMPTY
    else:
        pre += _distance(q[:,PREFIX:],v[:,PREFIX:],w[:,PREFIX:])
        count = live.size
    return pre.argmin(1), count


@dataclass(frozen=True)
class Result:
    labels: np.ndarray
    groups: np.ndarray
    scores: np.ndarray
    classes: np.ndarray
    visited: int

    def locked(self, i):
        inside = np.flatnonzero(self.scores[i] != EMPTY)
        base = np.zeros(len(self.classes))
        return lock(base, inside, self.scores[i,inside].astype(float)/16384)


class Bank:
    """Persistent state is the canonical packet bytes. Repeated labels replace old rows."""
    def __init__(self, growth=False):
        require(type(growth) is bool, "growth flag")
        self._wire = HEADER.pack(MAGIC,int(growth),0,0)

    @property
    def growth(self):
        return bool(self._wire[4])

    @property
    def rows(self):
        return np.frombuffer(self._wire, dtype(self.growth), offset=HEADER.size)

    def wire(self):
        return self._wire

    def digest(self):
        return hashlib.sha256(self._wire).hexdigest()

    def packets(self):
        a = self.rows
        return {int(t): HEADER.size + int(n)*a.itemsize
                for t,n in zip(*np.unique(a["task"],return_counts=True))}

    def _commit(self, a):
        require(len(a) <= MAX_ROWS and len(np.unique(a["label"])) == len(a), "bank size")
        w = work(len(a),self.growth)
        require(w["query_per_view"] <= QUERY_CAP and w["train_per_example"] <= TRAIN_CAP,
                "arithmetic cap")
        for field in ("task","group"):
            counts = np.unique(a[field],return_counts=True)[1]
            require(not len(counts) or (max(counts) <= MAX_TASK_ROWS and
                    HEADER.size+int(max(counts))*a.itemsize <= BUDGET), "packet cap")
        a = a[np.argsort(a["label"])]
        self._wire = HEADER.pack(MAGIC,int(self.growth),len(a),a.itemsize if len(a) else 0)+a.tobytes()

    def enroll(self, task, codes, labels, groups=None, gate=10):
        task = uid(task)
        require(type(gate) is int and 0 <= gate <= 16, "gate")
        a = _features(codes,self.growth)
        y = np.asarray(labels)
        require(y.shape == (len(a),) and y.dtype.kind in "iu" and y.min() >= 0
                and y.max() <= 65534, "labels")
        keys = np.unique(y)
        require(len(keys) <= MAX_TASK_ROWS, "episode width")
        old = self.rows
        own = {int(row["label"]):int(row["group"]) for row in old}
        new = np.zeros(len(keys), dtype(self.growth))
        for k,s in zip(keys,new):
            c = uid(k)
            g = uid(groups[c]) if groups is not None else own.get(c,task)
            require(own.get(c,g) == g, "group change")
            s["task"],s["label"],s["group"] = task,c,g
            _prototype(a[y==c],s,gate if self.growth else 0)
        self._commit(np.concatenate((old[~np.isin(old["label"],keys)],new)))

    def delete(self, labels):
        ids = [uid(i) for i in labels]
        a = self.rows
        self._commit(a[~np.isin(a["label"],ids)])

    def predict(self, codes, scan=False):
        a = _features(codes,self.growth)
        rows = self.rows
        require(type(scan) is bool and len(rows) > 0, "empty bank or scan flag")
        q,v,w = _arrays(a,rows,self.growth)
        winners,visited = bnb(q,v,w,scan)
        group = rows["group"][winners]
        out = np.full((len(a),len(rows)),EMPTY,dtype="<i8")
        for g in np.unique(group):
            i = np.flatnonzero(group == g)
            j = np.flatnonzero(rows["group"] == g)
            dist = _distance(q[i],v[j],w[j])
            h = a[i,R:R+H].astype(np.float64)
            f = rows["fisher"][j].astype(np.float64)
            bonus = 2*(h @ f.T).astype(np.int64) + rows["bias"][j]
            out[np.ix_(i,j)] = -dist + 4*bonus
        # A single support shift cannot change the within-group integer argmax.
        classes = rows["label"]
        return Result(classes[out.argmax(1)], group, out, classes, visited)

    def wald(self, views, p=0.75, alpha=0.05, max_extra=4):
        """First view fixes two candidates. Further independent votes have laws p,1-p."""
        require(.5 < p < 1 and 0 < alpha < .5 and type(max_extra) is int
                and 1 <= max_extra <= 32, "probe settings")
        rows = self.rows
        require(len(rows) > 0, "empty bank")
        it = iter(views)
        first_view = next(it, None)
        require(first_view is not None, "empty views")
        a = _features(first_view, self.growth)
        require(len(a)==1, "one sample")
        q,v,w = _arrays(a,rows,self.growth)
        d = _distance(q,v,w)[0]
        order = np.argsort(d,kind="stable")
        first = int(rows["group"][order[0]])
        others = [int(rows["group"][j]) for j in order if rows["group"][j]!=first]
        if not others:
            return int(self.predict(a).labels[0]),0,"single"
        second = others[0]
        l, bound = 0., math.log((1-alpha)/alpha)
        step = math.log(p/(1-p))
        for n in range(1,max_extra+1):
            x = next(it,None)
            if x is None:
                return None,n-1,"abstain"
            require(len(x)==1,"one probe")
            z = _distance(_arrays(_features(x,self.growth),rows,self.growth)[0],v,w)[0]
            l += step if min(z[rows["group"]==first]) <= min(z[rows["group"]==second]) else -step
            if abs(l) >= bound:
                sub = Bank(self.growth)
                sub._commit(rows[rows["group"]==(first if l > 0 else second)])
                return int(sub.predict(a).labels[0]),n,"crossed"
        return None,max_extra,"abstain"


class FrozenVision:
    """Torchvision ViT or local Hugging Face DINOv2/CLIP vision model. No downloads."""
    def __init__(self, model, kind="vit"):
        require(kind in ("vit","dino","clip"),"backbone")
        self.kind = kind
        self.model = model.eval().requires_grad_(False)
        self._vision = getattr(model, "vision_model", model) if kind == "clip" else self.model
        if kind == "vit":
            self.proj = model.conv_proj
        elif kind == "dino":
            self.proj = model.embeddings.patch_embeddings.projection
        else:
            self.proj = self._vision.embeddings.patch_embedding

    def __call__(self, images):
        import torch
        cache = []
        def patch_hook(module, args, out):
            # Local contrast of patch tokens before the first attention block.
            cache.append(out.float().flatten(2).std(2,correction=0))
        handle = self.proj.register_forward_hook(patch_hook)
        try:
            with torch.no_grad():
                y = self._vision(images)
                if self.kind != "vit":
                    y = y.pooler_output if self.kind == "clip" else y.last_hidden_state[:,0]
                require(len(cache)==1 and y.shape==cache[0].shape and y.shape[1]==D,
                        "requires a 768-wide backbone and identity classifier")
                return y.float().cpu().numpy(),cache[0].cpu().numpy()
        finally:
            handle.remove()

    def crops(self, image, scales=(1.,.95,.9,.85,.8), growth=True):
        import torch.nn.functional as F
        require(image.ndim==4 and image.shape[0]==1,"one BCHW image")
        h,w = image.shape[-2:]
        for s in scales:
            require(.5 <= s <= 1,"scale")
            u,v = int((1-s)*h/2),int((1-s)*w/2)
            x,p = self(F.interpolate(image[:,:,u:h-u,v:w-v],(h,w),mode="bilinear",
                                     align_corners=False))
            yield encode(x,p if growth else None)
