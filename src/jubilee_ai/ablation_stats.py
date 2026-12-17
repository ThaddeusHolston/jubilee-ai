"""Pillar 4. Exact lattice inference and strict paired observation contracts."""
from fractions import Fraction as F
from statistics import NormalDist
from itertools import product
from math import comb, isfinite
import numpy as np

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def paired(x, y):
    a, b = np.asarray(x), np.asarray(y)
    need(a.ndim == 1 and a.size > 0 and a.shape == b.shape, 'unpaired observations')
    for v in a,b:
        need(v.dtype.kind in 'biuf' and np.isfinite(v).all(), 'invalid observation')
    return a.astype(float), b.astype(float)

def mcnemar(x, y):
    a,b = paired(x,y)
    need(np.isin(a,[0,1]).all() and np.isin(b,[0,1]).all(), 'not binary')
    w,l = int((a>b).sum()),int((a<b).sum())
    d=w+l
    p=min(F(1), F(2*sum(comb(d,j) for j in range(min(w,l)+1)),1<<d))
    return dict(win=w, loss=l, both=int((a*b).sum()), neither=len(a)-d-int((a*b).sum()),
                p=float(p), rational=str(p))

def _exact_item_fraction(v):
    if isinstance(v, (bool, np.bool_)):
        return F(int(v))
    if isinstance(v, (int, np.integer)):
        return F(int(v))
    if isinstance(v, F):
        return v
    if isinstance(v, (float, np.floating)):
        fv = float(v)
        need(isfinite(fv), 'invalid observation')
        return F.from_float(fv)
    raise ValueError('invalid observation')


def _paired_exact(x, y):
    a_obj, b_obj = np.asarray(x, dtype=object), np.asarray(y, dtype=object)
    need(a_obj.ndim == 1 and a_obj.size > 0 and a_obj.shape == b_obj.shape, 'unpaired observations')
    ax = [_exact_item_fraction(v) for v in a_obj.tolist()]
    bx = [_exact_item_fraction(v) for v in b_obj.tolist()]
    return ax, bx


def bca(x, y, *, seed=42, draws=20000, level=.95):
    a,b=paired(x,y)
    need(len(a)>=2 and type(draws) is int and draws>=100 and 0<level<1, 'invalid BCa')
    delta=a-b
    need(bool(np.all(np.isfinite(delta))), 'nonfinite differences')
    d_min=float(np.min(delta))
    d_max=float(np.max(delta))
    if d_min==d_max:
        need(isfinite(d_min), 'nonfinite constant difference')
        return dict(mean=d_min,lo=d_min,hi=d_min,status='constant: descriptive point only')
    # Normalize to shift/scale-invariant [0, 1] units so positive unit conversions
    # preserve ties, z0, acceleration, and quantile ratios without summation overflow.
    mag_scale=float(np.max(np.abs(delta)))
    need(mag_scale>0.0 and isfinite(mag_scale), 'invalid difference scale')
    d_scaled=delta/mag_scale
    s_min=float(np.min(d_scaled))
    s_span=float(np.max(d_scaled)-s_min)
    need(s_span>0.0 and isfinite(s_span), 'invalid normalized span')
    u_norm=(d_scaled-s_min)/s_span
    mu_u=float(np.mean(u_norm))
    mu=float((s_min+s_span*mu_u)*mag_scale)
    normal=NormalDist()
    rng=np.random.default_rng(seed)
    n=len(u_norm)
    boot=np.empty(draws)
    batch=max(1,500000//n)
    for i in range(0,draws,batch):
        ix=rng.integers(n,size=(min(batch,draws-i),n))
        boot[i:i+len(ix)]=u_norm[ix].mean(1)
    # Scale-relative midrank tie convention in normalized unit-span coordinates.
    ties=np.isclose(boot,mu_u,rtol=1e-12,atol=1e-12)
    prob=(np.sum((boot<mu_u)&~ties)+.5*ties.sum())/draws
    z0=normal.inv_cdf(float(np.clip(prob,.5/draws,1-.5/draws)))
    jack=(u_norm.sum()-u_norm)/(n-1)
    u=jack.mean()-jack
    scale=float(np.linalg.norm(u))
    need(scale>0.0 and isfinite(scale),'unstable jackknife')
    acc=float(np.sum((u/scale)**3)/6.0)
    def transform(t):
        z=normal.inv_cdf(t)+z0
        need(1.0-acc*z>0.0,'BCa pole')
        return normal.cdf(z0+z/(1.0-acc*z))
    probs=[transform((1.0-level)/2.0),transform((1.0+level)/2.0)]
    lo_u,hi_u=np.quantile(boot,probs)
    lo=float((s_min+s_span*float(lo_u))*mag_scale)
    hi=float((s_min+s_span*float(hi_u))*mag_scale)
    need(isfinite(mu) and isfinite(lo) and isfinite(hi) and isfinite(acc) and isfinite(z0), 'nonfinite BCa result')
    return dict(mean=mu,lo=lo,hi=hi,status='BCa',acc=acc,z0=z0)

def adjust(p):
    v=np.asarray(p)
    need(v.dtype.kind in 'iuf' and v.ndim==1 and v.size and ((v>=0)&(v<=1)).all(),'invalid p')
    i=np.argsort(v,kind='stable')
    n=len(i)
    rank=np.arange(1,n+1)
    rev=np.argsort(i)
    holm=np.maximum.accumulate(v[i]*(n-rank+1))
    bh=np.minimum.accumulate((v[i]*n/rank)[::-1])[::-1]
    return np.minimum(1,holm[rev]), np.minimum(1,bh[rev])

def sign_swaps(x,y):
    a,b=_paired_exact(x,y)
    need(len(a)<=20,'exhaustive test limited to twenty pairs')
    dif=[t-u for t,u in zip(a,b)]
    obs=abs(sum(dif,F(0)))
    return sum(abs(sum((s*d for s,d in zip(signs,dif)),F(0)))>=obs
               for signs in product((-1,1),repeat=len(a)))/(1<<len(dif))

def frac(x):
    need(not isinstance(x,(bool,np.bool_)), 'bool parameter')
    return F(str(x))

def conditional_table(q, delta, dmax, alpha='.05'):
    """Yield (d, final lower critical count, exact conditional power)."""
    q,delta,alpha=map(frac,(q,delta,alpha))
    need(0<q<=1 and abs(delta)<=q and 0<alpha<1 and type(dmax)==int and dmax>=0,'bad design')
    p=(1+abs(delta)/q)/2
    den=p.denominator
    a=p.numerator
    # Track the three lower CDFs for null, wins and losses as integer numerators.
    laws=((1,2),(a,den),(den-a,den))
    tails=[0]*3
    masses=[0]*3
    k=-1
    yield 0,k,F(0)
    for d in range(1,dmax+1):
        for i,(s,h) in enumerate(laws):
            tails[i]=h*tails[i]-s*masses[i]
        # Quantile can increase by at most one per extra Bernoulli trial.
        if 2*(tails[0]+comb(d,k+1))*alpha.denominator<=alpha.numerator*(1<<d):
            k+=1
            for i,(s,h) in enumerate(laws):
                masses[i]=comb(d,k)*s**k*(h-s)**(d-k)
                tails[i]+=masses[i]
        elif k>=0:
            for i,(s,h) in enumerate(laws):
                masses[i]=masses[i]*(h-s)*d//(d-k)
        yield d,k,F(tails[1]+tails[2],den**d)

def exact_power(n,q,delta,alpha='.05'):
    """Full rational reference for small N, iid paired sampling."""
    need(type(n)==int and n>=0,'N')
    q=frac(q)
    return sum(comb(n,d)*q**d*(1-q)**(n-d)*p
               for d,k,p in conditional_table(q,delta,n,alpha))

def minimum_n(q, delta, targets=('.8','.9'), alpha='.05', *, limit=None, width=None):
    """Certify first N and first D. Never binary search a sawtoothed power curve."""
    q,delta,alpha=map(frac,(q,delta,alpha))
    goals=list(map(frac,targets))
    need(goals and all(0<t<1 for t in goals) and 0<abs(delta)<=q<=1 and 0<alpha<1,'design')
    limit=limit if limit is not None else int(25*float(q/delta**2))+1000
    width=width if width is not None else min(limit,int(float(q*limit)*1.2)+100)
    need(type(limit)==type(width)==int and 0<width<=limit,'invalid bounds')
    scale=10**15
    a,b=q.numerator,q.denominator
    need(scale*b<2**63 and limit<scale, 'fixed-point overflow')
    bounds=np.zeros((2,width+2),dtype=np.int64)
    bounds[1,-1]=scale
    out={str(t):dict() for t in goals}
    for d,k,p in conditional_table(q,delta,width,alpha):
        bounds[:,d]=int(scale*p)
        for t in goals:
            if p>=t and 'D_min' not in out[str(t)]:
                out[str(t)].update(D_min=d,conditional=float(p))
    for n in range(1,limit+1):
        bounds[:,:-1]=((b-a)*bounds[:,:-1]+a*bounds[:,1:])//b
        lower=int(bounds[0,0])
        upper=min(scale,int(bounds[1,0])+n+1)
        for t in goals:
            rec=out[str(t)]
            if 'N_min' in rec:
                continue
            threshold=t.numerator*scale
            if lower*t.denominator>=threshold:
                rec.update(N_min=n,low=lower/scale,high=upper/scale)
            elif upper*t.denominator>=threshold:
                if n<=1000:
                    ref=exact_power(n,q,delta,alpha)
                    if ref>=t:
                        rec.update(N_min=n,low=float(ref),high=float(ref))
                else:
                    raise ArithmeticError('indeterminate bound: increase width or precision')
        if all('N_min' in r and 'D_min' in r for r in out.values()):
            return out
    raise ArithmeticError('insufficient planning range')

def verify_record(r, z, mask, truth, hits, *, caps):
    """Contract for acquisition/final cubes indexed by seed/task/item."""
    fields={'name','seed','protocol','tasks','train','test','ops','unique_ops','flops',
            'bytes','parts','edits','blocks','replay','acc','bwt','extra','tag'}
    need(set(r)==fields and type(r['extra']) is dict,'record fields')
    need(r['tag']==('[UNMEASURED - ABSTAIN]' if r['extra'].get('backend')=='cuda' else '[EMPIRICAL CPU]'),'tag')
    need(all(type(r[k])==int and r[k]>0 for k in ['tasks','seed','train','test','bytes','flops']),'counts')
    need(all(type(r[k])==str and r[k] for k in ['protocol','name']),'keys')
    t,n=r['tasks'],r['test']
    need(t==15 and z.shape==(2,t,n,4) and z.dtype==np.float32 and np.isfinite(z).all(),'stored logits')
    need(truth.shape==(t,n) and truth.dtype==np.uint8 and truth.max()<4,'labels')
    need(mask.shape==(2,t,n) and mask.dtype==np.uint16 and (mask<1<<t).all(),'mask')
    need(all((mask[0,j]<1<<(j+1)).all() for j in range(t)),'future activation')
    need(hits.dtype==np.bool_ and hits.shape==mask.shape and np.array_equal(hits,z.argmax(-1)==truth),'hits')
    for k in ['ops','parts','blocks','replay']:
        need(type(r[k])==dict and r[k] and all(type(v)==int and v>=0 and isinstance(key,str)
             for key,v in r[k].items()),'bad ledger')
    need(r['unique_ops']==sorted(r['ops']) and sum(r['ops'].values())==r['flops']<=caps[1]
         and sum(r['parts'].values())==r['bytes']<=caps[0],'budget')
    need(len(r['edits'])==t and all(e['task']==j and type(e['replayed'])==int and e['replayed']>=0
         and e['action'] and len(e['sha256'])==64 for j,e in enumerate(r['edits'])),'edits')
    need(sum(int(size)*count for size,count in r['replay'].items())==sum(e['replayed'] for e in r['edits']),'replay')
    need(sum(int(size)*count for size,count in r['blocks'].items())==2*t*n*4,'blocks')
    need(abs(r['acc']-100*hits[1].mean())<1e-10 and
         abs(r['bwt']-100*(hits[1,:-1].mean()-hits[0,:-1].mean()))<1e-10,'scores')
    return True

def verify_pair(a,b):
    for k in ('seed','protocol','tasks','train','test'):
        need(a[k]==b[k],'unmatched '+k)
    need(a['name']!=b['name'],'self-pair')
    return {k:{'name':r['name'],'bytes':r['bytes'],'flops':r['flops']}
            for k,r in [('candidate',a),('baseline',b)]}
