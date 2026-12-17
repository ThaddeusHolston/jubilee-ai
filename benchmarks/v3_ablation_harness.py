"""Pillar 4 fixed-budget nonlinear stream and matched paired comparisons."""
from pathlib import Path
import hashlib, itertools, json, math
from collections import Counter
import numpy as np
from jubilee_ai.ablation_stats import need, verify_record, verify_pair

HERE=Path(__file__).resolve().parent
SEEDS=(42,101,2026,7777,31415)
T,N,M,D,C=15,384,64,64,4
CAPS=(8_000_000,2_000_000_000)
LR=tuple(.003*10**(i/2) for i in range(5))
RANKS=(4,8,16,32)
BUFFERS=(0,500,5000)
SWEEP=('Bank','EWC','DER')
STABILITY=('Shared','MutableBank','FT','EWC','DER0','DER200','DER1000','DER5000',
           'ER-ACE','O-LoRA','InfLoRA')
ROUTES=('Wald','OwnRoute','Cosine','BM25','Dense')
OUTPUT=('Locked','Unlocked','Cplus')
QUANT=('Dyadic4','Dyadic16','Dyadic64','FP16')
GUARD=('Box','NoBox','RawSum')
ARMS=('Bank',)+STABILITY+('Layer0','Mid')+OUTPUT+ROUTES+QUANT+GUARD
PAIRS=([('Bank',x) for x in STABILITY]+[('Shared','FT'),('MutableBank','FT'),
       ('Locked','Unlocked'),('Locked','Cplus'),('Layer0','Mid'),('Layer0','Bank'),
       ('Bank','OwnRoute')]+[('Wald',x) for x in ROUTES[1:]]+
       [(x,'FP16') for x in QUANT[:-1]]+[('Box','RawSum'),('Box','NoBox')])

def digest(*xs):
    h=hashlib.sha256()
    for x in xs:
        a=np.ascontiguousarray(x)
        h.update(str((a.shape,a.dtype.str)).encode())
        h.update(a.tobytes())
    return h.hexdigest()

def stream(seed):
    """Correlated multisensor observations of noisy warped closed curves."""
    rng=np.random.default_rng(seed)
    x=[]; y=[]
    phase=np.linspace(0,2*np.pi,40,endpoint=False)[None,:]
    marker=rng.standard_normal((T,16))
    for j in range(T):
        n=N+M
        latent=rng.integers(3,size=n)
        labels=rng.permutation(np.delete(np.arange(C),j%C))[latent]
        u=phase+rng.normal(0,.16,(n,1))+.18*np.sin(2*phase+j)
        f=latent[:,None]+1
        v=np.sin(u*f)+.45*np.cos((f+1)*u+.2*j)
        v*=rng.lognormal(0,.23,(n,1))
        v+=rng.normal(0,.46,v.shape)+.24*rng.normal(size=(n,1))
        # Drift plus correlated missing channel segments and a separate fine sensor.
        for block in range(5):
            v[rng.random(n)<.12,8*block:8*(block+1)]=0
        coarse=.56*marker[j]+rng.normal(0,.96,(n,16))
        fine=np.eye(4)[latent]*2.5+rng.normal(0,.35,(n,4))
        fine=np.c_[fine,fine[:,::-1]]
        x.append(np.c_[v,coarse,fine]); y.append(labels)
    return np.array(x,np.float32),np.array(y,np.uint8)

def validate_stream(x,y):
    need(x.shape==(T,N+M,D) and x.dtype==np.float32 and np.isfinite(x).all(),'stream X')
    need(y.shape==(T,N+M) and y.dtype==np.uint8 and y.max()<C,'stream Y')
    for j in range(T):
        need(set(y[j,:N])==set(y[j,N:]) and len(set(y[j,:N]))==3,'three labels per task')

class Meter:
    """Canonical arithmetic ledger. A multiply and accumulate counts as two."""
    def __init__(self):
        self.ops=Counter()
    def add(self,key,n):
        self.ops[key]+=int(n)
    def mm(self,x,w,name='linear'):
        self.add(name,2*len(x)*w.shape[0]*w.shape[1])
        return x@w
    def feature(self,x,w):
        self.add('tanh',len(x)*w.shape[1])
        return np.tanh(self.mm(x,w,'trunk'))

def edit(task,action,replay,*state):
    return dict(task=task,action=action,replayed=int(replay),sha256=digest(*state))

def finish(name,seed,protocol,y,z,mask,edits,ops,parts,replay,extra):
    z=np.asarray(z,np.float32)
    truth=y[:,N:]
    hits=z.argmax(-1)==truth
    r=dict(name=name,tag='[EMPIRICAL CPU]',seed=seed,protocol=protocol,tasks=T,train=N,test=M,
           ops=dict(ops),unique_ops=sorted(ops),flops=sum(ops.values()),bytes=sum(parts.values()),
           parts=parts,edits=edits,blocks={str(C):2*T*M},replay=dict(replay),
           acc=100*float(hits[1].mean()),bwt=100*float(hits[1,:-1].mean()-hits[0,:-1].mean()),
           extra=extra)
    verify_record(r,z,mask,truth,hits,caps=CAPS)
    return r,z,mask,hits

def zeros():
    return np.empty((2,T,M,C),np.float32),np.zeros((2,T,M),np.uint16)

def initialization(seed,r):
    a=np.random.default_rng(seed+100).normal(0,.125,(D,32))
    a[56:]=0
    return np.ascontiguousarray(a[:,:r])

def ortho(p,x,o):
    if p.shape[1]==0:
        return x
    o.add('project_sub',x.size)
    return x-o.mm(p,o.mm(p.T,x,'basis_dot'),'basis_reconstruct')

def train(seed,x,y,mode,lr=.03,rank=16,capacity=0,*,name=None):
    """Six steps/domain. A and B are the two factors of a nonlinear bottleneck."""
    o=Meter(); protocol=digest(x,y)
    bank=mode in ('Bank','MutableBank','Layer0','Mid')
    growing=mode in ('Layer0','Mid')
    mutable=mode in ('MutableBank','FT','EWC','DER','ER-ACE','O-LoRA')
    stacked=mode in ('O-LoRA','InfLoRA')
    der=mode=='DER'
    r=rank
    A=initialization(seed,r)
    B=np.zeros((r+4*growing,C))
    if growing:
        shape=(64 if mode=='Layer0' else rank,4)
        grow=np.random.default_rng(seed+321).normal(0,.32,shape)
    eye=np.eye(C)
    z,mask=zeros()
    edits=[]; hist=Counter()
    heads=[]; factors=[]; directions=np.empty((D,0))
    if mode=='EWC':
        fa=np.zeros_like(A); fb=np.zeros_like(B)
    memory=np.empty((0,D),np.float32); labels=np.empty(0,np.uint8)
    scores=np.empty((0,C),np.float32); priority=np.empty(0,np.uint64)
    def feats(v,a):
        h=o.feature(v,a)
        if growing:
            g=o.feature(v if mode=='Layer0' else h,grow)
            return np.c_[h,g]
        return h
    def stack(v):
        values=[o.mm(feats(v,a),b) for a,b in zip(factors,heads)]
        if values:
            o.add('sum_heads',(len(values)-1)*len(v)*C)
            return np.sum(values,axis=0)
        return 0
    def evaluate(phase,j):
        if stacked:
            out=stack(x[j,N:])
            active=(1<<len(heads))-1
        else:
            out=o.mm(feats(x[j,N:],A),heads[j] if bank else B)
            active=1<<j if bank else 1
        # Exactly representable grid for all model arms.
        o.add('grid_encode_decode',out.size*2)
        z[phase,j]=np.rint(out*4096.)/4096.
        mask[phase,j]=active
    for j in range(T):
        rng=np.random.default_rng(seed+1000+j)
        if bank or stacked:
            B=np.zeros_like(B)
        if mode=='EWC':
            prev_a=A.copy(); prev_b=B.copy()
            task_a=np.zeros_like(A); task_b=np.zeros_like(B)
        if mode=='O-LoRA':
            A=initialization(seed+31*j,r)
            prev=np.concatenate(factors,axis=1) if j else directions
        if mode=='InfLoRA':
            # Fixed projected directions by deflated block power iteration.
            X=x[j,:N].astype(float)
            A=ortho(directions,initialization(seed+31*j,r),o)
            for _ in range(2):
                A=ortho(directions,o.mm(X.T,o.mm(X,A,'power'),'power'),o)
                o.add('direction_norm',3*A.size+2*r)
                A/=np.sqrt(np.sum(A*A,axis=0)+1e-12)
        allowed=np.unique(y[j,:N])
        count=0
        for start in range(0,N,64):
            v=x[j,start:start+64]; targets=y[j,start:start+64]
            m=min(len(memory),64)
            if m:
                ix=rng.choice(len(memory),m,replace=False)
                v=np.r_[v,memory[ix]]
                targets=np.r_[targets,labels[ix]]
            count+=m; hist[str(m)]+=1
            h=feats(v,A)
            raw=o.mm(h,B)
            if stacked and j:
                raw+=stack(v)
                o.add('sum_heads',raw.size)
            logits=raw.copy()
            if mode=='ER-ACE':
                logits[:64,np.setdiff1d(np.arange(C),allowed)]=-np.inf
            prob=np.exp(logits-logits.max(1,keepdims=True))
            grad=(prob/prob.sum(1,keepdims=True)-eye[targets])/64
            o.add('softmax_loss_gradient',6*raw.size)
            if m and der:
                grad[64:]+=(raw[64:]-scores[ix])*(.2/64)
                o.add('dark_replay',3*m*C)
            gb=o.mm(h.T,grad,'grad_B')
            if mutable:
                gh=o.mm(grad,B.T,'backprop')*(1-h*h)
                o.add('tanh_vjp',3*h.size)
                ga=o.mm(v.T,gh,'grad_A')
                if mode=='EWC':
                    task_a+=ga*ga; task_b+=gb*gb
                    ga+=80*fa*(A-prev_a); gb+=80*fb*(B-prev_b)
                    o.add('ewc_fisher_and_penalty',6*(A.size+B.size))
                if mode=='O-LoRA' and j:
                    ga+=.2*o.mm(prev,o.mm(prev.T,A,'old_dot'),'old_reconstruct')
                    o.add('orth_penalty',2*A.size)
                A-=lr*ga
                o.add('sgd_A',2*A.size)
            B-=lr*gb
            o.add('sgd_B',2*B.size)
        if mode=='EWC':
            fa+=task_a/6; fb+=task_b/6
            o.add('fisher_merge',2*(A.size+B.size))
        if bank or stacked:
            heads.append(B.copy())
        if stacked:
            factors.append(A.copy())
            if mode=='InfLoRA':
                directions=np.c_[directions,A[:,0]]
        if capacity:
            # Highest immutable iid integer keys form a uniform reservoir.
            keys=np.r_[priority,np.random.default_rng(seed+2000+j).bit_generator.random_raw(N)]
            keep=np.argsort(keys,kind='stable')[-capacity:]
            priority=keys[keep]
            memory=np.concatenate((memory,x[j,:N]))[keep]
            labels=np.r_[labels,y[j,:N]][keep]
            if der:
                stored=o.mm(feats(x[j,:N],A),B).astype(np.float32)
                scores=np.concatenate((scores,stored))[keep]
        evaluate(0,j)
        edits.append(edit(j,'append' if bank or stacked else 'update',count,A,B,priority))
    for j in range(T):
        evaluate(1,j)
    parts=dict(trunk=sum(a.nbytes for a in factors) if stacked else A.nbytes,
               readouts=sum(b.nbytes for b in heads) if heads else B.nbytes,
               replay=memory.nbytes+labels.nbytes+priority.nbytes+scores.nbytes)
    if mode=='EWC':
        parts['fisher']=fa.nbytes+fb.nbytes
    if growing:
        parts['growth']=grow.nbytes
    if mode=='InfLoRA':
        parts['basis']=directions.nbytes
    changed=int(np.any(z[0,:-1]!=z[1,:-1],-1).sum())
    if mode in ('Bank','Mid','Layer0'):
        need(changed==0,'immutable path drift')
    result=finish(name or mode,seed,protocol,y,z,mask,edits,o.ops,parts,hist,
                  dict(lr=lr,rank=r,capacity=capacity,occupancy=len(memory),changed=changed))
    return result,(A,heads)

def run_arm(seed,x,y,name):
    if name.startswith('DER'):
        return train(seed,x,y,'DER',capacity=int(name[3:]),name=name)[0]
    return train(seed,x,y,name,capacity=1000 if name=='ER-ACE' else 0)[0]

def exact_gate_check(y,grid):
    from jubilee_ai.data_plane import ExactCompositionalBank,ExactCompositionalSkill
    from jubilee_ai.router import SkillLane
    bank=ExactCompositionalBank(C,quantum_bits=12)
    for j in range(T):
        sk=ExactCompositionalSkill(str(j),SkillLane.CONTENT,
              lambda q,j=j:np.rint(grid[1,j,q[1]]*4096).astype(np.int64),lambda q,j=j:q[0]==j)
        need(bank.enroll(sk),'enroll')
    for j,i in itertools.product(range(T),range(M)):
        v,active,_=bank.compose_z((j,i))
        need(active==(str(j),) and np.array_equal(v/4096,grid[1,j,i]),'bank parity')
    need(bank.hot_excise('3') and not bank.compose_z((3,0))[1],'excision')
    for j in range(T):
        if j!=3:
            need(np.array_equal(bank.compose_z((j,0))[0]/4096,grid[1,j,0]),'cross blast')

def check_box():
    from jubilee_ai.data_plane import gesb_z_compose_frame_coords
    # Each component within 2^31-1. Summed E below limit, positive box over it.
    a=np.full(4,600000000.)
    try:
        gesb_z_compose_frame_coords([a,a,-a],np.zeros(4,np.int64),1,quantum_bits=0,
                                   max_int_coord=1000000000)
    except ValueError as e:
        need('energy' in str(e).lower() and 12*600000000**2<2**62<16*600000000**2,str(e))
        return str(e)
    raise RuntimeError('box overflow accepted')

def derived(seed,x,y,base,state,name):
    from jubilee_ai.data_plane import (compute_lemma_c_plus_cert,quantize_dyadic_int8,
                                      gesb_z_compose_frame_coords)
    from jubilee_ai.lemma_cpp import apply_lemma_cpp_batch
    r,old,orig_mask,_=base
    A,heads=state
    o=Meter(); o.ops.update(r['ops'])
    parts=r['parts'].copy()
    z,mask=zeros()
    mask[:]=orig_mask
    extra={}; edits=[]
    aux={}
    if name in OUTPUT:
        drift=[]; bounds=[]; support=[]
        for j in range(T):
            idx=[int(k) for k in np.unique(y[j,:N])]
            support.append(sum(1<<k for k in idx))
            # Decoded affine head over tanh coordinates, norm <= sqrt(rank).
            h=o.feature(x[j,N:],A)
            w=heads[j][:,idx].T.copy()
            if name=='Cplus':
                cert=compute_lemma_c_plus_cert(w,None,np.ones(A.shape[1]),is_full_vocab=False)
                bounds.append(float(cert.w_cert_plus_nats))
                scale=min(1.,1./max(1e-15,bounds[-1]))
                w*=scale
                o.add('Cplus_affine_scale',w.size+1)
                bounds[-1]*=scale
            delta=o.mm(h,w.T)
            ref=np.zeros((M,C),float)
            out,_=apply_lemma_cpp_batch(ref,idx,delta,lock=name=='Locked')
            o.add('support_add',delta.size)
            if name=='Locked':
                # Canonical non-fused logical LSE = subtract, exp, sum, log, add.
                o.add('partition_lock',M*(2*(3*len(idx)+2)+1+len(idx)))
            z[:,j]=out.astype(np.float32)
            drift.extend(np.abs(np.logaddexp.reduce(z[1,j].astype(float),axis=1)-math.log(C)))
            edits.append(edit(j,name,0,w,idx))
        extra.update(max_CE=float(max(drift)),mean_CE=float(np.mean(drift)),support=support,
                     max_bound=max(bounds,default=None))
        aux['support_'+name]=np.asarray(support,np.uint8)
        aux['ce_'+name]=np.asarray(drift).reshape(T,M)
        # Class indices derived from a one-byte support bitset.
        parts['support']=T
    elif name in QUANT:
        # A.T channels each have 64 elements. Probe on both fitted path and spike fixture.
        g=0 if name=='FP16' else int(name[6:])
        def codec(w):
            if not g:
                q=w.astype(np.float16)
                return q.astype(float),q.nbytes
            q=quantize_dyadic_int8(w,channel_axis=0,group_size=g,use_2bit_mantissa=True)
            return q.dequantize_fp64(),q.q_int8.nbytes+q.exp_shift.nbytes+q.mantissa_q2.nbytes
        decoded,parts['trunk']=codec(A.T)
        if g:
            o.add('dyadic_fit_decode',3*A.size+2*A.size//g)
        spike=np.random.default_rng(seed+19).standard_normal((32,64))
        spike[:,0]*=120
        keep=np.ones_like(spike,dtype=bool); keep[:,0]=False
        v,_=codec(spike)
        extra.update(group=g,spike_num=float(np.linalg.norm((v-spike)[keep])),
                     spike_den=float(np.linalg.norm(spike[keep])),
                     matrix_rel=float(np.linalg.norm(decoded-A.T)/np.linalg.norm(A)))
        aux['nonoutlier']=keep
        for j in range(T):
            out=o.mm(o.feature(x[j,N:],decoded.T),heads[j])
            z[:,j]=np.rint(out*4096.)/4096.
            o.add('grid_encode_decode',2*out.size)
            edits.append(edit(j,name,0,decoded,heads[j]))
    elif name in GUARD:
        atten=0
        # Unique skills on the same gate, second residual is a cyclic class shift at half gain.
        for j in range(T):
            u=old[0,j].astype(float)
            v=np.roll(u,1,axis=1)*.5
            o.add('second_residual',v.size)
            a,b=[np.rint(t*4096.).astype(np.int64) for t in (u,v)]
            o.add('quantize_two',u.size*2)
            total=a+b
            e=(a*a+b*b).sum(1)
            norm=(total*total).sum(1)
            shrink=norm>e
            atten+=int(shrink.sum())
            ans=total.astype(float)/4096.
            if name!='RawSum':
                ans[shrink]=total[shrink]*e[shrink,None].astype(float)/(4096.*norm[shrink,None])
                o.add('energy_decode',int((e>0).sum()+2*shrink.sum())*C)
            else:
                o.add('integer_decode',u.size)
            if name=='Box':
                ref,integers,energy=gesb_z_compose_frame_coords([u,v],np.zeros(C,np.int64),1,quantum_bits=12)
                need(np.array_equal(total,integers) and np.array_equal(ref,ans),'GESB parity')
                ans=ref
                o.add('hereditary_box_integer',0)
            z[:,j]=ans
            edits.append(edit(j,name,0,heads[j],a,b))
        # Second activation bitfield in aux, aligned 1:1 with slot mask.
        aux['second_'+name]=mask.copy()
        extra.update(shrink_candidates=atten)
    elif name in ROUTES:
        # Prefix = domain prototype and associated fitted head. Keys never include labels.
        keys=x[:,:N,40:56].astype(float).mean(1)
        o.add('prefix_mean',T*16*(N+1))
        if name=='BM25':
            keys=(keys>0).astype(np.uint8)
        if name=='Dense':
            keys=np.tanh(keys*2)
            o.add('dense_key',2*keys.size)
        parts['prefix']=keys.nbytes
        trials=np.zeros((2,T,M),np.uint8)
        response=np.zeros_like(trials)
        routes=np.full((2,T,M),-1,np.int16)
        # Simulated verifier emits Bernoulli bits under the fixed candidate.
        bits=np.random.default_rng(seed+42).random((T,M,5))
        for j in range(T):
            query=x[j,N:,40:56].astype(float)
            h=o.feature(x[j,N:],A)
            edits.append(edit(j,name,0,keys[j],heads[j]))
            for phase,k in enumerate((j+1,T)):
                db=keys[:k].astype(float)
                if name=='BM25':
                    # Equal-length binary documents, one token per sign and channel.
                    doc=np.c_[db,1-db]
                    word=np.c_[query>0,query<=0].astype(float)
                    df=doc.sum(0)
                    idf=np.log(1+(k-df+.5)/(df+.5))
                    score=o.mm(word*idf,doc.T,'bm25')
                    o.add('idf',db.size+doc.size+6*len(df)+word.size)
                elif name in ('Cosine','Dense'):
                    q=np.tanh(2*query) if name=='Dense' else query
                    if name=='Dense':
                        o.add('dense_query',2*q.size)
                    def unit(v):
                        o.add('normalize',3*v.size+2*len(v))
                        return v/(np.linalg.norm(v,axis=1,keepdims=True)+1e-12)
                    score=o.mm(unit(q),unit(db).T,'cosine')
                else:
                    score=-np.sum((query[:,None,:]-db[None,:,:])**2,axis=-1)
                    o.add('negative_distance',M*k*(3*16+1))
                ids=score.argmax(1)
                if name=='OwnRoute' and k>1:
                    two=np.partition(score,-2)[:,-2:]
                    ids[two[:,1]-two[:,0]<1.0]=-1
                    o.add('margin',M)
                if name=='Wald':
                    answers=bits[j]<np.where(ids[:,None]==j,.8,.2)
                    ll=np.cumsum(np.where(answers,1,-1),axis=1)
                    stop=np.abs(ll)>=2
                    num=np.where(stop.any(1),stop.argmax(1)+1,5)
                    trials[phase,j]=num
                    for i,d in enumerate(num):
                        response[phase,j,i]=sum(int(answers[i,k0])<<k0 for k0 in range(d))
                    ids[ll[np.arange(M),num-1]<2]=-1
                    o.add('wald_integer_test',0)
                routes[phase,j]=ids
                z[phase,j]=0
                for slot in np.unique(ids):
                    if slot<0:
                        continue
                    take=ids==slot
                    v=o.mm(h[take],heads[slot])
                    z[phase,j,take]=np.rint(v*4096.)/4096.
                    o.add('grid_encode_decode',2*v.size)
                mask[phase,j]=np.where(ids<0,0,1<<np.maximum(ids,0))
        aux['route_'+name]=routes
        if name=='Wald':
            aux['trials']=trials; aux['responses']=response
        extra.update(route_acc=100*float(np.mean(routes[1]==np.arange(T)[:,None])),
                     probes=int(trials.sum()),base=int((routes[1]<0).sum()),
                     flips=int((routes[1]!=routes[0]).sum()))
    else:
        raise ValueError(name)
    return finish(name,seed,r['protocol'],y,z,mask,edits,o.ops,parts,r['replay'],extra),aux

def sweep_name(mode,i,rank,buff):
    return f'{mode}.{i}.{rank}.{buff}'

def run_seed(seed,x,y,*,sweep=True):
    validate_stream(x,y)
    base,state=train(seed,x,y,'Bank')
    exact_gate_check(y,base[1])
    records={'Bank':base}
    aux={}
    for name in ARMS[1:]:
        if name in STABILITY+('Layer0','Mid'):
            v=run_arm(seed,x,y,name)
        else:
            v,data=derived(seed,x,y,base,state,name)
            aux.update(data)
        records[name]=v
    need(np.array_equal(records['Box'][1],records['NoBox'][1]),'box-only control')
    need(np.array_equal(records['FT'][1],records['DER0'][1]),'zero-buffer control')
    if sweep:
        for mode,i,rank,buff in itertools.product(SWEEP,range(5),RANKS,BUFFERS):
            name=sweep_name(mode,i,rank,buff)
            records[name]=train(seed,x,y,mode,LR[i],rank,buff,name=name)[0]
            if i==2 and rank==16 and buff==0:
                need(np.array_equal(records[name][1],records[mode if mode!='DER' else 'DER0'][1]),'replicate')
    rows,logits,masks,hits=zip(*records.values())
    arrays=dict(logits=np.stack(logits),masks=np.stack(masks),hits=np.stack(hits),
                truth=y[:,N:],names=np.array(list(records)),**aux)
    return list(rows),arrays

def save_seed(folder,seed,rows,arrays):
    np.savez_compressed(folder/f'items_{seed}.npz',**arrays)
    (folder/f'ledger_{seed}.json').write_text(json.dumps(rows,allow_nan=False,separators=(',',':')),encoding='utf8')

def read_seed(folder,seed,*,sweep=True):
    with (folder/f'ledger_{seed}.json').open(encoding='utf8') as f:
        rows=json.load(f)
    with np.load(folder/f'items_{seed}.npz',allow_pickle=False) as a:
        arrays={key:a[key] for key in a.files}
    names=arrays['names'].tolist()
    expected=list(ARMS)
    if sweep:
        expected.extend(sweep_name(*v) for v in itertools.product(SWEEP,range(5),RANKS,BUFFERS))
    need(names==expected and len(rows)==len(names),'matrix incomplete')
    for i,r in enumerate(rows):
        need(r['name']==names[i] and r['seed']==seed,'pairing')
        verify_record(r,arrays['logits'][i],arrays['masks'][i],arrays['truth'],arrays['hits'][i],caps=CAPS)
    for l,r in PAIRS:
        verify_pair(rows[names.index(l)],rows[names.index(r)])
    return {r['name']:r for r in rows},arrays
