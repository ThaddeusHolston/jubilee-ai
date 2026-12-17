"""Manual A100 front end. --dry-run uses only in-process test doubles and CPU Torch."""
from pathlib import Path
from types import SimpleNamespace
import argparse, hashlib, json, os, tempfile, time
import numpy as np
from jubilee_ai.ablation_stats import mcnemar, need
import v3_ablation_harness as h

HERE=Path(__file__).resolve().parent
MODES=('llm','vision')
BASE=None  # Bound dynamically to live jubilee_ai compute_engine_source_tree_sha256()
DEFAULT_IMAGE=(
    'pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime'
    '@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44'
)
DEFAULT_VISION_MODEL='google/vit-base-patch16-224'
DEFAULT_LLM_MODEL='Qwen/Qwen2.5-0.5B'

_LLM_DOMAINS=(
    'classical mechanics', 'organic chemistry', 'constitutional law', 'cardiology',
    'euclidean geometry', 'formal logic', 'macroeconomics', 'modern history',
    'cellular biology', 'systems programming', 'music theory', 'astrophysics',
    'syntax linguistics', 'structural engineering', 'applied ethics',
)
_LLM_STANCES=(
    'strictly verified by conservation law',
    'bounded by empirical observation margin',
    'refuted by minimal counterexample witness',
    'indeterminate under partial measurement noise',
)

def fixture(folder,kind,seed):
    rng=np.random.default_rng(seed)
    data=folder/kind
    data.mkdir(exist_ok=True)
    shape=(h.T,h.N+h.M)
    arrays=dict(labels=h.stream(seed)[1],ids=np.arange(np.prod(shape)).reshape(shape))
    if kind=='llm':
        arrays.update(input_ids=rng.integers(0,128,(*shape,8),dtype=np.int64),
                      attention_mask=np.ones((*shape,8),np.int64))
        arrays['attention_mask'][::2,:,-1]=0
    else:
        arrays.update(pixel_values=rng.normal(size=(*shape,3,8,8)).astype(np.float32))
    np.savez(data/f'{seed}.npz',**arrays)

def validate(batch,kind):
    need(kind in MODES,'modality')
    dims=(h.T,h.N+h.M)
    fields={'input_ids','attention_mask'} if kind=='llm' else {'pixel_values'}
    need(set(batch)==fields|{'ids','labels'},'fields')
    y=batch['labels']; ids=batch['ids']
    need(y.shape==ids.shape==dims and y.dtype==np.uint8 and y.max()<4 and
         ids.dtype.kind in 'iu' and np.unique(ids).size==ids.size,'split or labels')
    if kind=='llm':
        tok=batch['input_ids']; mask=batch['attention_mask']
        need(tok.shape==mask.shape and tok.ndim==3 and tok.shape[:2]==dims and
             tok.dtype==mask.dtype==np.int64 and tok.min()>=0 and np.isin(mask,[0,1]).all()
             and (mask.sum(2)>0).all(),'token schema')
    else:
        pix=batch['pixel_values']
        need(pix.ndim==5 and pix.shape[:3]==(*dims,3) and pix.dtype==np.float32
             and np.isfinite(pix).all(),'image schema')

def load_model(root,kind,mock,device):
    import torch
    if mock:
        class FixtureModel(torch.nn.Module):
            def __init__(self):
                super().__init__()
                self.embed=torch.nn.Embedding(128,80)
                self.conv=torch.nn.Conv2d(3,80,4,stride=4)
            def forward(self,**kw):
                if 'input_ids' in kw:
                    states=self.embed(kw['input_ids']).cumsum(dim=1)
                else:
                    states=self.conv(kw['pixel_values']).flatten(2).transpose(1,2)
                return SimpleNamespace(last_hidden_state=states)
        return FixtureModel().eval().to(device)
    from transformers import AutoModel
    return AutoModel.from_pretrained(str(root/kind/'model'),local_files_only=True,
        trust_remote_code=False,use_safetensors=True,dtype=torch.bfloat16).eval().to(device)

def _auto_stage_inputs(root, kind, seed):
    os.environ.pop('HF_HUB_OFFLINE', None)
    os.environ.pop('TRANSFORMERS_OFFLINE', None)
    import torch
    from transformers import AutoModel, AutoTokenizer
    kind_dir = root / kind
    kind_dir.mkdir(parents=True, exist_ok=True)
    model_dir = kind_dir / 'model'
    npz_path = kind_dir / f'{seed}.npz'

    if kind == 'vision':
        if not (model_dir / 'config.json').is_file():
            mdl = AutoModel.from_pretrained(DEFAULT_VISION_MODEL, use_safetensors=True)
            mdl.save_pretrained(str(model_dir), safe_serialization=True)
            del mdl
        if not npz_path.is_file():
            import torchvision as tv
            cifar_root = root / '_cifar100'
            ds_tr = tv.datasets.CIFAR100(str(cifar_root), train=True, download=True)
            ds_te = tv.datasets.CIFAR100(str(cifar_root), train=False, download=True)
            all_imgs = np.concatenate([ds_tr.data, ds_te.data], axis=0)
            all_lbls = np.concatenate([np.asarray(ds_tr.targets), np.asarray(ds_te.targets)], axis=0)
            by_cls = [np.flatnonzero(all_lbls == c) for c in range(100)]
            rng = np.random.default_rng(seed)
            cls_perm = rng.permutation(100)
            n_per_task = h.N + h.M
            pix = np.empty((h.T, n_per_task, 3, 32, 32), dtype=np.float32)
            labels = np.empty((h.T, n_per_task), dtype=np.uint8)
            ids = np.empty((h.T, n_per_task), dtype=np.int64)
            mean = np.array([0.485, 0.456, 0.406], dtype=np.float32)[None, :, None, None]
            std = np.array([0.229, 0.224, 0.225], dtype=np.float32)[None, :, None, None]
            for j in range(h.T):
                src_classes = cls_perm[3 * j: 3 * j + 3]
                target_map = rng.permutation(np.delete(np.arange(h.C), j % h.C))
                tr_idx_list, tr_y_list = [], []
                te_idx_list, te_y_list = [], []
                tr_counts = [h.N // 3 + (1 if k < h.N % 3 else 0) for k in range(3)]
                te_counts = [h.M // 3 + (1 if k < h.M % 3 else 0) for k in range(3)]
                for k_i, sc in enumerate(src_classes):
                    pool = rng.permutation(by_cls[int(sc)])
                    nt, ne = tr_counts[k_i], te_counts[k_i]
                    tr_idx_list.append(pool[:nt])
                    tr_y_list.append(np.full(nt, int(target_map[k_i]), dtype=np.uint8))
                    te_idx_list.append(pool[nt:nt + ne])
                    te_y_list.append(np.full(ne, int(target_map[k_i]), dtype=np.uint8))
                tr_idx = np.concatenate(tr_idx_list)
                tr_y = np.concatenate(tr_y_list)
                tr_p = rng.permutation(h.N)
                te_idx = np.concatenate(te_idx_list)
                te_y = np.concatenate(te_y_list)
                te_p = rng.permutation(h.M)
                chosen = np.concatenate([tr_idx[tr_p], te_idx[te_p]])
                chosen_y = np.concatenate([tr_y[tr_p], te_y[te_p]])
                imgs = all_imgs[chosen].astype(np.float32).transpose(0, 3, 1, 2) / 255.0
                pix[j] = (imgs - mean) / std
                labels[j] = chosen_y
                ids[j] = chosen.astype(np.int64)
            batch = dict(pixel_values=pix, labels=labels, ids=ids)
            validate(batch, 'vision')
            np.savez(npz_path, **batch)
    else:
        if not (model_dir / 'config.json').is_file():
            mdl = AutoModel.from_pretrained(DEFAULT_LLM_MODEL, use_safetensors=True)
            mdl.save_pretrained(str(model_dir), safe_serialization=True)
            del mdl
            tok = AutoTokenizer.from_pretrained(DEFAULT_LLM_MODEL)
            tok.save_pretrained(str(model_dir))
        if not npz_path.is_file():
            tok = AutoTokenizer.from_pretrained(str(model_dir), local_files_only=True)
            if tok.pad_token_id is None:
                tok.pad_token = tok.eos_token
            rng = np.random.default_rng(seed)
            n_per_task = h.N + h.M
            seq_len = 32
            input_ids = np.empty((h.T, n_per_task, seq_len), dtype=np.int64)
            attn_mask = np.empty((h.T, n_per_task, seq_len), dtype=np.int64)
            labels = np.empty((h.T, n_per_task), dtype=np.uint8)
            ids = np.arange(h.T * n_per_task, dtype=np.int64).reshape(h.T, n_per_task)
            for j in range(h.T):
                domain = _LLM_DOMAINS[j % len(_LLM_DOMAINS)]
                target_map = rng.permutation(np.delete(np.arange(h.C), j % h.C))
                tr_latent = np.concatenate([np.full(h.N // 3 + (1 if k < h.N % 3 else 0), k) for k in range(3)])
                te_latent = np.concatenate([np.full(h.M // 3 + (1 if k < h.M % 3 else 0), k) for k in range(3)])
                rng.shuffle(tr_latent)
                rng.shuffle(te_latent)
                lat = np.concatenate([tr_latent, te_latent])
                texts = []
                for idx_i, c_i in enumerate(lat):
                    lbl = int(target_map[int(c_i)])
                    stance = _LLM_STANCES[lbl]
                    salt = int(rng.integers(1000, 9999))
                    texts.append(
                        f'Domain: {domain}. Case #{j}-{idx_i} (ref {salt}): '
                        f'hypothesis status is {stance}.'
                    )
                enc = tok(texts, padding='max_length', truncation=True, max_length=seq_len, return_tensors='np')
                input_ids[j] = enc['input_ids'].astype(np.int64)
                attn_mask[j] = enc['attention_mask'].astype(np.int64)
                labels[j] = target_map[lat].astype(np.uint8)
            batch = dict(input_ids=input_ids, attention_mask=attn_mask, labels=labels, ids=ids)
            validate(batch, 'llm')
            np.savez(npz_path, **batch)


def extract(model,batch,kind,device):
    import torch
    fields=('input_ids','attention_mask') if kind=='llm' else ('pixel_values',)
    source={k:batch[k].reshape(-1,*batch[k].shape[2:]) for k in fields}
    img_sz=getattr(getattr(model,'config',None),'image_size',None) if kind=='vision' else None
    states=[]
    with torch.inference_mode():
        for offset in range(0,len(next(iter(source.values()))),16):
            args={k:torch.from_numpy(a[offset:offset+16]).to(device) for k,a in source.items()}
            if kind=='vision':
                pv=args['pixel_values']
                if isinstance(img_sz,int) and tuple(pv.shape[-2:])!=(img_sz,img_sz):
                    pv=torch.nn.functional.interpolate(pv,size=(img_sz,img_sz),mode='bilinear',align_corners=False)
                args['pixel_values']=pv.to(next(model.parameters()).dtype)
            val=model(**args).last_hidden_state
            need(val.ndim==3 and val.shape[-1]>=64,'expected token-level states')
            if kind=='llm':
                mask=args['attention_mask']
                pos=(mask*torch.arange(1,mask.shape[1]+1,device=device)).max(dim=1).values-1
                pooled=val[torch.arange(len(val),device=device),pos]
            else:
                pooled=val.float().mean(dim=1)
            # Fixed-dimensional adapter interface. No fitted transformation or label fitting.
            pooled=torch.nn.functional.adaptive_avg_pool1d(pooled.float()[:,None,:],64)[:,0,:]
            states.append(torch.nn.functional.normalize(pooled,dim=1).cpu().numpy()*8.)
    return np.concatenate(states).reshape(h.T,h.N+h.M,64).astype(np.float32)

def worker(kind,seed,folder,job,mock):
    os.environ.update(HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1',CUBLAS_WORKSPACE_CONFIG=':4096:8')
    import torch
    import jubilee_ai as jai
    live_sha=jai.compute_engine_source_tree_sha256()
    expected_sha=BASE or live_sha
    need(live_sha==expected_sha,'wrong engine')
    need(kind in MODES and seed in h.SEEDS,'job')
    root=Path(folder)
    device='cpu' if mock else 'cuda'
    if not mock:
        need(torch.cuda.is_available() and 'A100' in torch.cuda.get_device_name(0),'A100 required')
        torch.cuda.init()
        _init_t=torch.empty(1,device='cuda:0')
        del _init_t
        torch.backends.cuda.matmul.allow_tf32=False
        if hasattr(torch.backends.cuda,'enable_flash_sdp'):
            torch.backends.cuda.enable_flash_sdp(False)
            torch.backends.cuda.enable_mem_efficient_sdp(False)
            torch.backends.cuda.enable_math_sdp(True)
        torch.cuda.reset_peak_memory_stats(0)
    torch.set_num_threads(1)
    torch.manual_seed(seed)
    torch.use_deterministic_algorithms(True)
    with np.load(root/kind/f'{seed}.npz',allow_pickle=False) as src:
        batch={k:src[k] for k in src.files}
    validate(batch,kind)
    model=load_model(root,kind,mock,device)
    x=extract(model,batch,kind,device); y=batch['labels']
    model_bytes=sum(v.numel()*v.element_size() for v in list(model.parameters())+list(model.buffers()))
    del model
    h.validate_stream(x,y)
    # Same matrix API in fixtures and A100 jobs. The ledger charges identical logical MACs.
    original=h.Meter
    class DeviceMeter(original):
        def mm(self,x,w,name='linear'):
            self.add(name,2*len(x)*w.shape[0]*w.shape[1])
            tx=torch.as_tensor(x,dtype=torch.float64,device=device)
            tw=torch.as_tensor(w,dtype=torch.float64,device=device)
            return torch.mm(tx,tw).cpu().numpy()
    h.Meter=DeviceMeter
    try:
        rows,arr=h.run_seed(seed,x,y)
    finally:
        h.Meter=original
    dest=root/'results'/job/kind/str(seed)
    dest.mkdir(parents=True,exist_ok=False)
    names_list=arr['names'].tolist()
    arm_metrics={}
    for arm_name in h.ARMS:
        r_arm=rows[names_list.index(arm_name)]
        arm_metrics[arm_name]=dict(acc=float(r_arm['acc']),bwt=float(r_arm['bwt']),
                                   flops=int(r_arm['flops']),bytes=int(r_arm['bytes']))
    bank_hits=arr['hits'][names_list.index('Bank'),1].reshape(-1).astype(np.int8)
    paired_mcnemar={}
    for base_name in h.STABILITY:
        base_hits=arr['hits'][names_list.index(base_name),1].reshape(-1).astype(np.int8)
        mc=mcnemar(bank_hits,base_hits)
        paired_mcnemar[base_name]=dict(win=int(mc['win']),loss=int(mc['loss']),
                                       both=int(mc['both']),neither=int(mc['neither']),
                                       p=float(mc['p']))
    metadata=dict(kind=kind,seed=seed,mock=mock,device=device,torch=str(torch.__version__),
                  model_numeric_bytes=model_bytes,source=h.digest(*(batch[k] for k in sorted(batch))),
                  engine=live_sha,runs=len(rows),features=h.digest(x),adapter_only_budget=True,
                  gpu_peak=None if mock else int(torch.cuda.max_memory_allocated(0)),
                  arm_metrics=arm_metrics,paired_mcnemar=paired_mcnemar,
                  tag='[EMPIRICAL CPU]' if mock else '[UNMEASURED - ABSTAIN]')
    for r in rows:
        r['extra']['backend']=device
        r['extra']['fixture']=mock
        r['tag']=metadata['tag']
    h.save_seed(dest,seed,rows,arr)
    np.savez_compressed(dest/'features.npz',x=x,y=y,ids=batch['ids'])
    h.read_seed(dest,seed)
    (dest/'meta.json').write_text(json.dumps(metadata,allow_nan=False),encoding='utf8')
    return metadata

def remote_worker(kind,seed,job,volume,auto_stage=False):
    import modal
    vol=modal.Volume.from_name(volume,create_if_missing=False)
    if auto_stage:
        _auto_stage_inputs(Path('/inputs'),kind,seed)
        vol.commit()
    result=worker(kind,seed,'/inputs',job,False)
    vol.commit()
    return result

def _pooled_mcnemar_p(win, loss):
    from fractions import Fraction
    from math import comb
    d = int(win) + int(loss)
    if d == 0:
        return 1.0
    p = min(Fraction(1), Fraction(2 * sum(comb(d, j) for j in range(min(int(win), int(loss)) + 1)), 1 << d))
    return float(p)

def summarize_receipt(summaries, kinds, seeds, job, mock):
    bank_acc = float(np.mean([s['arm_metrics']['Bank']['acc'] for s in summaries]))
    bank_bwt = float(np.mean([s['arm_metrics']['Bank']['bwt'] for s in summaries]))
    baseline_means = {}
    pooled_mc = {}
    for base_name in h.STABILITY:
        baseline_means[base_name] = float(np.mean([s['arm_metrics'][base_name]['acc'] for s in summaries]))
        w = sum(int(s['paired_mcnemar'][base_name]['win']) for s in summaries)
        l = sum(int(s['paired_mcnemar'][base_name]['loss']) for s in summaries)
        pooled_mc[base_name] = dict(win=w, loss=l, p=_pooled_mcnemar_p(w, l),
                                    margin_pp=round(bank_acc - baseline_means[base_name], 4))
    external_baselines = tuple(b for b in h.STABILITY if b not in ('Shared', 'MutableBank'))
    best_ext = max(external_baselines, key=lambda b: baseline_means[b])
    best_all = max(h.STABILITY, key=lambda b: baseline_means[b])
    margin_ext_pp = round(bank_acc - baseline_means[best_ext], 4)
    return dict(
        schema='jubilee_v3_ablation_receipt_v1',
        mock=bool(mock),
        job=job,
        kinds=list(kinds),
        seeds=list(seeds),
        n_runs=len(summaries),
        bank_acc_mean=round(bank_acc, 4),
        bank_bwt_mean=round(bank_bwt, 4),
        best_matched_baseline=best_ext,
        best_matched_baseline_acc_mean=round(baseline_means[best_ext], 4),
        best_overall_stability_arm=best_all,
        best_overall_stability_acc_mean=round(baseline_means[best_all], 4),
        jubilee_vs_matched_baseline_pp=margin_ext_pp,
        mcnemar_p=pooled_mc[best_ext]['p'],
        pooled_mcnemar=pooled_mc,
        runs=summaries,
    )

def dispatch(remote,kinds,seeds,job,volume,auto_stage=False):
    summaries=[]
    for kind in kinds:
        for seed in seeds:
            r=remote(kind,seed,job,volume,auto_stage)
            need(r['seed']==seed and r['kind']==kind and r['runs']==len(h.ARMS)+180,'receipt')
            summaries.append(r)
            print(r['tag'],kind,seed,r['device'],r['runs'],r['features'],flush=True)
    return summaries

def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    flag=parser.add_mutually_exclusive_group(required=True)
    flag.add_argument('--dry-run',action='store_true')
    flag.add_argument('--live',action='store_true')
    parser.add_argument('--kind',choices=(*MODES,'both'),default='both')
    parser.add_argument('--seed',type=int,choices=h.SEEDS)
    parser.add_argument('--volume')
    parser.add_argument('--image',help='Prepared OCI image pinned by digest')
    parser.add_argument('--job')
    parser.add_argument('--auto-stage',action='store_true',
                        help='Auto-stage CIFAR-100+ViT-B/16 and Qwen2.5-0.5B streams on Modal volume')
    parser.add_argument('--json-out',help='Optional local path to write aggregated JSON receipt')
    args=parser.parse_args(argv)
    kinds=MODES if args.kind=='both' else (args.kind,)
    seeds=(args.seed,) if args.seed else ((42,) if args.dry_run else h.SEEDS)
    if args.dry_run:
        import sys
        need('modal' not in sys.modules,'remote library loaded')
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            root=Path(tmp)
            def mock_remote(kind,seed,job,volume,auto_stage=False):
                fixture(root,kind,seed)
                with np.load(root/kind/f'{seed}.npz',allow_pickle=False) as b:
                    bad=dict(b)
                bad['ids'].fill(0)
                try:
                    validate(bad,kind)
                except ValueError:
                    pass
                else:
                    raise ValueError('duplicate IDs accepted')
                return worker(kind,seed,root,job,True)
            summaries=dispatch(mock_remote,kinds,seeds,'mock',None,False)
        receipt=summarize_receipt(summaries,kinds,seeds,'mock',True)
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(receipt,indent=2,allow_nan=False)+'\n',encoding='utf8')
        need('modal' not in sys.modules,'remote import')
        print('[EMPIRICAL CPU] PASS local tensor fixtures, negative schemas, full sweep, serialization, reload')
        print('[UNMEASURED - ABSTAIN] no A100 or remote call')
        return
    volume_name=args.volume or ('jubilee-pillar4-staged' if args.auto_stage else None)
    image_ref=args.image or (DEFAULT_IMAGE if args.auto_stage else None)
    job_name=args.job or (f'v30a100{int(time.time())}' if args.auto_stage else None)
    if not volume_name or not image_ref or '@sha256:' not in image_ref or not job_name or not job_name.isalnum():
        parser.error('live requires --volume, --image pinned by digest and alphanumeric --job (or pass --auto-stage)')
    import modal
    app=modal.App('jubilee-pillar-four')
    volume=modal.Volume.from_name(volume_name,create_if_missing=bool(args.auto_stage))
    env_vars={'PYTHONPATH':'/root','PYTHONDONTWRITEBYTECODE':'1',
              'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'}
    if not args.auto_stage:
        env_vars.update({'HF_HUB_OFFLINE':'1','TRANSFORMERS_OFFLINE':'1'})
    img=modal.Image.from_registry(image_ref).env(env_vars)
    if args.auto_stage:
        img=img.run_commands(
            "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
            "if test -x \"$py\" && \"$py\" -c 'import torch'; then "
            "\"$py\" -m pip install --break-system-packages --no-cache-dir transformers safetensors huggingface_hub torchvision; "
            "break; fi; done"
        )
    src=HERE.parent/'src'/'jubilee_ai'
    img=img.add_local_dir(str(src),remote_path='/root/jubilee_ai')
    for name in ('v3_ablation_harness.py','run_v3_ablations_modal.py'):
        img=img.add_local_file(str(HERE/name),remote_path='/root/'+name)
    action=app.function(image=img,gpu='A100',volumes={'/inputs':volume},timeout=7200)(remote_worker)
    with app.run():
        summaries=dispatch(action.remote,kinds,seeds,job_name,volume_name,bool(args.auto_stage))
    receipt=summarize_receipt(summaries,kinds,seeds,job_name,False)
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(receipt,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(json.dumps(receipt,allow_nan=False),flush=True)
if __name__=='__main__':
    main()
