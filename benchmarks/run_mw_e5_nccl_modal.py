"""V3-A09. Defaults to offline simulation. Explicit --live is a future paid GPU run.
The local controller runs without any Modal import on the offline path.
"""
import argparse
import contextlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

IMAGE = ("pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
         "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44")
FILES = ("mw_e5_triton_nccl.py","verify_mw_e5_kernel_cpu.py","run_mw_e5_nccl_modal.py")
KEYS = ("world","mode","k","width","warmup","iters","seed","pattern")
METRICS = ("native_local","fused_local","native_nccl","exact_nccl")
MARK = "A09_RANK_JSON="
ROOT = "/root/a09"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def validate(c):
    check(type(c) is dict and set(c)==set(KEYS), "schema: config")
    for key in ("world","k","width","warmup","iters","seed"):
        check(type(c[key]) is int, "integer field "+key)
    check(c["world"] in (2,4), "Modal profile requires 2 or 4 GPUs")
    check(c["world"] <= c["k"] <= 65536 and 1 <= c["width"] <= 2**31-256, "K/N")
    check(c["k"]*c["width"] <= 16777216, "bounded synthetic benchmark size")
    check(c["mode"] in ("adaptive","uniform294"), "mode")
    check(c["pattern"] in ("uniform","midpoint","specials","cancellation"), "pattern")
    check(c["pattern"]=="uniform" or c["k"]>=3, "pattern needs three leaves")
    check(1 <= c["warmup"] <= 8 and 1 <= c["iters"] <= 32 and 0 <= c["seed"] < 2**32, "run limits")
    return c


def receipt(row, c, mock):
    check(type(row) is dict and set(row)=={"rank","mismatches","samples_ms","device","backend","torch","triton"}, "rank schema")
    check(type(row["rank"]) is int and 0 <= row["rank"] < c["world"], "rank")
    check(type(row["mismatches"]) is int and row["mismatches"] == 0, "nonzero verification errors")
    check(row["backend"] == ("cpu-mock" if mock else "nccl"), "backend")
    check(all(type(row[t]) is str and row[t] for t in ("device","torch","triton")), "device metadata")
    check(mock or "A100" in row["device"], "unexpected GPU model")
    check(type(row["samples_ms"]) is dict and set(row["samples_ms"])==set(METRICS),"timing schema")
    for vals in row["samples_ms"].values():
        check(type(vals) is list and len(vals)==c["iters"],"sample count")
        for v in vals:
            check(v is None if mock else type(v) is float and math.isfinite(v) and v>0,"invalid timing")
    return row


def worker(c, rank, fabric=None):
    import numpy as np
    import torch
    import verify_mw_e5_kernel_cpu as v
    mock = fabric is not None
    if mock:
        device = torch.device("cpu")
        op = v.mock_operator(fabric,rank,c["mode"])
        fused = v.torch_local
        sync = lambda: None
        barrier = fabric.bar.wait
        model, version = "CPU fixture", "emulated"
    else:
        import torch.distributed as dist
        import triton
        try:
            from jubilee_ai.mw_e5_triton_nccl import DeterministicNCCLAllReduceMWE5, fused_mw_e5
        except ImportError:
            from mw_e5_triton_nccl import DeterministicNCCLAllReduceMWE5, fused_mw_e5
        device = torch.device("cuda",rank)
        op = DeterministicNCCLAllReduceMWE5(c["mode"])
        fused = fused_mw_e5
        sync, barrier = torch.cuda.synchronize, dist.barrier
        model, version = torch.cuda.get_device_name(rank), triton.__version__
    k, n = c["k"], c["width"]
    if c["pattern"] == "specials":
        raw = v.fixture(k,n,c["seed"])
    else:
        raw = np.random.default_rng(c["seed"]).uniform(-1,1,(k,n)).astype(np.float32).view(np.uint32)
        if c["pattern"]=="midpoint":
            raw.fill(0)
            raw[0],raw[1],raw[-1] = 0x7f000000,0x73000000,1
        if c["pattern"]=="cancellation":
            raw[0],raw[-1] = 0x7f7fffff,0xff7fffff
    target = torch.from_numpy(v.oracle_u32(raw).view(np.int32)).to(device)
    full = torch.from_numpy(raw.view(np.float32)).to(device)
    local = torch.from_numpy(np.array_split(raw, c["world"])[rank].view(np.float32)).to(device)
    samples = {name:[] for name in METRICS}
    mm = 0
    for j in range(c["warmup"]+c["iters"]):
        for name in METRICS:
            barrier()
            sync()
            t0 = time.perf_counter_ns()
            if name=="native_local":
                y = full.sum(0)
            elif name=="fused_local":
                y = fused(full)
            elif name=="native_nccl":
                y = local.sum(0)
                if mock:
                    fabric.head[rank] = y
                    barrier()
                    y = torch.stack(fabric.head).sum(0)
                    barrier()
                else:
                    dist.all_reduce(y)
            else:
                y = op(local,step_id=j)
            sync()
            elapsed = (time.perf_counter_ns()-t0)/1e6
            if j>=c["warmup"]:
                samples[name].append(None if mock else elapsed)
            if name in ("fused_local","exact_nccl"):
                check(y.dtype==torch.float32 and y.shape==target.shape,"result schema")
                mm += int((y.view(torch.int32)!=target).sum().item())
    return dict(rank=rank,mismatches=mm,samples_ms=samples,device=model,
                backend="cpu-mock" if mock else "nccl",torch=str(torch.__version__),triton=version)


def worker_main(c):
    from datetime import timedelta
    import torch
    import torch.distributed as dist
    rank = int(os.environ["LOCAL_RANK"])
    check(int(os.environ["WORLD_SIZE"])==c["world"] and int(os.environ["RANK"])==rank,"single-node world")
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl",timeout=timedelta(seconds=90))
    try:
        row = worker(c,rank)
        print(MARK+json.dumps(row,allow_nan=False),flush=True)
    finally:
        dist.destroy_process_group()


def summarize(text, c, mock):
    records = [receipt(json.loads(line[len(MARK):]),c,mock)
               for line in text.splitlines() if line.startswith(MARK)]
    records.sort(key=lambda x:x["rank"])
    check([r["rank"] for r in records]==list(range(c["world"])),"missing/duplicate worker record")
    medians = {name:None if mock else statistics.median(
        max(r["samples_ms"][name][j] for r in records) for j in range(c["iters"]))
        for name in METRICS}
    return {"schema":"V3-A09/1","config":c,"offline_mock":mock,"mismatches":0,
            "tag":"[EMPIRICAL CPU]" if mock else "LIVE_GPU_REQUIRES_REVIEW",
            "median_max_rank_ms":medians,"ranks":records}


def _resolve_gpu_python():
    for cand in (sys.executable, "/opt/conda/bin/python", "/opt/venv/bin/python", "/usr/local/bin/python", "/usr/bin/python3"):
        if cand and Path(cand).is_file():
            chk = subprocess.run([cand, "-c", "import torch, triton"], capture_output=True)
            if chk.returncode == 0:
                return cand
    return sys.executable


def launch(c, mock=False):
    validate(c)
    py_exe = sys.executable if mock else _resolve_gpu_python()
    cmd = [py_exe,"-O","-B","-m","torch.distributed.run","--standalone","--nnodes=1",
           "--nproc-per-node="+str(c["world"]),ROOT+"/"+FILES[-1],"--worker-json",json.dumps(c)]
    if mock:
        from concurrent.futures import ThreadPoolExecutor
        import torch
        import verify_mw_e5_kernel_cpu as v
        torch.set_num_threads(1)
        check(cmd[7]=="--nproc-per-node="+str(c["world"]) and cmd[8]==ROOT+"/"+FILES[-1],"launch command")
        args = parser().parse_args(cmd[9:])
        parsed = validate(json.loads(args.worker_json))
        fabric = v.Fabric(parsed["world"])
        with ThreadPoolExecutor(max_workers=c["world"]) as pool:
            rows = list(pool.map(lambda r:worker(parsed,r,fabric),range(c["world"]),timeout=100))
        check(all(q.empty() for q in fabric.mail.values()),"pending message")
        stdout = "\n".join(MARK+json.dumps(r,allow_nan=False) for r in rows)
    else:
        env = dict(os.environ, PYTHONOPTIMIZE="1", PYTHONDONTWRITEBYTECODE="1", OMP_NUM_THREADS="1")
        run = subprocess.run(cmd,cwd=ROOT,capture_output=True,text=True,env=env,timeout=110)
        if run.returncode:
            raise RuntimeError(run.stderr[-5000:])
        stdout = run.stdout
    return summarize(stdout,c,mock)


def remote_entry(c):
    # Resolve files copied into the image even when Modal imports the launcher as __main__.
    import sys
    sys.path.insert(0,"/root/a09")
    from run_mw_e5_nccl_modal import launch
    return launch(c)


class MockModal:
    """Dry-run facade for image mounts, GPU request, function call and return serialization."""
    def __init__(self):
        self.mounts = []
        self.Image = self
        self.App = lambda name:self

    def from_registry(self,image):
        check(image==IMAGE,"image")
        return self

    def add_local_file(self,src,remote_path):
        check(Path(src).is_file() and remote_path==ROOT+"/"+Path(src).name,"source mount")
        self.mounts.append(Path(src).name)
        return self

    def function(self,*,image,gpu,timeout):
        check(tuple(self.mounts)==FILES and timeout==120 and image is self,"image config")
        self.gpu = gpu
        return lambda f:self

    def run(self):
        return contextlib.nullcontext()

    def remote(self,c):
        check(self.gpu=="A100:"+str(c["world"]),"resource count")
        return json.loads(json.dumps(launch(c,True),allow_nan=False))


def dispatch(c, live=False):
    validate(c)
    if live:
        import modal
    else:
        modal = MockModal()
    image = modal.Image.from_registry(IMAGE)
    here = Path(__file__).resolve().parent
    src_pkg = here.parent / "src" / "jubilee_ai"
    for name in FILES:
        local_src = (src_pkg / name) if name == "mw_e5_triton_nccl.py" else (here / name)
        image = image.add_local_file(str(local_src),remote_path=ROOT+"/"+name)
    app = modal.App("jubilee-v3-a09-mwe5")
    job = app.function(image=image,gpu="A100:"+str(c["world"]),timeout=120)(remote_entry)
    with app.run():
        result = job.remote(c)
    check(result["config"]==c and result["offline_mock"] is (not live),"run identity")
    encoded = "\n".join(MARK+json.dumps(row,allow_nan=False) for row in result["ranks"])
    check(result==summarize(encoded,c,not live),"summary schema")
    return result


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--dry-run",action="store_true",help="offline CPU workers (default)")
    g.add_argument("--live",action="store_true",help="explicit paid Modal execution")
    g.add_argument("--worker-json",help=argparse.SUPPRESS)
    p.add_argument("--world",type=int,choices=(2,4),default=2)
    p.add_argument("--mode",choices=("adaptive","uniform294"),default="adaptive")
    p.add_argument("--pattern",choices=("uniform","midpoint","specials","cancellation"),default="uniform")
    for key,default in (("k",8),("width",513),("warmup",1),("iters",3),("seed",9032026)):
        p.add_argument("--"+key,type=int,default=default)
    return p


def main():
    args = parser().parse_args()
    if args.worker_json is not None:
        worker_main(validate(json.loads(args.worker_json)))
    else:
        cfg = {k:getattr(args,k) for k in KEYS}
        print(json.dumps(dispatch(cfg,args.live),allow_nan=False,sort_keys=True))


if __name__=="__main__":
    main()
