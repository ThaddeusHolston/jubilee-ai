"""Explicit --live required. The default launcher is a local mock."""
import argparse
import json
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(os.getenv("JUBILEE_ENGINE", str(Path(__file__).resolve().parents[1])))
APP, VOLUME, HOME = "jubilee-a08-retention", "jubilee-a08-results", "/opt/a08"


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--live", action="store_true", help="launch paid Modal jobs")
    mode.add_argument("--dry-run", action="store_true")
    p.add_argument("--gpu", choices=["A100", "H100"], default="H100")
    p.add_argument("--models", choices=["both","qwen","llama"], default="both")
    p.add_argument("--seeds", default="42")
    p.add_argument("--cap", type=int, default=0)
    p.add_argument("--reps", type=int)
    p.add_argument("--threshold", type=float, default=.98)
    p.add_argument("--nf4", action="store_true")
    return p


def jobs(args):
    seeds = [int(s) for s in args.seeds.split(",")]
    reps = args.reps if args.reps is not None else (20 if args.live else 2)
    if not (0 <= args.cap and 1 <= reps <= 100 and -1 <= args.threshold <= 1 and
            len(set(seeds)) == len(seeds) and all(0 <= s < 2**31 for s in seeds)):
        raise ValueError("bad parameters")
    if args.nf4 and not args.live:
        raise ValueError("NF4 requires GPU")
    choices = {"both":(0,1), "qwen":(0,), "llama":(1,)}
    return [dict(index=i, seed=s, cap=args.cap, reps=reps, threshold=args.threshold, nf4=args.nf4)
            for i in choices[args.models] for s in seeds]


def judge_remote(modal, app, q, answer):
    if not q["entry"].isidentifier():
        raise ValueError("invalid entry point")
    body = re.split(r"\n(?=def |class |if __name__|#|\x60\x60\x60)",answer,maxsplit=1)[0]
    code = q["prompt"] + body + "\n" + q["test"] + "\ncheck(" + q["entry"] + ")\n"
    # Fresh isolated judge. Standard HumanEval tests need assertions enabled.
    sb = modal.Sandbox.create("python", "-I", "-B", "-c", code, app=app,
        image=modal.Image.debian_slim(python_version="3.11"), timeout=15,
        cpu=1, memory=1024, block_network=True)
    sb.wait()
    rc = sb.returncode
    if rc is None:
        raise RuntimeError("missing judge result")
    return "pass" if rc == 0 else ("timeout" if rc in (-9,124,137) else "fail")


def worker(job, live, folder=None, grader=None):
    import experiment_v3_reasoning_scale_gpu as exp
    kwargs = dict(job)
    model = exp.MODELS[kwargs.pop("index")]
    result = exp.run(model, live=live, judge=grader, **kwargs)
    exp.validate(result)
    path = exp.save(result, folder) if folder is not None else None
    return dict(model=model, seed=job["seed"], mode=result["mode"], pairs=len(result["general"]),
                tasks=len(result["tasks"]), joint=len(result["composition"]),
                metrics=result["metrics"],
                receipt=str(path) if path else None,
                sha256=exp.digest(path.read_bytes()) if path else exp.digest(exp.encode(result)))


def remote_entry(job):
    import sys
    if HOME not in sys.path:
        sys.path.insert(0, HOME)
    if HOME + "/engine/src" not in sys.path:
        sys.path.insert(0, HOME + "/engine/src")
    import modal
    from uuid import uuid4
    app = modal.App.lookup(APP, create_if_missing=True)
    volume = modal.Volume.from_name(VOLUME)
    folder = Path("/results") / uuid4().hex
    folder.mkdir()
    os.environ["A08_REJECTED"] = str(folder / "REJECTED.json")
    print("Run directory", folder, flush=True)
    try:
        return worker(job, True, folder, lambda q,a: judge_remote(modal, app, q, a))
    finally:
        os.environ.pop("A08_REJECTED", None)
        volume.commit()


def provision(modal, gpu):
    app = modal.App(APP)
    volume = modal.Volume.from_name(VOLUME, create_if_missing=True)
    hf_cache = modal.Volume.from_name(
        os.environ.get("JUBILEE_MODAL_HF_CACHE_VOL", "jubilee-ai-hf-cache"),
        create_if_missing=True,
    )
    forwarded = (
        [modal.Secret.from_dict({"HF_TOKEN": os.environ["HF_TOKEN"]})]
        if os.environ.get("HF_TOKEN")
        else []
    )
    base_img = (
        "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
        "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
    )
    image = (modal.Image.from_registry(base_img)
             .run_commands(
                 "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
                 "if test -x \"$py\" && \"$py\" -c 'import torch'; then "
                 "\"$py\" -m pip install --break-system-packages --no-cache-dir "
                 "transformers accelerate datasets sentencepiece huggingface_hub safetensors bitsandbytes; "
                 "break; fi; done"
             )
             .env({"JUBILEE_ENGINE":HOME + "/engine", "PYTHONDONTWRITEBYTECODE":"1",
                   "PYTHONPATH":HOME + ":" + HOME + "/engine/src",
                   "HF_HOME":"/root/.cache/huggingface",
                   "CUBLAS_WORKSPACE_CONFIG":":4096:8", "TOKENIZERS_PARALLELISM":"false",
                   "OMP_NUM_THREADS":"1", "OPENBLAS_NUM_THREADS":"1"})
             .add_local_dir(str(ROOT / "src" / "jubilee_ai"), HOME + "/engine/src/jubilee_ai")
             .add_local_file(str(ROOT / "benchmarks" / "_olora_15task_loader.py"),
                             HOME + "/engine/benchmarks/_olora_15task_loader.py"))
    for name in ("experiment_v3_reasoning_scale_gpu.py",
                 "run_v3_reasoning_scale_modal.py"):
        image = image.add_local_file(str(HERE / name), HOME + "/" + name)
    remote = app.function(image=image, gpu="A100-80GB" if gpu == "A100" else "H100",
                          timeout=86400, memory=65536,
                          volumes={"/results":volume, "/root/.cache/huggingface":hf_cache},
                          secrets=forwarded)(remote_entry)
    return app, remote


def main(argv=None):
    args = parser().parse_args(argv)
    queue = jobs(args)
    if args.live:
        import modal
        app, remote = provision(modal, args.gpu)
        with app.run():
            for job in queue:
                print(json.dumps(remote.remote(job), allow_nan=False), flush=True)
    else:
        for job in queue:
            print("[EMPIRICAL CPU] mock",args.gpu,json.dumps(worker(job,False)),flush=True)


if __name__=="__main__":
    main()
