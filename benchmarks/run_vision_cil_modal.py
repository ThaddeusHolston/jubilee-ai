"""V3-A06. Explicit live opt-in only. Emits one JSON receipt per line."""
import argparse
from contextlib import nullcontext
import json
import os
from experiment_vision_cil_gpu import (PLANS, SEEDS, ARMS, CPU, run, validate, preflight,
                                       negative_test)
from jubilee_ai.vision_cil import require

IMAGE = (
    "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
    "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
)
SOURCES = ("jubilee_ai","experiment_vision_cil_gpu","run_vision_cil_modal")


def _stage_cifar100_and_vit(data_dir):
    from pathlib import Path
    import torch
    import torchvision as tv

    root = Path(data_dir)
    root.mkdir(parents=True, exist_ok=True)
    cifar_dir = root / "cifar100"
    if not (cifar_dir / "cifar-100-python").is_dir():
        for is_train in (True, False):
            tv.datasets.CIFAR100(cifar_dir, train=is_train, download=True)
    vit_path = root / "vit_b_16_imagenet1k_v1.pth"
    if not vit_path.is_file():
        net = tv.models.vit_b_16(weights=tv.models.ViT_B_16_Weights.IMAGENET1K_V1)
        torch.save(net.state_dict(), vit_path)


def worker(plan,seed,dry,auto_stage=False):
    os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
    if auto_stage and not dry and plan == "cifar100":
        _stage_cifar100_and_vit("/data")
    return run(plan,seed,"/data",dry)


def configure(api,volume,image,create_vol=False):
    app = api.App("jubilee-vision-a06")
    data = api.Volume.from_name(volume,create_if_missing=create_vol)
    env = api.Image.from_registry(image)
    if hasattr(env, "run_commands"):
        env = env.run_commands(
            "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
            "if test -x \"$py\" && \"$py\" -c 'import torch'; then "
            "\"$py\" -c 'import torchvision' 2>/dev/null || \"$py\" -m pip install --break-system-packages --no-cache-dir --no-deps torchvision; "
            "break; fi; done"
        )
    env = env.add_local_python_source(*SOURCES)
    job = app.function(image=env,gpu="A100",volumes={"/data":data},
                       timeout=86400,memory=32768,cpu=4)(worker)
    return app,job


class Offline:
    """Exercise configuration, local dispatch and serialization without importing Modal."""
    class Volume:
        @staticmethod
        def from_name(name,create_if_missing):
            require(bool(name) and not create_if_missing,"staged data only")
            return name

    class Image:
        @classmethod
        def from_registry(cls,image):
            require(bool(image),"image")
            return cls()
        def add_local_python_source(self,*names):
            require(names==SOURCES,"source bundle")
            return self

    class App:
        def __init__(self,name):
            require(name=="jubilee-vision-a06","application")
        def function(self,**kw):
            require(kw["gpu"]=="A100" and "/data" in kw["volumes"]
                    and kw["timeout"]==86400,"worker config")
            return lambda fn:fn
        def run(self):
            return nullcontext()


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run-offline",action="store_true")
    mode.add_argument("--launch-a100",action="store_true")
    parser.add_argument("--volume",default="jubilee-vision-staged")
    parser.add_argument("--image",default=IMAGE)
    parser.add_argument("--plan",choices=list(PLANS)+["all"],default="all")
    parser.add_argument("--seed",type=int,choices=SEEDS)
    parser.add_argument("--auto-stage-cifar100",action="store_true")
    parser.add_argument("--json",action="store_true")
    args = parser.parse_args()
    dry = args.dry_run_offline
    if dry:
        api = Offline
        preflight()
    else:
        import modal as api
    app,job = configure(api,args.volume,args.image,create_vol=(not dry and args.auto_stage_cifar100))
    plans = PLANS if args.plan=="all" else [args.plan]
    seeds = SEEDS if args.seed is None else [args.seed]
    count = 0
    with app.run():
        for plan in plans:
            for seed in seeds:
                raw = job(plan,seed,True,False) if dry else job.remote(plan,seed,False,args.auto_stage_cifar100)
                rec = validate(json.loads(json.dumps(raw,allow_nan=False)))
                require((rec["plan"],rec["seed"],rec["dry"])==(plan,seed,dry),"job identity")
                if dry:
                    negative_test(rec)
                if args.json or not dry:
                    print(json.dumps(rec,allow_nan=False),flush=True)
                count += 1
    if dry and not args.json:
        print(CPU,"PASS local Modal double | A100 configuration | jobs",count,
              "| arm runs",count*len(ARMS),"| network calls 0 | remote launches 0")


if __name__=="__main__":
    main()
