"""Modal Live Silicon Launcher for Jubilee AI v1.0 — Wave 1 Gauntlet:
  - Stage 1 (`track2`): Track 2 `DualViewCStarRouter v3` (15-task x 3-order + 240q OOD + real K-R3 + K-R4)
  - Stage 2 (`track5`): Track 5 `Lemma C+` (full 15-task `V=152,064` + >=10k natural + >=1k PGD + CTRL_1..3)
  - Stage 3 (`cortex`): NeurIPS 2026 `baseten/cortex` (`arXiv:2607.11020`, 20 sequential facts: BASE vs SeqLoRA vs Jubilee v1.0)

Reuses the cached Modal image & HF cache volume (`JUBILEE_MODAL_HF_CACHE_VOL`, default
`jubilee-ai-hf-cache`, pre-caching `Qwen/Qwen2.5-7B-Instruct` + `BAAI/bge-m3`) for fast container
boot, zero retries, and automatic artifact download into `benchmarks/wave1_outputs/`.

Usage:
    # Full 3-stage Wave 1 Gauntlet on A100-40GB (~9-15 min):
    python -m modal run benchmarks/run_wave1_modal.py --gpu a100 --stages track2,track5,cortex

    # Optional individual stage run (e.g. only Cortex or only Tracks 2+5):
    python -m modal run benchmarks/run_wave1_modal.py --gpu a100 --stages track2,track5
    python -m modal run benchmarks/run_wave1_modal.py --gpu a100 --stages cortex --n-cortex-facts 20
"""

from __future__ import annotations

import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import time
from typing import Any, Dict, List, Tuple

import modal


BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent

BASE_IMAGE = (
    "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
    "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
)

app = modal.App("jubilee-v1-wave1-live-silicon")
HF_CACHE_VOLUME_NAME = os.environ.get("JUBILEE_MODAL_HF_CACHE_VOL", "jubilee-ai-hf-cache")
hf_cache_vol = modal.Volume.from_name(HF_CACHE_VOLUME_NAME, create_if_missing=True)

# EXACT same layer definition as run_pass5_modal.py -> instant Modal image cache hit!
image = modal.Image.from_registry(BASE_IMAGE).run_commands(
    "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
    "if test -x \"$py\" && \"$py\" -c 'import torch, triton; print(torch.__version__, triton.__version__); assert torch.version.cuda'; "
    "then echo \"$py\" > /opt/pass5-python; break; fi; done; test -s /opt/pass5-python",
    "\"$(cat /opt/pass5-python)\" -m pip install --break-system-packages --no-cache-dir "
    "transformers accelerate datasets sentencepiece huggingface_hub safetensors nvidia-ml-py",
    "\"$(cat /opt/pass5-python)\" -c "
    "'import torch, triton, transformers, datasets, accelerate, sentencepiece, pynvml; "
    "assert torch.version.cuda; print(\"IMAGE_OK\", torch.__version__, triton.__version__, transformers.__version__)'",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _build_bundle_tar_gz() -> Tuple[bytes, str, List[str]]:
    """Package jubilee_ai/ + Wave 1 harness + 15-task loader into a deterministic SHA-256 tarball."""
    buf = io.BytesIO()
    packed_files: List[str] = []

    src_pkg = REPO_ROOT / "src" / "jubilee_ai"
    wave1_script = BENCH_DIR / "experiment_wave1_neurips2026_and_tracks25.py"
    loader_script = BENCH_DIR / "_olora_15task_loader.py"

    if not src_pkg.exists():
        raise FileNotFoundError(f"Missing jubilee_ai package at {src_pkg}")
    if not wave1_script.exists():
        raise FileNotFoundError(f"Missing Wave 1 harness at {wave1_script}")
    if not loader_script.exists():
        raise FileNotFoundError(f"Missing standalone 15-task loader at {loader_script}")

    file_map: List[tuple[Path, str]] = []
    for p in sorted(src_pkg.rglob("*"), key=lambda x: x.relative_to(src_pkg).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(src_pkg)
        if "__pycache__" in rel.parts or p.suffix in (".pyc", ".pyo"):
            continue
        file_map.append((p, f"src/jubilee_ai/{rel.as_posix()}"))
    file_map.append((wave1_script, f"benchmarks/{wave1_script.name}"))
    file_map.append((loader_script, f"benchmarks/{loader_script.name}"))

    with tarfile.open(fileobj=buf, mode="w:gz", compresslevel=6) as tf:
        for local_p, arcname in file_map:
            raw = local_p.read_bytes()
            ti = tarfile.TarInfo(name=arcname)
            ti.size = len(raw)
            ti.mtime = 0
            ti.mode = 0o644
            tf.addfile(ti, io.BytesIO(raw))
            packed_files.append(arcname)

    payload = buf.getvalue()
    return payload, _sha256_bytes(payload), packed_files


def _execute_wave1_in_container(
    bundle_bytes: bytes,
    expected_bundle_sha256: str,
    cli_args: List[str],
    subproc_timeout_sec: int = 2250,
) -> Dict[str, Any]:
    t0 = time.monotonic()
    actual_sha = _sha256_bytes(bundle_bytes)
    if actual_sha != expected_bundle_sha256:
        raise RuntimeError(f"Bundle SHA mismatch: {actual_sha} != {expected_bundle_sha256}")

    py_exe = Path("/opt/pass5-python").read_text(encoding="utf-8").strip()

    probe_code = (
        "import json, torch, triton, transformers; "
        "print(json.dumps({"
        "'torch': str(torch.__version__), "
        "'cuda': str(torch.version.cuda), "
        "'triton': str(triton.__version__), "
        "'transformers': str(transformers.__version__), "
        "'gpu_count': int(torch.cuda.device_count()), "
        "'gpus': [{'idx': i, 'name': torch.cuda.get_device_name(i), "
        "'vram_gb': round(torch.cuda.get_device_properties(i).total_memory / 1e9, 2), "
        "'cc': list(torch.cuda.get_device_capability(i))} for i in range(torch.cuda.device_count())]"
        "}))"
    )
    hw_info = json.loads(subprocess.check_output([py_exe, "-c", probe_code], text=True))
    print(f"[wave1] Allocated GPUs: {hw_info['gpus']}", flush=True)

    with tempfile.TemporaryDirectory(prefix="jubilee_wave1_") as tmp_str:
        work_dir = Path(tmp_str)
        with tarfile.open(fileobj=io.BytesIO(bundle_bytes), mode="r:gz") as tf:
            tf.extractall(path=work_dir)

        script_path = work_dir / "benchmarks" / "experiment_wave1_neurips2026_and_tracks25.py"
        out_dir = work_dir / "outputs"
        out_dir.mkdir(parents=True, exist_ok=True)

        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONUNBUFFERED"] = "1"
        env["PYTHONPATH"] = f"{work_dir / 'src'}:{work_dir / 'benchmarks'}:{work_dir}"
        env["HF_HOME"] = "/cache/hf"
        env["HF_HUB_CACHE"] = "/cache/hf/hub"
        env["HF_DATASETS_CACHE"] = "/cache/hf/datasets"
        env["TOKENIZERS_PARALLELISM"] = "false"

        cmd = [py_exe, "-B", str(script_path), "--mode", "gpu", *cli_args, "--out-dir", str(out_dir)]
        print(f"[wave1] Running: {' '.join(cmd)}", flush=True)

        proc = subprocess.Popen(
            cmd,
            cwd=str(work_dir),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )

        log_lines: List[str] = []
        timed_out = False
        try:
            if proc.stdout is None:
                raise RuntimeError("wave1 subprocess stdout pipe unavailable")
            for line in proc.stdout:
                print(f"[wave1] {line}", end="", flush=True)
                log_lines.append(line)
                if (time.monotonic() - t0) > subproc_timeout_sec:
                    timed_out = True
                    proc.kill()
                    break
            proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            timed_out = True
            proc.kill()
            proc.wait()

        try:
            hf_cache_vol.commit()
        except Exception as exc:
            print(f"[wave1] Warning: hf_cache_vol.commit() skipped: {exc}", flush=True)

        artifacts: Dict[str, str] = {}
        for p in sorted(out_dir.glob("*.json")):
            artifacts[p.name] = p.read_text(encoding="utf-8")

        return {
            "bundle_sha256": actual_sha,
            "cli_args": cli_args,
            "utc_finished": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "elapsed_sec": round(time.monotonic() - t0, 2),
            "exit_code": int(proc.returncode if proc.returncode is not None else -1),
            "timed_out": timed_out,
            "hw_info": hw_info,
            "artifacts": artifacts,
            "log_text": "".join(log_lines),
        }


@app.function(
    image=image,
    gpu="A100-40GB",
    cpu=(4, 8),
    memory=(32768, 49152),
    volumes={"/cache/hf": hf_cache_vol},
    timeout=2400,
    startup_timeout=300,
    retries=0,
    scaledown_window=2,
)
def run_wave1_a100(bundle_bytes: bytes, expected_sha256: str, cli_args: List[str]) -> Dict[str, Any]:
    return _execute_wave1_in_container(bundle_bytes, expected_sha256, cli_args, subproc_timeout_sec=2250)


@app.function(
    image=image,
    gpu="L4",
    cpu=(4, 8),
    memory=(24576, 32768),
    volumes={"/cache/hf": hf_cache_vol},
    timeout=2400,
    startup_timeout=300,
    retries=0,
    scaledown_window=2,
)
def run_wave1_l4(bundle_bytes: bytes, expected_sha256: str, cli_args: List[str]) -> Dict[str, Any]:
    return _execute_wave1_in_container(bundle_bytes, expected_sha256, cli_args, subproc_timeout_sec=2250)


@app.local_entrypoint()
def main(
    gpu: str = "a100",
    stages: str = "track2,track5,cortex",
    n_cortex_facts: int = 20,
    seed: int = 42,
) -> None:
    bundle_bytes, bundle_sha, packed = _build_bundle_tar_gz()
    print(
        f"[LOCAL] Packed {len(packed)} files ({len(bundle_bytes) / 1024.0:.1f} KiB) | sha256={bundle_sha[:16]}...",
        flush=True,
    )
    cli_args = [
        "--stages", stages,
        "--n-cortex-facts", str(n_cortex_facts),
        "--seed", str(seed),
    ]

    gpu_norm = gpu.strip().lower()
    if gpu_norm == "l4":
        res = run_wave1_l4.remote(bundle_bytes, bundle_sha, cli_args)
    else:
        res = run_wave1_a100.remote(bundle_bytes, bundle_sha, cli_args)

    out_dir = BENCH_DIR / "wave1_outputs"
    out_dir.mkdir(parents=True, exist_ok=True)

    saved_paths: List[str] = []
    out_dir_resolved = out_dir.resolve()
    for fname, content in sorted(res.get("artifacts", {}).items()):
        if (
            not isinstance(fname, str)
            or "/" in fname
            or "\\" in fname
            or "\x00" in fname
            or Path(fname).name != fname
            or not fname.endswith(".json")
        ):
            raise ValueError(f"Unsafe artifact filename returned by worker: {fname!r}")
        dst = (out_dir_resolved / fname).resolve()
        if dst.parent != out_dir_resolved:
            raise ValueError(f"Artifact path escaped out_dir: {fname!r}")
        dst.write_text(content, encoding="utf-8")
        saved_paths.append(dst.relative_to(REPO_ROOT).as_posix())

    log_path = out_dir / f"modal_wave1_{gpu_norm}_run.log"
    log_path.write_text(res.get("log_text", ""), encoding="utf-8")

    meta = {k: v for k, v in res.items() if k not in ("artifacts", "log_text")}
    meta["saved_artifacts"] = saved_paths
    meta["log_path"] = log_path.relative_to(REPO_ROOT).as_posix()
    meta_path = out_dir / f"modal_wave1_{gpu_norm}_meta.json"
    meta_path.write_text(json.dumps(meta, indent=2, sort_keys=True), encoding="utf-8")

    gpus = [g["name"] for g in (res.get("hw_info", {}).get("gpus") or [])]
    print(
        f"\n[DONE ] jubilee_v1_wave1 | exit={res['exit_code']} | timeout={res['timed_out']} | "
        f"{res['elapsed_sec']:.1f}s | gpus={gpus} | saved={len(saved_paths)} JSON(s)",
        flush=True,
    )
    for sp in saved_paths:
        print(f"         -> {sp}", flush=True)
    print(f"         -> {log_path}", flush=True)
    print(f"         -> {meta_path}", flush=True)

    if int(res["exit_code"]) != 0 or bool(res["timed_out"]):
        raise SystemExit(int(res["exit_code"]) if int(res["exit_code"]) != 0 else 1)
