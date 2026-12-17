"""Modal Live Silicon Launcher for Jubilee AI v2.0 — Wave 4 Multi-Seed & Multi-Backbone Benchmark:
  - Multi-Seed (`--seeds 42,101,2026`): mean +/- std across 3 independent random seeds
  - Multi-Backbone (`--backbones Qwen/Qwen2.5-7B-Instruct,NousResearch/Meta-Llama-3.1-8B-Instruct`)
  - Offline Third-Party Verifiable RFC 8032 Ed25519 Receipt Signing (`NEG_06 = true`, zero shared secret)
  - Layout-B `MW-E4` (`40 B/elem`, `0` `.item()` host syncs, `make_fx` single-graph capture) + `MW-E5`

Usage:
    python -m modal run benchmarks/run_wave4_v2_modal.py --gpu a100 --seeds 42,101,2026
"""
from __future__ import annotations

import datetime
import hashlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import modal

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent

BASE_IMAGE = (
    "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
    "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
)

app = modal.App("jubilee-v2-wave4-multiseed-ed25519")
HF_CACHE_VOLUME_NAME = os.environ.get("JUBILEE_MODAL_HF_CACHE_VOL", "jubilee-ai-hf-cache")
hf_cache_vol = modal.Volume.from_name(HF_CACHE_VOLUME_NAME, create_if_missing=True)
_FORWARDED_ENV_KEYS = ("JUBILEE_WAVE4_ROOT_SEED", "HF_TOKEN")
_FORWARDED_SECRETS = (
    [modal.Secret.from_dict({k: os.environ[k] for k in _FORWARDED_ENV_KEYS if os.environ.get(k)})]
    if any(os.environ.get(k) for k in _FORWARDED_ENV_KEYS)
    else []
)

image = modal.Image.from_registry(BASE_IMAGE).run_commands(
    "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
    "if test -x \"$py\" && \"$py\" -c 'import torch, triton; print(torch.__version__, triton.__version__); assert torch.version.cuda'; "
    "then echo \"$py\" > /opt/pass5-python; break; fi; done; test -s /opt/pass5-python",
    "\"$(cat /opt/pass5-python)\" -m pip install --break-system-packages --no-cache-dir "
    "transformers accelerate datasets sentencepiece huggingface_hub safetensors nvidia-ml-py",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _compute_tree_inventory_sha256(src_pkg: Path) -> Tuple[List[Tuple[Path, str]], str]:
    """Build deterministic recursive file inventory (excluding `__pycache__`) and matching V3 digest (VF-0135)."""
    entries: List[Tuple[Path, str]] = []
    h = hashlib.sha256()
    for p in sorted(src_pkg.rglob("*"), key=lambda x: x.relative_to(src_pkg).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(src_pkg)
        if "__pycache__" in rel.parts or p.suffix in (".pyc", ".pyo"):
            continue
        rel_posix = rel.as_posix()
        raw = p.read_bytes()
        h.update(rel_posix.encode("utf-8") + b"\x00")
        h.update(hashlib.sha256(raw).hexdigest().encode("ascii") + b"\n")
        entries.append((p, f"src/jubilee_ai/{rel_posix}"))
    return entries, h.hexdigest()


def _build_bundle_tar_gz() -> Tuple[bytes, str, str, List[str]]:
    buf = io.BytesIO()
    packed_files: List[str] = []
    src_pkg = REPO_ROOT / "src" / "jubilee_ai"
    required_files: List[Tuple[Path, str]] = [
        (BENCH_DIR / "experiment_wave4_v2_multiseed.py", "benchmarks/experiment_wave4_v2_multiseed.py"),
        (BENCH_DIR / "_olora_15task_loader.py", "benchmarks/_olora_15task_loader.py"),
    ]
    if not src_pkg.exists():
        raise FileNotFoundError(f"Missing jubilee_ai package at {src_pkg}")
    for local_p, _ in required_files:
        if not local_p.exists():
            raise FileNotFoundError(f"Missing required Wave 4 file: {local_p}")

    pkg_entries, engine_tree_sha = _compute_tree_inventory_sha256(src_pkg)
    file_map: List[Tuple[Path, str]] = pkg_entries + required_files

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
    return payload, _sha256_bytes(payload), engine_tree_sha, packed_files


def _execute_wave4_in_container(
    bundle_bytes: bytes,
    expected_bundle_sha256: str,
    cli_args: List[str],
    expected_engine_tree_sha256: str = "",
    subproc_timeout_sec: int = 3300,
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
    print(f"[wave4] Allocated GPUs: {hw_info['gpus']}", flush=True)

    with tempfile.TemporaryDirectory(prefix="jubilee_wave4_") as tmp_str:
        work_dir = Path(tmp_str)
        with tarfile.open(fileobj=io.BytesIO(bundle_bytes), mode="r:gz") as tf:
            tf.extractall(path=work_dir)

        _, extracted_engine_sha = _compute_tree_inventory_sha256(work_dir / "src" / "jubilee_ai")
        if expected_engine_tree_sha256 and extracted_engine_sha != expected_engine_tree_sha256:
            raise RuntimeError(
                f"Extracted engine tree SHA mismatch (VF-0135): {extracted_engine_sha} != {expected_engine_tree_sha256}"
            )

        script_path = work_dir / "benchmarks" / "experiment_wave4_v2_multiseed.py"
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

        cmd = [py_exe, "-O", "-B", str(script_path), "--mode", "gpu", *cli_args, "--out-dir", str(out_dir)]
        print(f"[wave4] Running: {' '.join(cmd)}", flush=True)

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
        timed_out_evt = threading.Event()
        done_evt = threading.Event()

        def _drain_stdout() -> None:
            if proc.stdout is None:
                return
            try:
                for line in proc.stdout:
                    print(f"[wave4] {line}", end="", flush=True)
                    log_lines.append(line)
            finally:
                try:
                    proc.stdout.close()
                except Exception:
                    pass

        def _watchdog() -> None:
            # Independent monotonic deadline kills & reaps even completely silent hung workers (VF-0138)
            if not done_evt.wait(timeout=max(1.0, float(subproc_timeout_sec))):
                timed_out_evt.set()
                try:
                    proc.kill()
                except Exception:
                    pass

        drain_thread = threading.Thread(target=_drain_stdout, daemon=True)
        watch_thread = threading.Thread(target=_watchdog, daemon=True)
        drain_thread.start()
        watch_thread.start()
        try:
            proc.wait()
        finally:
            done_evt.set()
            drain_thread.join(timeout=30.0)
            watch_thread.join(timeout=5.0)

        timed_out = bool(timed_out_evt.is_set())
        rc = int(proc.returncode if proc.returncode is not None else -1)
        if timed_out and rc == 0:
            rc = 124  # Timeout MUST force nonzero failure even after a race-zero exit (VF-0138)

        try:
            hf_cache_vol.commit()
        except Exception as exc:
            print(f"[wave4] Warning: hf_cache_vol.commit() skipped: {exc}", flush=True)

        artifacts: Dict[str, str] = {}
        artifact_sha256: Dict[str, str] = {}
        for p in sorted(out_dir.glob("*.json")):
            txt = p.read_text(encoding="utf-8")
            artifacts[p.name] = txt
            artifact_sha256[p.name] = _sha256_bytes(txt.encode("utf-8"))

        run_descriptor = {
            "bundle_sha256": actual_sha,
            "engine_tree_sha256": extracted_engine_sha,
            "cli_args": list(cli_args),
            "artifact_sha256": artifact_sha256,
            "exit_code": rc,
            "timed_out": timed_out,
        }
        descriptor_sha256 = _sha256_bytes(json.dumps(run_descriptor, sort_keys=True, separators=(",", ":")).encode("utf-8"))

        return {
            "bundle_sha256": actual_sha,
            "engine_tree_sha256": extracted_engine_sha,
            "cli_args": list(cli_args),
            "run_descriptor": run_descriptor,
            "run_descriptor_sha256": descriptor_sha256,
            "utc_finished": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "elapsed_sec": round(time.monotonic() - t0, 2),
            "exit_code": rc,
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
    secrets=_FORWARDED_SECRETS,
    timeout=3600,
    startup_timeout=300,
    retries=0,
    scaledown_window=2,
)
def run_wave4_a100(
    bundle_bytes: bytes,
    expected_sha256: str,
    cli_args: List[str],
    expected_engine_tree_sha256: str = "",
) -> Dict[str, Any]:
    return _execute_wave4_in_container(
        bundle_bytes,
        expected_sha256,
        cli_args,
        expected_engine_tree_sha256=expected_engine_tree_sha256,
        subproc_timeout_sec=3300,
    )


@app.function(
    image=image,
    gpu="L4",
    cpu=(4, 8),
    memory=(24576, 32768),
    volumes={"/cache/hf": hf_cache_vol},
    secrets=_FORWARDED_SECRETS,
    timeout=3600,
    startup_timeout=300,
    retries=0,
    scaledown_window=2,
)
def run_wave4_l4(
    bundle_bytes: bytes,
    expected_sha256: str,
    cli_args: List[str],
    expected_engine_tree_sha256: str = "",
) -> Dict[str, Any]:
    return _execute_wave4_in_container(
        bundle_bytes,
        expected_sha256,
        cli_args,
        expected_engine_tree_sha256=expected_engine_tree_sha256,
        subproc_timeout_sec=3300,
    )


def _stage_and_publish_outputs(
    res: Dict[str, Any],
    *,
    expected_bundle_sha: str,
    expected_engine_tree_sha: str,
    expected_cli_args: List[str],
    gpu_norm: str,
    publish_dir: Path,
) -> Tuple[Path, List[str], bool]:
    """Stage returned artifacts separately and publish atomically ONLY on verified clean exit (VF-0136, VF-0137, VF-0138)."""
    publish_dir.mkdir(parents=True, exist_ok=True)
    ts_tag = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    verified_ok = bool(
        res.get("exit_code") == 0
        and res.get("timed_out") is False
        and res.get("bundle_sha256") == expected_bundle_sha
        and res.get("engine_tree_sha256") == expected_engine_tree_sha
        and list(res.get("cli_args") or []) == list(expected_cli_args)
        and bool(res.get("artifacts"))
    )
    target_dir = publish_dir if verified_ok else (publish_dir / f"_quarantine_{gpu_norm}_{ts_tag}")
    target_dir.mkdir(parents=True, exist_ok=True)

    stage_dir = Path(tempfile.mkdtemp(prefix=f"wave4_stage_{gpu_norm}_", dir=str(publish_dir)))
    saved_paths: List[str] = []
    try:
        for fname, content in sorted((res.get("artifacts") or {}).items()):
            safe_name = Path(fname).name if isinstance(fname, str) else ""
            if (
                not isinstance(fname, str)
                or "/" in fname
                or "\\" in fname
                or "\x00" in fname
                or safe_name != fname
                or not safe_name.endswith(".json")
            ):
                raise ValueError(f"Unsafe artifact filename returned by worker: {fname!r}")
            (stage_dir / safe_name).write_text(content, encoding="utf-8")

        log_name = f"modal_wave4_{gpu_norm}_run.log"
        meta_name = f"modal_wave4_{gpu_norm}_meta.json"
        (stage_dir / log_name).write_text(res.get("log_text", ""), encoding="utf-8")

        meta = {k: v for k, v in res.items() if k not in ("artifacts", "log_text")}
        meta["verified_for_publication"] = verified_ok
        meta["published_dir"] = target_dir.relative_to(REPO_ROOT).as_posix()
        (stage_dir / meta_name).write_text(json.dumps(meta, indent=2, sort_keys=True), encoding="utf-8")

        # Atomically replace each artifact into target_dir (or quarantine)
        for staged_file in sorted(stage_dir.iterdir()):
            dst = target_dir / staged_file.name
            os.replace(str(staged_file), str(dst))
            saved_paths.append(dst.relative_to(REPO_ROOT).as_posix())
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)
    return target_dir, saved_paths, verified_ok


@app.local_entrypoint()
def main(
    gpu: str = "a100",
    stages: str = "hybrid_memory,router_v4_abelian,composition_multitoken,lemma_cpp_dixon_32kib,mw_e4_layout_b_cuda",
    seeds: str = "42,101,2026",
    backbones: str = "Qwen/Qwen2.5-7B-Instruct,NousResearch/Meta-Llama-3.1-8B-Instruct",
) -> None:
    if not os.environ.get("JUBILEE_WAVE4_ROOT_SEED"):
        print(
            "[LOCAL] WARNING: JUBILEE_WAVE4_ROOT_SEED is not set; v2.1 live GPU receipt audit will fail-closed "
            "(NEG_02_DEV_SIGNING_KEY_MODE_FORBIDDEN). Set JUBILEE_WAVE4_ROOT_SEED in your shell before running.",
            flush=True,
        )
    bundle_bytes, bundle_sha, engine_tree_sha, packed = _build_bundle_tar_gz()
    print(
        f"[LOCAL] Packed {len(packed)} files ({len(bundle_bytes) / 1024.0:.1f} KiB) | "
        f"bundle={bundle_sha[:16]}... | tree={engine_tree_sha[:16]}...",
        flush=True,
    )
    cli_args = ["--stages", stages, "--seeds", seeds, "--backbones", backbones]
    gpu_norm = gpu.strip().lower()
    if gpu_norm == "l4":
        res = run_wave4_l4.remote(bundle_bytes, bundle_sha, cli_args, engine_tree_sha)
    else:
        res = run_wave4_a100.remote(bundle_bytes, bundle_sha, cli_args, engine_tree_sha)

    out_dir = BENCH_DIR / "wave4_v2_outputs"
    pub_dir, saved_paths, verified_ok = _stage_and_publish_outputs(
        res,
        expected_bundle_sha=bundle_sha,
        expected_engine_tree_sha=engine_tree_sha,
        expected_cli_args=cli_args,
        gpu_norm=gpu_norm,
        publish_dir=out_dir,
    )

    gpus = [g["name"] for g in (res.get("hw_info", {}).get("gpus") or [])]
    status_lbl = "PUBLISHED" if verified_ok else f"QUARANTINED({pub_dir.name})"
    print(
        f"\n[DONE ] jubilee_v2_wave4 | {status_lbl} | exit={res['exit_code']} | timeout={res['timed_out']} "
        f"| {res['elapsed_sec']}s | gpus={gpus} | saved={len(saved_paths)} file(s)",
        flush=True,
    )
    for sp in saved_paths:
        print(f"         -> {sp}", flush=True)
    if res.get("timed_out") or res.get("exit_code") != 0 or not verified_ok:
        raise SystemExit(int(res.get("exit_code") or 1))
