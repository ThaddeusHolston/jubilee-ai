"""Standalone Modal GPU Launcher for Track 4 (`LifelongJubilee v1`):
10,000+ Lifelong Skills (`<= 64 KiB/skill`) & 100-Cycle Class-W Sleep Consolidation.

IMPORTANT:
  - Do NOT execute this launcher without explicit user authorization for outbound Modal runs.
  - Hardware confidentiality note reflects Boss 4's live silicon C.7 receipt:
    `0.000351 bits` (`CI95 = [0, 0.00070]`, `boss4_c7_gpu_receipt.json`, `81x` tighter than
    the pre-Boss-4 `0.0286`-bit floor), while noting 0-bit microarchitectural tenant
    confidentiality still requires physical GPU or NVIDIA MIG isolation.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent
PKG_ROOT = ROOT.parent
SCRIPT_PATH = ROOT / "experiment_track4_lifelong_gpu.py"
DEFAULT_OUT_DIR = ROOT / "outputs"

BASE_IMAGE = (
    "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
    "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
)

BOSS4_C7_RECEIPT_SUMMARY: Dict[str, Any] = {
    "source_receipt": "boss4_c7_gpu_receipt.json",
    "l2_leakage_bits": 0.000351,
    "ci95_bits": [0.0, 0.00070],
    "tightening_vs_0_0286_floor": "81x",
    "zero_bit_hardware_requirement": "Physical GPU or NVIDIA MIG tenant isolation required for 0-bit hardware privacy.",
}


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def build_modal_app() -> Any:
    """Lazy Modal app factory so `python -m py_compile` succeeds even without `modal` installed."""
    import modal  # type: ignore

    app = modal.App("jubilee-ai-track4-lifelong")
    hf_cache_vol = modal.Volume.from_name(
        os.environ.get("JUBILEE_MODAL_HF_CACHE_VOL", "jubilee-ai-hf-cache"),
        create_if_missing=True,
    )

    image = modal.Image.from_registry(BASE_IMAGE).run_commands(
        "for py in /opt/conda/bin/python /opt/venv/bin/python /usr/local/bin/python /usr/bin/python3; do "
        "if test -x \"$py\" && \"$py\" -c 'import torch, triton; assert torch.version.cuda'; "
        "then echo \"$py\" > /opt/track4-python; break; fi; done; test -s /opt/track4-python",
        "\"$(cat /opt/track4-python)\" -m pip install --break-system-packages --no-cache-dir "
        "transformers accelerate datasets sentence-transformers sentencepiece huggingface_hub safetensors nvidia-ml-py",
    )

    @app.function(
        image=image,
        gpu="A100-40GB",
        timeout=2400,
        retries=0,
        volumes={"/cache/hf": hf_cache_vol},
    )
    def run_track4_a100(script_bytes: bytes, expected_sha256: str, cli_args: List[str]) -> Dict[str, Any]:
        t0 = time.monotonic()
        actual_sha = _sha256_bytes(script_bytes)
        if actual_sha != expected_sha256:
            raise RuntimeError(f"Script SHA-256 mismatch: {actual_sha} != {expected_sha256}")

        py_exe = Path("/opt/track4-python").read_text(encoding="utf-8").strip()
        with tempfile.TemporaryDirectory(prefix="track4_live_") as tmp_str:
            work_dir = Path(tmp_str)
            out_dir = work_dir / "outputs"
            out_dir.mkdir(parents=True, exist_ok=True)
            target = work_dir / "experiment_track4_lifelong_gpu.py"
            target.write_bytes(script_bytes)

            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            env["PYTHONUNBUFFERED"] = "1"
            env["HF_HOME"] = "/cache/hf"
            env["TOKENIZERS_PARALLELISM"] = "false"

            cmd = [py_exe, "-B", str(target), *cli_args, "--out-dir", str(out_dir)]
            out = subprocess.check_output(cmd, cwd=str(work_dir), env=env, stderr=subprocess.STDOUT, text=True)
            hf_cache_vol.commit()

            artifacts = {p.name: p.read_text(encoding="utf-8") for p in sorted(out_dir.glob("*.json"))}
            return {
                "job_id": "track4_lifelong_jubilee_v1",
                "script_sha256": actual_sha,
                "c7_hardware_note": BOSS4_C7_RECEIPT_SUMMARY,
                "elapsed_sec": round(time.monotonic() - t0, 2),
                "stdout": out,
                "artifacts": artifacts,
            }

    return app


if __name__ == "__main__":
    print(json.dumps({"status": "OFFLINE_READY_DO_NOT_RUN_WITHOUT_USER_CONSENT", "c7": BOSS4_C7_RECEIPT_SUMMARY}, indent=2))
