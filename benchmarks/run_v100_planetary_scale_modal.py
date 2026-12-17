"""Jubilee AI v10.0.0 — Modal NVIDIA A100 Launcher for Stage-11 Planetary Scale Gauntlet.

Reuses persistent `jubilee-v5-horizon-cache` volume (`Qwen2.5-7B-Instruct` & `Qwen2.5-0.5B` cached).
Zero `assert` statements (`python -O -B` safe). Zero personal machine paths.
"""

from __future__ import annotations

import argparse
import base64
import hmac
import json
import os
from pathlib import Path
import sys
from typing import Any, Dict, Optional

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
SRC_DIR = REPO_ROOT / "src"
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

DEFAULT_IMAGE = (
    "pytorch/pytorch:2.14.1-cuda13.0-cudnn9-runtime"
    "@sha256:3c0b174a1339193a5bcc4b37d737c9f5ca3c4782a2293d3888e4271367eddf44"
)
DEFAULT_VOLUME = "jubilee-v5-horizon-cache"
DEFAULT_MODEL_7B = "Qwen/Qwen2.5-7B-Instruct"
DEFAULT_MODEL_05B = "Qwen/Qwen2.5-0.5B"

_EXPECTED_STAGES = (
    "stage11a_precision_banded_accrual_and_toeplitz",
    "stage11b_byzantine_private_revocable_sv_pooling",
    "stage11c_omitted_sibling_store_and_covering_router",
    "stage11d_fractional_cover_firewall_and_port_transport",
    "stage11e_compilation_feasibility_and_two_world_audit",
)


def _require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def _is_lower_hex(s: Any, n: int) -> bool:
    return isinstance(s, str) and len(s) == n and all(c in "0123456789abcdef" for c in s)


def verify_envelope_offline(
    envelope: Dict[str, Any],
    manifest: Dict[str, Any],
    expected_tree_sha: str,
    *,
    expected_public_key_hex: str,
    expected_signing_mode: Optional[str] = None,
) -> Dict[str, Any]:
    from jubilee_ai._ed25519 import ed25519_is_valid_public_key, ed25519_verify
    from jubilee_ai.audit_ledger import canonical_json_bytes, sha256_bytes

    _require(isinstance(envelope, dict), "envelope must be a dict")
    _require(_is_lower_hex(expected_public_key_hex, 64), "expected_public_key_hex must be 64 lowercase hex chars")
    payload = envelope.get("payload")
    _require(isinstance(payload, dict), "payload must be a dict")
    payload_bytes = canonical_json_bytes(payload)
    payload_sha = sha256_bytes(payload_bytes)
    _require(
        _is_lower_hex(envelope.get("canonical_payload_sha256"), 64)
        and hmac.compare_digest(payload_sha, envelope["canonical_payload_sha256"]),
        "canonical_payload_sha256 mismatch",
    )
    manifest_sha = sha256_bytes(canonical_json_bytes(manifest))
    _require(
        _is_lower_hex(payload.get("manifest_sha256"), 64)
        and hmac.compare_digest(manifest_sha, payload["manifest_sha256"]),
        "manifest_sha256 mismatch",
    )
    _require(
        _is_lower_hex(expected_tree_sha, 64)
        and _is_lower_hex(payload.get("engine_source_tree_sha256"), 64)
        and hmac.compare_digest(payload["engine_source_tree_sha256"], expected_tree_sha),
        f"engine_source_tree_sha256 mismatch: remote={payload.get('engine_source_tree_sha256')} local={expected_tree_sha}",
    )
    stages = payload.get("stages")
    _require(isinstance(stages, dict) and all(k in stages for k in _EXPECTED_STAGES), "missing required Stage-11 keys")
    valid_statuses = ("PASS", "FAIL", "KILLED")
    for k, sv in stages.items():
        _require(isinstance(sv, dict) and sv.get("status") in valid_statuses, f"invalid stage record or status for {k!r}")
    all_stages_passed = payload.get("all_stages_passed")
    _require(isinstance(all_stages_passed, bool), "all_stages_passed must be a strict bool")
    derived_all_passed = all(stages[k].get("status") == "PASS" for k in _EXPECTED_STAGES) and all(
        sv.get("status") == "PASS" for sv in stages.values()
    )
    _require(
        all_stages_passed is derived_all_passed,
        f"all_stages_passed ({all_stages_passed!r}) disagrees with per-stage statuses ({derived_all_passed!r})",
    )
    if expected_signing_mode is not None:
        _require(envelope.get("signing_mode") == expected_signing_mode, "signing_mode mismatch")

    pk_hex = envelope.get("ed25519_public_key_hex")
    sig_hex = envelope.get("ed25519_signature_hex")
    _require(_is_lower_hex(pk_hex, 64), "ed25519_public_key_hex invalid")
    _require(_is_lower_hex(sig_hex, 128), "ed25519_signature_hex invalid")
    _require(hmac.compare_digest(pk_hex, expected_public_key_hex), "Ed25519 public key mismatch")

    pk = bytes.fromhex(pk_hex)
    sig = bytes.fromhex(sig_hex)
    _require(ed25519_is_valid_public_key(pk), "invalid Ed25519 public key")
    _require(ed25519_verify(pk, payload_bytes, sig), "Ed25519 signature verification FAILED")
    return {
        "canonical_payload_sha256": payload_sha,
        "manifest_sha256": manifest_sha,
        "engine_source_tree_sha256_matched": True,
        "ed25519_verified_offline": True,
        "pinned_public_key_matched": True,
        "all_stages_passed": all_stages_passed,
    }


def _remote_run_a100(model_7b: str, model_05b: str) -> Dict[str, Any]:
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    if "/root" not in sys.path:
        sys.path.insert(0, "/root")
    import experiment_v100_planetary_scale_gpu as bench

    return bench.run_benchmark(live_cuda=True, model_7b=model_7b, model_05b=model_05b, cache_dir=None)


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Jubilee AI v10.0.0 — Stage-11 Planetary Scale Launcher")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run-cpu", action="store_true", help="Run all 5 Stage-11 checks offline on local CPU.")
    mode.add_argument("--live-a100", action="store_true", help="Run live NVIDIA A100 Stage-11 gauntlet on Modal.")
    parser.add_argument("--model-7b", default=DEFAULT_MODEL_7B, help="Primary 7B HF model ID.")
    parser.add_argument("--model-05b", default=DEFAULT_MODEL_05B, help="Secondary 0.5B HF model ID.")
    parser.add_argument("--volume", default=DEFAULT_VOLUME, help="Persistent Modal cache volume name.")
    parser.add_argument(
        "--out-dir",
        default=str(HERE / "v10_gpu_outputs"),
        help="Output directory for signed Stage-11 receipt & manifest.",
    )
    args = parser.parse_args(argv)

    from experiment_v100_planetary_scale_gpu import compute_engine_source_tree_sha256, run_benchmark
    from jubilee_ai._ed25519 import ed25519_public_key

    local_tree_sha = compute_engine_source_tree_sha256(SRC_DIR)
    out_dir = Path(args.out_dir)

    if args.dry_run_cpu:
        res = run_benchmark(live_cuda=False)
        envelope = res["envelope"]
        manifest = res["manifest"]
        audit = verify_envelope_offline(
            envelope,
            manifest,
            local_tree_sha,
            expected_public_key_hex=envelope["ed25519_public_key_hex"],
        )
        print(
            json.dumps(
                {
                    "epistemic_tag": envelope["payload"]["epistemic_tag"],
                    "version": envelope["version"],
                    "all_stages_passed": envelope["payload"]["all_stages_passed"],
                    "stages": envelope["payload"]["stages"],
                    "offline_audit": audit,
                },
                indent=2,
            )
        )
        return 0 if audit["all_stages_passed"] else 1

    seed_b64 = os.environ.get("JUBILEE_V5_ROOT_SEED", "").strip()
    _require(bool(seed_b64), "Live A100 run requires 32-byte base64 JUBILEE_V5_ROOT_SEED env var.")
    raw_seed = base64.b64decode(seed_b64.encode("ascii"), validate=True)
    _require(len(raw_seed) == 32 and len(set(raw_seed)) >= 2, "JUBILEE_V5_ROOT_SEED must be 32 non-constant bytes.")
    expected_pk_hex = ed25519_public_key(raw_seed).hex()

    import modal  # type: ignore[import-not-found]

    app = modal.App("jubilee-v100-stage11-planetary-scale")
    vol = modal.Volume.from_name(args.volume, create_if_missing=True)
    image = (
        modal.Image.from_registry(DEFAULT_IMAGE)
        .env({
            "PYTHONPATH": "/root",
            "PYTHONDONTWRITEBYTECODE": "1",
            "OPENBLAS_NUM_THREADS": "1",
            "OMP_NUM_THREADS": "1",
            "HF_HOME": "/cache/hf_home",
            "CUBLAS_WORKSPACE_CONFIG": ":4096:8",
        })
        .run_commands(
            "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
            "if test -x \"$py\" && \"$py\" -c 'import torch'; then "
            "\"$py\" -m pip install --break-system-packages --no-cache-dir transformers safetensors huggingface_hub accelerate; "
            "break; fi; done"
        )
        .add_local_dir(
            str(SRC_DIR / "jubilee_ai"),
            remote_path="/root/jubilee_ai",
            ignore=["__pycache__", "*.pyc", "*.pyo"],
        )
        .add_local_file(
            str(HERE / "experiment_v100_planetary_scale_gpu.py"),
            remote_path="/root/experiment_v100_planetary_scale_gpu.py",
        )
        .add_local_file(
            str(HERE / "run_v100_planetary_scale_modal.py"),
            remote_path="/root/run_v100_planetary_scale_modal.py",
        )
    )
    secret = modal.Secret.from_dict({"JUBILEE_V5_ROOT_SEED": seed_b64})

    remote_fn = app.function(
        gpu="A100-40GB",
        image=image,
        volumes={"/cache": vol},
        secrets=[secret],
        timeout=1800,
    )(_remote_run_a100)

    with app.run():
        res = remote_fn.remote(args.model_7b, args.model_05b)

    envelope = res["envelope"]
    manifest = res["manifest"]
    audit = verify_envelope_offline(
        envelope,
        manifest,
        local_tree_sha,
        expected_public_key_hex=expected_pk_hex,
        expected_signing_mode="ENV_PROVIDED",
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    receipt_p = out_dir / "v100_stage11_planetary_scale_a100_receipt.json"
    manifest_p = out_dir / "v100_stage11_planetary_scale_a100_manifest.json"
    receipt_p.write_bytes((json.dumps(envelope, indent=2) + "\n").encode("utf-8"))
    manifest_p.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))

    print(
        json.dumps(
            {
                "version": envelope["version"],
                "epistemic_tag": envelope["payload"]["epistemic_tag"],
                "signing_mode": envelope["signing_mode"],
                "ed25519_public_key_hex": envelope["ed25519_public_key_hex"],
                "hardware": envelope["payload"]["hardware"],
                "peak_vram_gb": envelope["payload"]["peak_vram_gb"],
                "total_elapsed_seconds": envelope["payload"]["total_elapsed_seconds"],
                "all_stages_passed": envelope["payload"]["all_stages_passed"],
                "stages": envelope["payload"]["stages"],
                "offline_audit": audit,
                "saved_files": [str(receipt_p), str(manifest_p)],
            },
            indent=2,
        )
    )
    return 0 if audit["all_stages_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
