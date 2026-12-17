"""Jubilee AI v5.1 — Modal NVIDIA A100 Launcher for Stage 6:
  - Stage 6A: High-Res 224x224 Fine-Grained Vision CIL (Flowers102, 100 classes, ViT-B/16, 0 replay)
  - Stage 6B: 50-Task Open-Ended Generative Coding / Math / JSON / Bitemporal / Safety LLM Stream (Qwen2.5-7B-Instruct)
  - Stage 6C: v6.0 Consented Epoch-k Representation Evolution (Qwen2.5-0.5B) + Lean-Verifiable ExecWitness Traces

Reuses persistent `jubilee-v5-horizon-cache` volume (Qwen2.5-7B-Instruct & Qwen2.5-0.5B already cached!).
Exports live Stage 6B and Stage 6C `ExecWitness` trace files directly to `benchmarks/v5_gpu_outputs/`
for offline verification via `lean --run lean/JubileeExecWitnessVerifier.lean <trace.txt>`.
Zero `assert` statements (`python -O -B` safe). Zero personal machine paths.
"""

from __future__ import annotations

import argparse
import base64
import json
import os
from pathlib import Path
import sys
import tempfile
from typing import Any, Dict, Optional, Sequence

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
DEFAULT_SMALL_MODEL = "Qwen/Qwen2.5-0.5B"
DEFAULT_LARGE_MODEL = "Qwen/Qwen2.5-7B-Instruct"
DEFAULT_SEEDS = "42,101,2026,7777,31415"


def _require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


_EXPECTED_STAGES = (
    "stage6a_flowers102_vitb16_100class_cil",
    "stage6b_50task_generative_llm_and_lean_witness",
    "stage6c_v6_consented_epoch_evolution",
)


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
    import hmac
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
    _require(isinstance(stages, dict) and all(k in stages for k in _EXPECTED_STAGES), "missing required Stage 6 keys")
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
    _require(_is_lower_hex(pk_hex, 64), "ed25519_public_key_hex must be 64 lowercase hex chars")
    _require(_is_lower_hex(sig_hex, 128), "ed25519_signature_hex must be 128 lowercase hex chars")
    _require(hmac.compare_digest(pk_hex, expected_public_key_hex), "Ed25519 public key mismatch (pinned key required)")

    pk = bytes.fromhex(pk_hex)
    sig = bytes.fromhex(sig_hex)
    _require(ed25519_is_valid_public_key(pk), "invalid or small-order Ed25519 public key")
    _require(ed25519_verify(pk, payload_bytes, sig), "Ed25519 offline signature verification FAILED")
    return {
        "canonical_payload_sha256": payload_sha,
        "manifest_sha256": manifest_sha,
        "engine_source_tree_sha256_matched": True,
        "ed25519_verified_offline": True,
        "pinned_public_key_matched": True,
        "all_stages_passed": all_stages_passed,
    }


def _remote_run_a100(
    seeds: Sequence[int],
    small_model_id: str,
    large_model_id: str,
    volume_name: str,
) -> Dict[str, Any]:
    import modal
    import experiment_v51_scale_and_epoch_gpu as bench

    cache_dir = Path("/cache/v5_horizon")
    cache_dir.mkdir(parents=True, exist_ok=True)
    out_dir = Path("/tmp/jubilee_v51_stage6_out")
    out_dir.mkdir(parents=True, exist_ok=True)

    envelope = bench.run_benchmark(
        mode="gpu",
        seeds=list(seeds),
        small_model_id=small_model_id,
        large_model_id=large_model_id,
        out_dir=out_dir,
        cache_dir=cache_dir,
    )
    manifest = json.loads((out_dir / "v51_stage6_scale_epoch_manifest.json").read_text(encoding="utf-8"))
    trace_6b = (out_dir / "v51_stage6b_exec_witness_trace.txt").read_text(encoding="utf-8")
    trace_6c = (out_dir / "v51_stage6c_epoch_witness_trace.txt").read_text(encoding="utf-8")
    vol = modal.Volume.from_name(volume_name, create_if_missing=False)
    vol.commit()
    return {
        "envelope": envelope,
        "manifest": manifest,
        "trace_6b": trace_6b,
        "trace_6c": trace_6c,
    }


def _format_summary(envelope: Dict[str, Any], audit: Dict[str, Any]) -> Dict[str, Any]:
    p = envelope["payload"]
    return {
        "version": p["version"],
        "epistemic_tag": p["epistemic_tag"],
        "hardware": p["hardware"],
        "peak_vram_gb": p["peak_vram_gb"],
        "total_elapsed_seconds": p["total_elapsed_seconds"],
        "all_stages_passed": p["all_stages_passed"],
        "signing_mode": envelope["signing_mode"],
        "ed25519_public_key_hex": envelope["ed25519_public_key_hex"],
        "offline_audit": audit,
        "stages": p["stages"],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    mode_grp = ap.add_mutually_exclusive_group(required=True)
    mode_grp.add_argument("--dry-run-cpu", action="store_true", help="100% offline CPU dry-run (no Modal import)")
    mode_grp.add_argument("--live-a100", action="store_true", help="Run live NVIDIA A100 Stage 6 benchmark on Modal")
    ap.add_argument("--seeds", default=DEFAULT_SEEDS)
    ap.add_argument("--small-model", default=DEFAULT_SMALL_MODEL)
    ap.add_argument("--large-model", default=DEFAULT_LARGE_MODEL)
    ap.add_argument("--gpu", default="A100-40GB")
    ap.add_argument("--image", default=DEFAULT_IMAGE)
    ap.add_argument("--volume", default=DEFAULT_VOLUME)
    ap.add_argument("--out-dir", default=str(HERE / "v5_gpu_outputs"))
    ap.add_argument("--save-dry-traces-dir", default="", help="Optional dir to save dry-run Lean witness traces")
    args = ap.parse_args(argv)

    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    _require(len(seeds) >= 1, "at least one seed is required")

    import jubilee_ai as jai
    local_tree_sha = jai.compute_engine_source_tree_sha256()

    if args.dry_run_cpu:
        _require("modal" not in sys.modules, "modal must not be imported during --dry-run-cpu")
        import experiment_v51_scale_and_epoch_gpu as bench

        with tempfile.TemporaryDirectory(prefix="jubilee_v51_s6_cpu_dry_") as tmp:
            tmp_dir = Path(tmp)
            envelope = bench.run_benchmark(
                mode="cpu",
                seeds=seeds,
                small_model_id=args.small_model,
                large_model_id=args.large_model,
                out_dir=tmp_dir,
                cache_dir=None,
            )
            manifest = json.loads((tmp_dir / "v51_stage6_scale_epoch_manifest.json").read_text(encoding="utf-8"))
            if args.save_dry_traces_dir:
                dst = Path(args.save_dry_traces_dir)
                dst.mkdir(parents=True, exist_ok=True)
                for fn in ("v51_stage6b_exec_witness_trace.txt", "v51_stage6c_epoch_witness_trace.txt"):
                    (dst / fn).write_text((tmp_dir / fn).read_text(encoding="utf-8"), encoding="utf-8")
        import hashlib
        from jubilee_ai._ed25519 import ed25519_public_key
        env_b64_dry = os.environ.get("JUBILEE_V5_ROOT_SEED")
        dry_seed = base64.b64decode(env_b64_dry, validate=True) if env_b64_dry else hashlib.sha256(b"JUBILEE_V51_STAGE6_OFFLINE_CPU_DRYRUN_SEED").digest()
        audit = verify_envelope_offline(
            envelope, manifest, local_tree_sha, expected_public_key_hex=ed25519_public_key(dry_seed).hex()
        )
        _require("modal" not in sys.modules, "modal leaked during --dry-run-cpu")
        print(json.dumps(_format_summary(envelope, audit), indent=2, sort_keys=True))
        return 0 if audit["all_stages_passed"] else 1

    _require("@sha256:" in args.image, "OCI image must be pinned by @sha256 digest")
    env_seed_b64 = os.environ.get("JUBILEE_V5_ROOT_SEED")
    if not env_seed_b64:
        raise ValueError(
            "JUBILEE_V5_ROOT_SEED env var (base64 of 32 random bytes) is required for --live-a100 Ed25519 signing."
        )
    raw_seed = base64.b64decode(env_seed_b64, validate=True)
    _require(len(raw_seed) == 32 and len(set(raw_seed)) >= 2, "JUBILEE_V5_ROOT_SEED must decode to 32 non-degenerate bytes")
    from jubilee_ai._ed25519 import ed25519_public_key
    expected_pk_hex = ed25519_public_key(raw_seed).hex()

    import modal

    app = modal.App("jubilee-v51-stage6-scale-epoch-a100")
    vol = modal.Volume.from_name(args.volume, create_if_missing=True)
    seed_secret = modal.Secret.from_dict({"JUBILEE_V5_ROOT_SEED": env_seed_b64})

    img = (
        modal.Image.from_registry(args.image)
        .env({
            "PYTHONPATH": "/root",
            "PYTHONDONTWRITEBYTECODE": "1",
            "OPENBLAS_NUM_THREADS": "1",
            "OMP_NUM_THREADS": "1",
            "HF_HOME": "/cache/hf_home",
            "TORCH_HOME": "/cache/torch_home",
        })
        .run_commands(
            "for py in /opt/conda/bin/python /opt/venv/bin/python /opt/*/bin/python /usr/local/bin/python /usr/bin/python3; do "
            "if test -x \"$py\" && \"$py\" -c 'import torch'; then "
            "\"$py\" -m pip install --break-system-packages --no-cache-dir transformers safetensors huggingface_hub accelerate scipy; "
            "break; fi; done"
        )
        .add_local_dir(
            str(SRC_DIR / "jubilee_ai"),
            remote_path="/root/jubilee_ai",
            ignore=["__pycache__", "*.pyc", "*.pyo"],
        )
        .add_local_file(
            str(HERE / "experiment_v51_scale_and_epoch_gpu.py"),
            remote_path="/root/experiment_v51_scale_and_epoch_gpu.py",
        )
        .add_local_file(
            str(HERE / "run_v51_scale_and_epoch_modal.py"),
            remote_path="/root/run_v51_scale_and_epoch_modal.py",
        )
    )

    remote_fn = app.function(
        image=img,
        gpu=args.gpu,
        volumes={"/cache": vol},
        secrets=[seed_secret],
        timeout=3600,
    )(_remote_run_a100)

    with app.run():
        result = remote_fn.remote(seeds, args.small_model, args.large_model, args.volume)

    envelope = result["envelope"]
    manifest = result["manifest"]
    audit = verify_envelope_offline(
        envelope,
        manifest,
        local_tree_sha,
        expected_public_key_hex=expected_pk_hex,
        expected_signing_mode="ENV_PROVIDED",
    )

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    rec_path = out_dir / "v51_stage6_scale_epoch_a100_receipt.json"
    man_path = out_dir / "v51_stage6_scale_epoch_a100_manifest.json"
    t6b_path = out_dir / "v51_stage6b_exec_witness_trace.txt"
    t6c_path = out_dir / "v51_stage6c_epoch_witness_trace.txt"
    rec_path.write_bytes((json.dumps(envelope, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    man_path.write_bytes((json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    t6b_path.write_bytes(result["trace_6b"].encode("utf-8"))
    t6c_path.write_bytes(result["trace_6c"].encode("utf-8"))

    summary = _format_summary(envelope, audit)
    summary["saved_files"] = [str(rec_path), str(man_path), str(t6b_path), str(t6c_path)]
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if audit["all_stages_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
