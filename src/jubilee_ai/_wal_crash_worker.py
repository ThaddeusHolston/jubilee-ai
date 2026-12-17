"""Child process worker for real OS `SIGKILL` / `TerminateProcess` C.6 Atomic WAL
Crash-Cut certification (`run_sigkill_wal_crash_harness`).

Loads the ACTUAL production `audit_ledger.py` module directly (avoiding `jubilee_ai.__init__`
and eager NumPy imports for fast subprocess startup) so the protected arm exercises the real
`TwoWorldLedger.load()`, `TwoWorldLedger.enroll_skill()`, and `AtomicWALStore.commit_image()`
code paths with zero schema drift.

Fairness invariants between protected (`atomic`) and control (`unatomic_control`) arms:
  - BOTH arms signal `READY <pid>` strictly BEFORE entering their write loops (never after
    partially overwriting `state.bin`).
  - BOTH arms use ZERO artificial `time.sleep()` delays inside their write loops.
  - BOTH arms write matched payload sizes and emit `BEGIN <tx>` / `COMMITTED <tx>` markers
    (atomic arm) so the parent harness genuinely audits `lost_committed_txns` and
    `uncommitted_leaks`.
"""

from __future__ import annotations

import importlib.util
import os
import sys
from pathlib import Path
from typing import Any, List


def _load_production_audit_ledger() -> Any:
    """Import production `audit_ledger.py` directly without triggering eager NumPy imports."""
    ledger_path = Path(__file__).with_name("audit_ledger.py")
    spec = importlib.util.spec_from_file_location("_jubilee_prod_audit_ledger", str(ledger_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load production audit_ledger.py from {ledger_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def _run_atomic_ledger_writer(
    work_dir: Path,
    max_txns: int,
    pad_bytes: int,
    root_seed: str,
) -> int:
    al = _load_production_audit_ledger()
    root = al.RootCredential.from_seed(root_seed.encode("utf-8"))
    # Use wal_checkpoint_interval=16 so max_txns=60 genuinely crosses multiple periodic
    # events.wal -> state.bin compactions under real OS SIGKILL (VF-0047 / W01-A03-F07).
    ledger = al.TwoWorldLedger.load(work_dir, root_credential=root, wal_checkpoint_interval=16)

    # Signal readiness strictly BEFORE starting the commit loop
    sys.stdout.write(f"READY {os.getpid()}\n")
    sys.stdout.flush()

    pad_str = "x" * max(0, pad_bytes)
    for step in range(max_txns):
        next_epoch = int(ledger._tx_counter) + 1
        sid = f"sigkill_skill_{next_epoch}_{step}"
        payload_sha = al.sha256_bytes(f"{sid}:{next_epoch}".encode("utf-8"))

        # Emit BEGIN before entering real TwoWorldLedger.enroll_skill -> AtomicWALStore.commit_image
        sys.stdout.write(f"BEGIN {next_epoch}\n")
        sys.stdout.flush()

        admitted, _reason, _ev = ledger.enroll_skill(
            sid,
            payload_sha,
            metadata={"pad": pad_str},
        )
        if not admitted:
            return 3

        # Emit COMMITTED strictly AFTER commit_image() has returned cleanly
        sys.stdout.write(f"COMMITTED {int(ledger._tx_counter)}\n")
        sys.stdout.flush()

    return 0


def _run_unatomic_control_writer(work_dir: Path, max_txns: int, payload_bytes: int) -> int:
    """Fair adversarial positive control: writes directly in-place to `state.bin` across
    flushed 4 KiB chunks without WAL or atomic rename.

    Signals `READY <pid>` strictly BEFORE entering the write loop and uses ZERO artificial
    `time.sleep()` delays.
    """
    al = _load_production_audit_ledger()
    state_path = work_dir / "state.bin"
    chunk_size = 4096
    # Prebuild two distinct valid framed images before signaling READY
    imgs = [
        al.AtomicWALStore.encode_image(step, bytes([((step * 37) + 17) & 0xFF]) * payload_bytes)
        for step in (1, 2)
    ]

    # Open handle before signaling READY, WITHOUT writing any bytes yet (state.bin stays 100% intact at READY!)
    with open(state_path, "r+b") as f:
        sys.stdout.write(f"READY {os.getpid()}\n")
        sys.stdout.flush()
        for step in range(max_txns):
            img = imgs[step & 1]
            f.seek(0)
            for off in range(0, len(img), chunk_size):
                f.write(img[off : off + chunk_size])
                f.flush()
    return 0


def main(argv: List[str]) -> int:
    if len(argv) < 3:
        sys.stderr.write(
            "Usage: python _wal_crash_worker.py <atomic|unatomic_control> <work_dir> [max_txns] [pad_bytes] [root_seed]\n"
        )
        return 2
    mode = argv[1]
    work_dir = Path(argv[2])
    max_txns = int(argv[3]) if len(argv) > 3 else 60
    pad_bytes = int(argv[4]) if len(argv) > 4 else 65536
    root_seed = argv[5] if len(argv) > 5 else "sigkill_default_root"
    if mode == "atomic":
        return _run_atomic_ledger_writer(
            work_dir,
            max_txns=max_txns,
            pad_bytes=pad_bytes,
            root_seed=root_seed,
        )
    if mode == "unatomic_control":
        return _run_unatomic_control_writer(
            work_dir,
            max_txns=max_txns,
            payload_bytes=max(pad_bytes, 65536),
        )
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
