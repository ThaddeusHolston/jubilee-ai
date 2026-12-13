"""Backwards-compatibility shim for `jubilee_ai.cli`."""

from jubilee_ai.cli import *  # noqa: F401,F403
from jubilee_ai.cli import _demo_skill_datasets, main, run_full_5plane_verification  # noqa: F401

if __name__ == "__main__":
    raise SystemExit(main())
