"""Backwards-compatibility shim for `jubilee_ai.evidence`."""

import jubilee_ai.evidence as _mod
from jubilee_ai.evidence import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
