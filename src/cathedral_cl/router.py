"""Backwards-compatibility shim for `jubilee_ai.router`."""

import jubilee_ai.router as _mod
from jubilee_ai.router import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
