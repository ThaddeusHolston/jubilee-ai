"""Backwards-compatibility shim for `jubilee_ai.silicon`."""

import jubilee_ai.silicon as _mod
from jubilee_ai.silicon import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
