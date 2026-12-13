"""Backwards-compatibility shim for `jubilee_ai.data_plane`."""

import jubilee_ai.data_plane as _mod
from jubilee_ai.data_plane import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
