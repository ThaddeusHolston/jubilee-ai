"""Backwards-compatibility shim for `jubilee_ai.hf_wrapper`."""

import jubilee_ai.hf_wrapper as _mod
from jubilee_ai.hf_wrapper import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
