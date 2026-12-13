"""Backwards-compatibility shim for `jubilee_ai.kleisli`."""

import jubilee_ai.kleisli as _mod
from jubilee_ai.kleisli import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
