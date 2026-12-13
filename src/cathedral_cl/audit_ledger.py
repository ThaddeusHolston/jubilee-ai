"""Backwards-compatibility shim for `jubilee_ai.audit_ledger`."""

import jubilee_ai.audit_ledger as _mod
from jubilee_ai.audit_ledger import *  # noqa: F401,F403

def __getattr__(name: str):
    return getattr(_mod, name)
