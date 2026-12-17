"""Unified Epoch-Stamped Serving Projection & Pickle-Safe Read-Only Views (`Package 2A`).

Provides:
  - `ReadOnlyMap[K, V]`: pickle-safe, `copy.deepcopy`-safe immutable `Mapping` proxy that blocks
    in-place item mutation (`__setitem__`, `__delitem__`, `.pop`, `.clear`, `.update`) on published
    RCU snapshots (`VF-0239`) while behaving like a normal mapping for readers.
  - `TwoWorldProjection`: immutable, epoch-stamped `D_audit ->> D_serve` serving manifest binding
    `(epoch, authority_tip, schema_version, policy_digest, survivor_digest, active_skill_ids)` so
    every serving path, cache fill, and audit check validates against one authoritative generation.
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
import types
from typing import Any, Dict, Generic, Iterable, Optional, Tuple, TypeVar

import numpy as np

from ._guards import require_strict_int, require_utf8_str
from .audit_ledger import canonical_json_bytes, sha256_bytes

K = TypeVar("K")
V = TypeVar("V")


def freeze_ndarray_immutable(arr: np.ndarray) -> np.ndarray:
    """Return an `np.ndarray` backed by immutable Python `bytes` so even `arr.setflags(write=True)` raises ValueError."""
    raw = np.asarray(arr)
    if raw.dtype.hasobject:
        raise ValueError(
            "freeze_ndarray_immutable forbids object-dtype arrays (cannot guarantee immutable bytes backing)."
        )
    orig_shape = raw.shape
    c_arr = np.array(raw, copy=True, order="C")
    raw_bytes = c_arr.tobytes()
    view = np.frombuffer(raw_bytes, dtype=c_arr.dtype).reshape(orig_shape)
    return view


class ReadOnlyMap(Mapping[K, V], Generic[K, V]):
    """Pickle-safe (protocols 0..5) deeply-immutable mapping view over a `MappingProxyType` (`VF-0239`)."""

    __slots__ = ("_proxy",)

    def __init__(self, data: Optional[Mapping[K, V] | Iterable[Tuple[K, V]]] = None) -> None:
        if data is None:
            raw: Dict[K, V] = {}
        elif isinstance(data, ReadOnlyMap):
            raw = dict(data._proxy)
        elif isinstance(data, Mapping):
            raw = dict(data)
        else:
            raw = dict(data)
        object.__setattr__(self, "_proxy", types.MappingProxyType(raw))

    def __getitem__(self, key: K) -> V:
        return self._proxy[key]

    def __iter__(self) -> Iterator[K]:
        return iter(self._proxy)

    def __len__(self) -> int:
        return len(self._proxy)

    def __contains__(self, key: object) -> bool:
        return key in self._proxy

    def __repr__(self) -> str:
        return f"ReadOnlyMap({dict(self._proxy)!r})"

    def __eq__(self, other: object) -> bool:
        if isinstance(other, ReadOnlyMap):
            return dict(self._proxy) == dict(other._proxy)
        if isinstance(other, Mapping):
            return dict(self._proxy) == dict(other)
        return NotImplemented

    def copy(self) -> Dict[K, V]:
        """Return a fresh mutable dict copy (never exposes internal proxy storage)."""
        return dict(self._proxy)

    def __setattr__(self, name: str, value: Any) -> None:
        raise TypeError("ReadOnlyMap is immutable; published RCU snapshots cannot be mutated.")

    def __delattr__(self, name: str) -> None:
        raise TypeError("ReadOnlyMap is immutable; published RCU snapshots cannot be mutated.")

    def __reduce__(self) -> Tuple[Any, Tuple[Tuple[Tuple[K, V], ...]]]:
        """Protocol 0..5 safe reconstruction (works identically for empty and non-empty maps!)."""
        return (ReadOnlyMap, (tuple(self._proxy.items()),))


def freeze_map(mapping: Optional[Mapping[K, V]]) -> ReadOnlyMap[K, V]:
    """Return a `ReadOnlyMap` snapshot over `mapping` (empty if `None`)."""
    if isinstance(mapping, ReadOnlyMap):
        return mapping
    return ReadOnlyMap(mapping)


@dataclass(frozen=True)
class TwoWorldProjection:
    """Epoch-stamped immutable `D_audit ->> D_serve` serving projection (`Package 2A`)."""

    epoch: int
    authority_tip: str
    schema_version: str
    policy_digest: str
    survivor_digest: str
    active_skill_ids: Tuple[str, ...]
    extra_planes_digest: str = ""

    def __post_init__(self) -> None:
        ep = require_strict_int(self.epoch, "TwoWorldProjection.epoch", min_value=0)
        tip = require_utf8_str(self.authority_tip, "TwoWorldProjection.authority_tip", allow_empty=False)
        sv = require_utf8_str(self.schema_version, "TwoWorldProjection.schema_version", allow_empty=False)
        pd = require_utf8_str(self.policy_digest, "TwoWorldProjection.policy_digest", allow_empty=False)
        sd = require_utf8_str(self.survivor_digest, "TwoWorldProjection.survivor_digest", allow_empty=False)
        epd = require_utf8_str(self.extra_planes_digest, "TwoWorldProjection.extra_planes_digest", allow_empty=True)
        if isinstance(self.active_skill_ids, (str, bytes, bytearray)):
            raise TypeError("active_skill_ids must be an iterable of skill_id strings, not bare text/bytes.")
        sids = tuple(
            sorted(dict.fromkeys(require_utf8_str(s, "active_skill_ids[]", allow_empty=False) for s in self.active_skill_ids))
        )
        object.__setattr__(self, "epoch", ep)
        object.__setattr__(self, "authority_tip", tip)
        object.__setattr__(self, "schema_version", sv)
        object.__setattr__(self, "policy_digest", pd)
        object.__setattr__(self, "survivor_digest", sd)
        object.__setattr__(self, "active_skill_ids", sids)
        object.__setattr__(self, "extra_planes_digest", epd)

    def projection_digest(self) -> str:
        """Collision-free SHA-256 over the immutable projection fields."""
        payload: Dict[str, Any] = {
            "schema_version": self.schema_version,
            "epoch": self.epoch,
            "authority_tip": self.authority_tip,
            "policy_digest": self.policy_digest,
            "survivor_digest": self.survivor_digest,
            "active_skill_ids": list(self.active_skill_ids),
        }
        if self.extra_planes_digest:
            payload["extra_planes_digest"] = self.extra_planes_digest
        return sha256_bytes(canonical_json_bytes(payload))
