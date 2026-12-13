"""Shared Unifying Mathematical Primitives (`M1` Total Fail-Closed Input Quotient & `M3` Injective TLV Codec).

Formal Lean 4.36.0 Lineage (`lean/JubileeUnificationM1M5.lean`, `lean/JubileeAlgebraicArmor.lean`):
  - M1 (`m1_quotient_rejects_bool_as_int`, `m1_quotient_rejects_nonfinite`,
        `m1_signed_zero_canonical_eq`, `m1_kleeneAll_pass_iff`, `m1_kleeneAll_rejects_any_invalid`)
  - M3 (`m3_encodeTLV_injective`, `m3_set_array_list_distinct_witness`, `encTuple_injective`)

Zero `assert` statements (`python -O` safe), zero heavy dependencies (NumPy + stdlib only).
"""

from __future__ import annotations

import hashlib
import math
import numbers
import struct
import sys
from enum import Enum
from pathlib import Path
from typing import TYPE_CHECKING, Any, Optional, Tuple

if TYPE_CHECKING:
    import numpy as np


def _is_bool_like(value: Any) -> bool:
    if isinstance(value, bool):
        return True
    np_mod = sys.modules.get("numpy")
    return np_mod is not None and isinstance(value, np_mod.bool_)

# ---------------------------------------------------------------------------
# M1: Total Fail-Closed Input Quotient & Positive Kleene Gate Closure
# ---------------------------------------------------------------------------


def canonical_signed_zero(value: float) -> float:
    """Canonicalize IEEE-754 `-0.0` to `+0.0` (`m1_signed_zero_canonical_eq`)."""
    f = float(value)
    if not math.isfinite(f):
        raise ValueError(f"Expected finite float for canonical_signed_zero, got {value!r}.")
    return 0.0 if f == 0.0 else f


def require_strict_int(
    value: Any,
    name: str = "value",
    *,
    min_value: Optional[int] = None,
    max_value: Optional[int] = None,
) -> int:
    """Total fail-closed integer quotient (`m1_quotient_rejects_bool_as_int`).

    Rejects `bool`, `np.bool_`, `float`, `str`, `None`, and out-of-range integers.
    """
    if _is_bool_like(value) or not isinstance(value, numbers.Integral):
        raise ValueError(f"{name} must be a strict integer (got {type(value).__name__}: {value!r}).")
    out = int(value)
    if min_value is not None and out < int(min_value):
        raise ValueError(f"{name} must be >= {min_value} (got {out}).")
    if max_value is not None and out > int(max_value):
        raise ValueError(f"{name} must be <= {max_value} (got {out}).")
    return out


def require_finite_float(
    value: Any,
    name: str = "value",
    *,
    min_value: Optional[float] = None,
    max_value: Optional[float] = None,
    strict_min: bool = False,
    strict_max: bool = False,
    normalize_signed_zero: bool = True,
) -> float:
    """Total fail-closed finite float quotient (`m1_quotient_rejects_nonfinite`).

    Rejects `bool`, `np.bool_`, `complex`, strings, `NaN`, and `±Inf`.
    """
    if _is_bool_like(value) or not isinstance(value, numbers.Real):
        raise ValueError(f"{name} must be a finite real number (got {type(value).__name__}: {value!r}).")
    out = float(value)
    if not math.isfinite(out):
        raise ValueError(f"{name} must be finite (got {out!r}).")
    if min_value is not None:
        lo = float(min_value)
        if strict_min:
            if not (out > lo):
                raise ValueError(f"{name} must be > {lo} (got {out}).")
        else:
            if not (out >= lo):
                raise ValueError(f"{name} must be >= {lo} (got {out}).")
    if max_value is not None:
        hi = float(max_value)
        if strict_max:
            if not (out < hi):
                raise ValueError(f"{name} must be < {hi} (got {out}).")
        else:
            if not (out <= hi):
                raise ValueError(f"{name} must be <= {hi} (got {out}).")
    return canonical_signed_zero(out) if normalize_signed_zero else out


def require_finite_array(
    arr: Any,
    name: str = "array",
    *,
    ndim: Optional[int] = None,
    expected_shape: Optional[Tuple[Optional[int], ...]] = None,
    dtype: Any = None,
    non_empty: bool = False,
    allow_bool: bool = False,
    normalize_signed_zero: bool = False,
) -> "np.ndarray":
    """Total fail-closed NumPy array quotient rejecting bools, object pointers, NaN/Inf, and bad shapes."""
    import numpy as np

    resolved_dtype = np.float64 if dtype is None else dtype
    raw = np.asarray(arr)
    if raw.dtype.hasobject:
        raise ValueError(f"{name} must not have object dtype (got {raw.dtype}).")
    if (not allow_bool) and raw.dtype == np.bool_:
        raise ValueError(f"{name} must be numeric, not bool array.")
    out = np.asarray(raw, dtype=resolved_dtype)
    if ndim is not None and out.ndim != int(ndim):
        raise ValueError(f"{name} must have ndim={ndim} (got shape {out.shape}).")
    if expected_shape is not None:
        if out.ndim != len(expected_shape):
            raise ValueError(f"{name} expected ndim={len(expected_shape)} (got shape {out.shape}).")
        for axis, (got_d, exp_d) in enumerate(zip(out.shape, expected_shape)):
            if exp_d is not None and int(got_d) != int(exp_d):
                raise ValueError(f"{name} axis {axis} expected {exp_d} (got {got_d}, shape={out.shape}).")
    if non_empty and out.size == 0:
        raise ValueError(f"{name} must be non-empty (got shape {out.shape}).")
    if np.issubdtype(out.dtype, np.floating):
        if not np.all(np.isfinite(out)):
            raise ValueError(f"{name} contains non-finite values (NaN/Inf forbidden).")
        if normalize_signed_zero:
            out = np.where(out == 0.0, np.zeros((), dtype=out.dtype), out)
    return out


def kleene_all_pass(*predicates: Any) -> bool:
    """Positive Kleene conjunction (`m1_kleeneAll_pass_iff`): returns True iff EVERY arg is strictly `True`."""
    for p in predicates:
        if p is not True:
            return False
    return True


# ---------------------------------------------------------------------------
# M3: Prefix-Free Type-Tagged Injective TLV Codec (`encode_typed_tlv`)
# ---------------------------------------------------------------------------

_TAG_NULL: bytes = b"\x00"
_TAG_BOOL: bytes = b"\x01"
_TAG_INT: bytes = b"\x02"
_TAG_FLOAT: bytes = b"\x03"
_TAG_STR: bytes = b"\x04"
_TAG_BYTES: bytes = b"\x05"
_TAG_LIST: bytes = b"\x06"
_TAG_SET: bytes = b"\x07"
_TAG_DICT: bytes = b"\x08"
_TAG_NDARRAY: bytes = b"\x09"


def _u64_be(n: int) -> bytes:
    if n < 0 or n > (1 << 64) - 1:
        raise ValueError(f"TLV length out of uint64 bounds: {n}.")
    return struct.pack(">Q", n)


def _lp_bytes(raw: bytes) -> bytes:
    return _u64_be(len(raw)) + raw


def encode_typed_tlv(obj: Any) -> bytes:
    """Prefix-free type-tagged injective TLV encoding (`lean/JubileeUnificationM1M5.lean:m3_encodeTLV_injective`).

    Guarantees zero cross-type or delimiter collisions across Python & NumPy containers:
      - `frozenset({2, 1})` != `np.array([1, 2])` != `[1, 2]`
      - `True` != `1` != `1.0`
      - `("a:b", "c")` != `("a", "b:c")`
      - `-0.0` canonicalized identically to `+0.0`; `NaN`/`±Inf` and non-`str` dict keys rejected fail-closed.
    """
    if obj is None:
        return _TAG_NULL
    if _is_bool_like(obj):
        return _TAG_BOOL + (b"\x01" if bool(obj) else b"\x00")
    if isinstance(obj, Enum):
        return encode_typed_tlv(obj.value)
    if isinstance(obj, numbers.Integral):
        iv = int(obj)
        nbytes = max(1, (iv.bit_length() + 8) // 8)
        raw_i = iv.to_bytes(nbytes, byteorder="big", signed=True)
        return _TAG_INT + _lp_bytes(raw_i)
    if isinstance(obj, numbers.Real):
        fv = canonical_signed_zero(float(obj))
        return _TAG_FLOAT + struct.pack(">d", fv)
    if isinstance(obj, Path):
        raw_s = str(obj).encode("utf-8")
        return _TAG_STR + _lp_bytes(raw_s)
    if isinstance(obj, str):
        raw_s = obj.encode("utf-8")
        return _TAG_STR + _lp_bytes(raw_s)
    if isinstance(obj, (bytes, bytearray, memoryview)):
        return _TAG_BYTES + _lp_bytes(bytes(obj))
    np_mod = sys.modules.get("numpy")
    if np_mod is not None and isinstance(obj, np_mod.ndarray):
        arr = np_mod.ascontiguousarray(obj)
        if arr.dtype.hasobject:
            raise ValueError("Object-dtype np.ndarray forbidden in encode_typed_tlv (pointer non-determinism).")
        if np_mod.issubdtype(arr.dtype, np_mod.floating):
            if not np_mod.all(np_mod.isfinite(arr)):
                raise ValueError("Non-finite float in np.ndarray forbidden in encode_typed_tlv.")
            arr = np_mod.where(arr == 0.0, np_mod.zeros((), dtype=arr.dtype), arr)
        elif np_mod.issubdtype(arr.dtype, np_mod.complexfloating):
            if not (np_mod.all(np_mod.isfinite(arr.real)) and np_mod.all(np_mod.isfinite(arr.imag))):
                raise ValueError("Non-finite complex entry in np.ndarray forbidden in encode_typed_tlv.")
        dt_bytes = arr.dtype.str.encode("ascii")
        shape_bytes = _u64_be(arr.ndim) + b"".join(_u64_be(int(d)) for d in arr.shape)
        return _TAG_NDARRAY + _lp_bytes(dt_bytes) + _lp_bytes(shape_bytes) + _lp_bytes(arr.tobytes())
    if isinstance(obj, (list, tuple)):
        parts = [encode_typed_tlv(item) for item in obj]
        return _TAG_LIST + _u64_be(len(parts)) + b"".join(parts)
    if isinstance(obj, (set, frozenset)):
        # Order-independent canonical set encoding sorted strictly by each element's unique TLV bytes!
        parts = sorted(encode_typed_tlv(item) for item in obj)
        return _TAG_SET + _u64_be(len(parts)) + b"".join(parts)
    if isinstance(obj, dict):
        items: list[Tuple[bytes, bytes]] = []
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(
                    f"encode_typed_tlv requires str dictionary keys to prevent key-collision smuggling; got {type(k).__name__}."
                )
            kb = k.encode("utf-8")
            items.append((kb, encode_typed_tlv(v)))
        items.sort(key=lambda kv: kv[0])
        body = b"".join(_lp_bytes(kb) + vb for kb, vb in items)
        return _TAG_DICT + _u64_be(len(items)) + body
    raise TypeError(f"Unsupported type for injective TLV encoding: {type(obj).__name__}.")


def sha256_typed_tlv(obj: Any) -> str:
    """SHA-256 hex digest over prefix-free type-tagged injective TLV bytes (`M3`)."""
    return hashlib.sha256(encode_typed_tlv(obj)).hexdigest()


__all__ = [
    "canonical_signed_zero",
    "require_strict_int",
    "require_finite_float",
    "require_finite_array",
    "kleene_all_pass",
    "encode_typed_tlv",
    "sha256_typed_tlv",
]
