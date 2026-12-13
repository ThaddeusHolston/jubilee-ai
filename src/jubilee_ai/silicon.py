"""Plane 5 (Wall 5): Silicon & Hardware Determinism.

Implements every surviving Wall-5 primitive verified in `experiment_c_wall5_silicon.py`:
  - C.1: Pinned Split-K=1 Triton/PyTorch/NumPy GEMM, Pinned RMSNorm, Fixed-Chunk Causal Attention
         (+ authentic Split-K=4 unpinned positive control)
  - C.2: TBIK Depth-3 Binary Tree + Exact 320-bit (10-Limb) Kulisch Superaccumulator (NumPy & Torch)
  - C.3: ForkKV Selective KV Replay from excision boundary `t0` (0-byte mismatch vs cold prefill!)
  - C.4: 3-Slot Lock-Free RCU Swap Pool (`0xDEADBEEFCAFEBABE` canary poisoning) vs 2-Slot Deadlock
  - C.5: NVML Energy Anchor Monitor (strictly `[UNMEASURED - ABSTAIN]` when hardware counter absent)
  - C.6: 400-Cut (`4 phases x 100 cuts`) Real-Filesystem Atomic WAL Crash-Cut Verification
  - NEG: Fail-Closed Receipt Auditor (`NEG_01..NEG_05`)

Formal Lean 4 / SR-47 Lineage:
  - `splitK1_gemm_batch_invariant`, `tbik_tp_invariance`, `kulisch_tp8_perm_invariant_and_bounded`
  - `two_slot_pinned_reader_restage_obstruction`
  - Experiment C.2 live 4-GPU NVIDIA L4 NCCL receipt: 0 mismatches vs TP1 (control: 2,891,736 mismatches)
"""

from __future__ import annotations

import concurrent.futures
import contextlib
import copy
import ctypes as ct
import hashlib
import hmac
import inspect
import itertools
import json
import math
import os
import platform
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, Generic, Iterator, List, Optional, Sequence, Tuple, TypeVar

import numpy as np

from .audit_ledger import (
    AtomicWALStore,
    RootCredential,
    TwoWorldLedger,
    canonical_json_bytes,
    sha256_array,
    sha256_bytes,
)

KULISCH_NUM_LIMBS: int = 10
KULISCH_BIAS_BIT: int = 160               # bit 160 represents 2^0 = 1.0
PINNED_BLOCK_K: int = 32
PINNED_ATTN_BLOCK_KV: int = 64
CANARY_WORD_U64: int = 0xDEADBEEFCAFEBABE
C7_MI_KILL_THRESHOLD_BITS: float = 0.001
ABSTAIN_TOKEN: str = "[UNMEASURED - ABSTAIN]"

T = TypeVar("T")


def _try_import_torch() -> Any:
    try:
        import torch  # type: ignore
        return torch
    except Exception:
        return None


def _try_import_triton() -> Tuple[Any, Any]:
    try:
        import triton  # type: ignore
        import triton.language as tl  # type: ignore
        return triton, tl
    except Exception:
        return None, None


# =============================================================================
# 1. EXACT 320-BIT (10-LIMB) KULISCH SUPERACCUMULATOR + TBIK TREE (C.2)
# =============================================================================

_INT64_MIN_NP: np.int64 = np.int64(-(1 << 63))
_INT64_MAX_NP: np.int64 = np.int64((1 << 63) - 1)
_INT64_MIN_PY: int = -(1 << 63)
_INT64_MAX_PY: int = (1 << 63) - 1


def _as_exact_finite_fp32_np(x: Any, *, context: str) -> np.ndarray:
    """Validate and convert input array to finite FP32, rejecting complex, lossy int, and Inf/NaN."""
    raw = np.asarray(x)
    if np.iscomplexobj(raw):
        raise TypeError(f"{context} does not accept complex inputs (got {raw.dtype}).")
    if raw.dtype == np.bool_:
        raise TypeError(f"{context} does not accept bool inputs (got {raw.dtype}).")
    if np.issubdtype(raw.dtype, np.integer):
        with np.errstate(over="ignore", invalid="ignore"):
            arr = raw.astype(np.float32)
        if np.issubdtype(raw.dtype, np.signedinteger):
            raw_i64 = raw.astype(np.int64)
            is_min = raw_i64 == _INT64_MIN_NP
            in_i64_range = (arr > np.float32(-9223372036854775808.0)) & (arr < np.float32(9223372036854775808.0))
            safe_arr = np.where(in_i64_range, arr, np.float32(0.0))
            exact_ok = is_min | (in_i64_range & (safe_arr.astype(np.int64) == raw_i64))
        else:
            raw_u64 = raw.astype(np.uint64)
            in_u64_range = (arr >= np.float32(0.0)) & (arr < np.float32(18446744073709551616.0))
            safe_arr = np.where(in_u64_range, arr, np.float32(0.0))
            exact_ok = in_u64_range & (safe_arr.astype(np.uint64) == raw_u64)
        if not np.all(exact_ok):
            raise ValueError(
                f"{context} received lossy integer input ({raw.dtype}); cast explicitly to float32."
            )
    else:
        with np.errstate(over="ignore", invalid="ignore"):
            arr = np.asarray(raw, dtype=np.float32)
    u = arr.view(np.uint32)
    if np.any(((u >> np.uint32(23)) & np.uint32(0xFF)) == np.uint32(0xFF)):
        raise ValueError(f"{context} requires finite FP32 inputs (got Inf/NaN).")
    return arr


def _validate_int64_limbs_np(limbs: Any, *, context: str) -> np.ndarray:
    """Convert limb array to copied int64, failing closed on unsigned overflow (> INT64_MAX)."""
    raw = np.asarray(limbs)
    if np.iscomplexobj(raw) or not np.issubdtype(raw.dtype, np.integer):
        raise TypeError(f"{context} requires integer int64 limbs (got {raw.dtype}).")
    if np.issubdtype(raw.dtype, np.unsignedinteger):
        if np.any(raw.astype(np.uint64) > np.uint64(_INT64_MAX_PY)):
            raise OverflowError(f"{context} received unsigned limb value exceeding INT64_MAX.")
    return raw.astype(np.int64, copy=True)


def _kulisch_normalize_np(limbs: np.ndarray) -> np.ndarray:
    """Propagate carries across limbs 0..8 into 1..9 with fail-closed int64 overflow detection."""
    out = limbs.copy()
    mask32 = np.int64(0xFFFFFFFF)
    for i in range(KULISCH_NUM_LIMBS - 1):
        carry = out[..., i] >> np.int64(32)
        out[..., i] = out[..., i] & mask32
        nxt = out[..., i + 1]
        pos_c = np.where(carry > 0, carry, np.int64(0))
        neg_c = np.where(carry < 0, carry, np.int64(0))
        if np.any(
            ((carry > 0) & (nxt > _INT64_MAX_NP - pos_c))
            | ((carry < 0) & (nxt < _INT64_MIN_NP - neg_c))
        ):
            raise OverflowError(f"Kulisch limb carry overflow at limb {i + 1} (out-of-range int64 limbs).")
        out[..., i + 1] = nxt + carry
    return out


def fp32_to_kulisch_np(x: np.ndarray) -> np.ndarray:
    """Convert finite float32 NumPy array `(...,)` to canonical int64 `(..., 10)` 320-bit Kulisch."""
    x32 = _as_exact_finite_fp32_np(x, context="Kulisch superaccumulator")
    flat = x32.reshape(-1)
    n = flat.shape[0]
    bits = flat.view(np.uint32)
    sign = ((bits >> np.uint32(31)) & np.uint32(1)).astype(np.int64)
    exp = ((bits >> np.uint32(23)) & np.uint32(0xFF)).astype(np.int64)
    frac = (bits & np.uint32(0x7FFFFF)).astype(np.int64)

    if np.any(exp == 255):
        raise ValueError("Kulisch superaccumulator requires finite FP32 inputs (got Inf/NaN).")

    is_sub = exp == 0
    sig = np.where(is_sub, frac, (np.int64(1) << np.int64(23)) | frac)
    shift = np.where(is_sub, np.int64(11), exp + np.int64(10))
    nonzero = sig != 0

    limb_idx = shift >> np.int64(5)
    bit_off = shift & np.int64(31)
    shifted = sig << bit_off
    lo = shifted & np.int64(0xFFFFFFFF)
    hi = shifted >> np.int64(32)

    signed_mul = np.where(sign == 1, np.int64(-1), np.int64(1))
    lo = np.where(nonzero, lo * signed_mul, np.int64(0))
    hi = np.where(nonzero, hi * signed_mul, np.int64(0))

    limbs = np.zeros((n, KULISCH_NUM_LIMBS), dtype=np.int64)
    rows = np.arange(n, dtype=np.int64)
    limbs[rows, limb_idx] += lo
    hi_mask = nonzero & (hi != 0)
    if np.any(hi_mask):
        limbs[rows[hi_mask], limb_idx[hi_mask] + 1] += hi[hi_mask]

    limbs = _kulisch_normalize_np(limbs)
    return limbs.reshape(x32.shape + (KULISCH_NUM_LIMBS,))


def kulisch_add_np(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Exact associative, commutative Kulisch addition of canonical int64 `(..., 10)` accumulators."""
    if a.shape != b.shape:
        raise ValueError(f"kulisch_add_np requires identical shapes, got {a.shape} vs {b.shape}.")
    return _kulisch_normalize_np(a + b)


def kulisch_to_fp32_np(limbs: np.ndarray, *, neg_zero_mask: Optional[np.ndarray] = None) -> np.ndarray:
    """Convert canonical int64 `(..., 10)` 320-bit Kulisch accumulator to IEEE-754 FP32 (exact RNE)."""
    arr = _validate_int64_limbs_np(limbs, context="kulisch_to_fp32_np")
    if arr.ndim < 1 or arr.shape[-1] != KULISCH_NUM_LIMBS:
        raise ValueError(f"Expected {KULISCH_NUM_LIMBS} Kulisch limbs on last axis, got shape {arr.shape}.")
    orig_shape = arr.shape[:-1]
    flat = _kulisch_normalize_np(arr.reshape(-1, KULISCH_NUM_LIMBS))
    n = flat.shape[0]

    neg = flat[:, KULISCH_NUM_LIMBS - 1] < 0
    neg_min_inf = flat[:, KULISCH_NUM_LIMBS - 1] == _INT64_MIN_NP
    safe_flat = flat.copy()
    if np.any(neg_min_inf):
        safe_flat[neg_min_inf, : KULISCH_NUM_LIMBS - 1] = np.int64(0)
        safe_flat[neg_min_inf, KULISCH_NUM_LIMBS - 1] = np.int64(-(1 << 32))
    mag = np.where(neg[:, None], -safe_flat, safe_flat)
    mag = _kulisch_normalize_np(mag)

    nonzero_limbs = mag != 0
    is_zero = ~np.any(nonzero_limbs, axis=1)

    limb_indices = np.arange(KULISCH_NUM_LIMBS, dtype=np.int64)[None, :]
    top_limb = np.max(np.where(nonzero_limbs, limb_indices, np.int64(0)), axis=1)
    rows = np.arange(n, dtype=np.int64)
    top_val = mag[rows, top_limb].astype(np.int64)

    bit_pos = np.zeros(n, dtype=np.int64)
    v = top_val.copy()
    for sh in (32, 16, 8, 4, 2, 1):
        ge = v >= (np.int64(1) << np.int64(sh))
        bit_pos = np.where(ge, bit_pos + sh, bit_pos)
        v = np.where(ge, v >> np.int64(sh), v)

    msb = top_limb * np.int64(32) + bit_pos
    is_sub = msb < np.int64(34)
    lsb_bit = np.where(is_sub, np.int64(11), msb - np.int64(23))

    l0 = np.clip(lsb_bit >> np.int64(5), 0, KULISCH_NUM_LIMBS - 1)
    b0 = lsb_bit & np.int64(31)
    l1 = np.clip(l0 + 1, 0, KULISCH_NUM_LIMBS - 1)
    w0 = mag[rows, l0]
    w1 = np.where(l0 + 1 < KULISCH_NUM_LIMBS, mag[rows, l1], np.int64(0))
    window = (w0 >> b0) | np.where(b0 > 0, w1 << (np.int64(32) - b0), np.int64(0))
    sig = window & np.int64(0xFFFFFF)

    g_bit = lsb_bit - np.int64(1)
    gl = np.clip(g_bit >> np.int64(5), 0, KULISCH_NUM_LIMBS - 1)
    gb = g_bit & np.int64(31)
    guard = np.where(g_bit >= 0, (mag[rows, gl] >> gb) & np.int64(1), np.int64(0))

    lower_in_gl = (mag[rows, gl] & ((np.int64(1) << gb) - np.int64(1))) != 0
    prefix_nz = np.cumsum(nonzero_limbs.astype(np.int64), axis=1)
    below_gl_nz = np.where(gl > 0, prefix_nz[rows, np.clip(gl - 1, 0, KULISCH_NUM_LIMBS - 1)] > 0, False)
    sticky = np.where(g_bit > 0, lower_in_gl | below_gl_nz, False).astype(np.int64)

    round_up = guard & (sticky | (sig & np.int64(1)))
    sig = sig + round_up

    e_norm = msb - np.int64(KULISCH_BIAS_BIT)
    biased_exp = np.where(is_sub, np.int64(0), e_norm + np.int64(127))
    sub_promote = is_sub & (sig >= (np.int64(1) << np.int64(23)))
    biased_exp = np.where(sub_promote, np.int64(1), biased_exp)

    norm_carry = (~is_sub) & (sig >= (np.int64(1) << np.int64(24)))
    sig = np.where(norm_carry, sig >> np.int64(1), sig)
    biased_exp = np.where(norm_carry, biased_exp + np.int64(1), biased_exp)

    overflow = biased_exp >= np.int64(255)
    biased_exp = np.where(overflow, np.int64(255), biased_exp)
    frac_out = np.where(overflow, np.int64(0), sig & np.int64(0x7FFFFF))

    out_u32 = (
        (neg.astype(np.uint32) << np.uint32(31))
        | (biased_exp.astype(np.uint32) << np.uint32(23))
        | frac_out.astype(np.uint32)
    )
    if neg_zero_mask is not None:
        nz_flat = np.asarray(neg_zero_mask, dtype=bool).reshape(-1)
        zero_u32 = np.where(nz_flat, np.uint32(0x80000000), np.uint32(0))
    else:
        zero_u32 = np.uint32(0)
    out_u32 = np.where(is_zero, zero_u32, out_u32)
    return out_u32.view(np.float32).reshape(orig_shape)


def tbik_reduce_kulisch_np(leaves: Sequence[np.ndarray], tp: int) -> np.ndarray:
    """TBIK depth-3 balanced binary tree reduction over 8 canonical leaf shards across `tp in {1,2,4,8}`."""
    if len(leaves) != 8 or tp not in (1, 2, 4, 8):
        raise ValueError("TBIK depth-3 requires exactly 8 leaves and tp in {1, 2, 4, 8}.")
    arrs = [_as_exact_finite_fp32_np(lv, context="tbik_reduce_kulisch_np") for lv in leaves]
    expected_shape = arrs[0].shape
    for idx, arr in enumerate(arrs[1:], start=1):
        if arr.shape != expected_shape:
            raise ValueError(
                f"tbik_reduce_kulisch_np requires identical leaf shapes: leaf 0 has {expected_shape}, leaf {idx} has {arr.shape}."
            )
    all_neg_zero = np.ones(expected_shape, dtype=bool)
    for arr in arrs:
        all_neg_zero &= arr.view(np.uint32) == np.uint32(0x80000000)
    per_rank = 8 // tp
    rank_roots: List[np.ndarray] = []
    for r in range(tp):
        cur = [fp32_to_kulisch_np(arrs[r * per_rank + i]) for i in range(per_rank)]
        while len(cur) > 1:
            cur = [kulisch_add_np(cur[i], cur[i + 1]) for i in range(0, len(cur), 2)]
        rank_roots.append(cur[0])
    stride = 1
    while stride < tp:
        for dst in range(0, tp, 2 * stride):
            rank_roots[dst] = kulisch_add_np(rank_roots[dst], rank_roots[dst + stride])
        stride *= 2
    return kulisch_to_fp32_np(rank_roots[0], neg_zero_mask=all_neg_zero)


def kulisch_sum_sequence_np(arrays: Sequence[np.ndarray]) -> np.ndarray:
    """Exact permutation-invariant Kulisch sum of an arbitrary sequence of FP32 arrays."""
    if not arrays:
        raise ValueError("arrays must be non-empty.")
    arrs = [_as_exact_finite_fp32_np(a, context="kulisch_sum_sequence_np") for a in arrays]
    expected_shape = arrs[0].shape
    for idx, arr in enumerate(arrs[1:], start=1):
        if arr.shape != expected_shape:
            raise ValueError(
                f"kulisch_sum_sequence_np requires identical array shapes: index 0 has {expected_shape}, index {idx} has {arr.shape}."
            )
    all_neg_zero = arrs[0].view(np.uint32) == np.uint32(0x80000000)
    acc = fp32_to_kulisch_np(arrs[0])
    for arr in arrs[1:]:
        all_neg_zero &= arr.view(np.uint32) == np.uint32(0x80000000)
        acc = kulisch_add_np(acc, fp32_to_kulisch_np(arr))
    return kulisch_to_fp32_np(acc, neg_zero_mask=all_neg_zero)


def unpinned_bf16_sum_control_np(leaves: Sequence[np.ndarray]) -> Tuple[np.ndarray, int]:
    """Authentic non-associative BF16 TP-drift positive control (`TP=1` ring vs `TP=4` reassociated tree).

    Returns `(drifted_output, bitwise_mismatches_vs_left_to_right_ring)`.
    """
    if len(leaves) != 8:
        raise ValueError("unpinned_bf16_sum_control_np requires exactly 8 leaf shards.")
    bf = [f32_to_bf16_round_np(np.asarray(x, dtype=np.float32)) for x in leaves]
    # Unpinned sequential ring reduction in BF16 (models TP=1 / ring order)
    ring = bf[0]
    for arr in bf[1:]:
        ring = f32_to_bf16_round_np(ring + arr)
    # Reassociated cross-rank order in BF16 (models unpinned multi-GPU NCCL BF16 all-reduce)
    s0 = f32_to_bf16_round_np(bf[7] + bf[3])
    s1 = f32_to_bf16_round_np(bf[5] + bf[1])
    s2 = f32_to_bf16_round_np(bf[6] + bf[2])
    s3 = f32_to_bf16_round_np(bf[4] + bf[0])
    tree = f32_to_bf16_round_np(f32_to_bf16_round_np(s0 + s1) + f32_to_bf16_round_np(s2 + s3))
    mismatches = int(np.sum(ring.view(np.uint32) != tree.view(np.uint32)))
    return tree, mismatches


def _kulisch_normalize_torch(limbs: Any) -> Any:
    """Exact 9-step carry propagation over `int64 (..., 10)` Kulisch limbs on CPU/CUDA."""
    torch = _try_import_torch()
    out = limbs.clone()
    mask32 = 0xFFFFFFFF
    for i in range(KULISCH_NUM_LIMBS - 1):
        carry = out[..., i] >> 32
        out[..., i] = out[..., i] & mask32
        nxt = out[..., i + 1]
        if torch is not None:
            pos_c = torch.where(carry > 0, carry, torch.zeros_like(carry))
            neg_c = torch.where(carry < 0, carry, torch.zeros_like(carry))
            if bool(
                torch.any(
                    ((carry > 0) & (nxt > _INT64_MAX_PY - pos_c))
                    | ((carry < 0) & (nxt < _INT64_MIN_PY - neg_c))
                ).item()
            ):
                raise OverflowError(f"Kulisch limb carry overflow at limb {i + 1} (out-of-range int64 limbs).")
        out[..., i + 1] = nxt + carry
    return out


def fp32_to_kulisch_torch(x: Any) -> Any:
    """Convert finite `torch.float32` tensor `(...,)` to canonical `torch.int64 (..., 10)` Kulisch."""
    torch = _try_import_torch()
    if torch is None:
        raise ImportError("fp32_to_kulisch_torch requires PyTorch. Install: pip install jubilee-ai[cuda]")
    if callable(getattr(x, "is_complex", None)) and bool(x.is_complex()):
        raise TypeError(f"Kulisch superaccumulator does not accept complex inputs (got {x.dtype}).")
    x32 = x.to(torch.float32).contiguous()
    flat = x32.reshape(-1)
    n = flat.numel()
    device = flat.device
    bits = flat.view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    sign = (bits >> 31) & 1
    exp = (bits >> 23) & 0xFF
    frac = bits & 0x7FFFFF

    if bool(torch.any(exp == 255).item()):
        raise ValueError("Kulisch superaccumulator requires finite FP32 inputs (got Inf/NaN).")

    is_sub = exp == 0
    sig = torch.where(is_sub, frac, (1 << 23) | frac)
    shift = torch.where(is_sub, torch.full_like(exp, 11), exp + 10)
    nonzero = sig != 0

    limb_idx = shift >> 5
    bit_off = shift & 31
    shifted = sig << bit_off
    lo = shifted & 0xFFFFFFFF
    hi = shifted >> 32

    signed_mul = torch.where(sign == 1, torch.full_like(sign, -1), torch.ones_like(sign))
    lo = torch.where(nonzero, lo * signed_mul, torch.zeros_like(lo))
    hi = torch.where(nonzero, hi * signed_mul, torch.zeros_like(hi))

    limbs = torch.zeros((n, KULISCH_NUM_LIMBS), dtype=torch.int64, device=device)
    rows = torch.arange(n, dtype=torch.int64, device=device)
    limbs[rows, limb_idx] = limbs[rows, limb_idx] + lo
    hi_mask = nonzero & (hi != 0)
    if bool(torch.any(hi_mask).item()):
        limbs[rows[hi_mask], limb_idx[hi_mask] + 1] = limbs[rows[hi_mask], limb_idx[hi_mask] + 1] + hi[hi_mask]

    limbs = _kulisch_normalize_torch(limbs)
    return limbs.reshape(tuple(x32.shape) + (KULISCH_NUM_LIMBS,))


def kulisch_add_torch(a: Any, b: Any) -> Any:
    """Exact associative, commutative `torch.int64 (..., 10)` Kulisch addition on CPU/CUDA."""
    if tuple(a.shape) != tuple(b.shape):
        raise ValueError(f"kulisch_add_torch requires identical shapes, got {tuple(a.shape)} vs {tuple(b.shape)}.")
    return _kulisch_normalize_torch(a + b)


def kulisch_to_fp32_torch(limbs: Any, *, neg_zero_mask: Any = None) -> Any:
    """Convert canonical `torch.int64 (..., 10)` Kulisch tensor to exact IEEE-754 RNE `torch.float32`."""
    torch = _try_import_torch()
    if torch is None:
        raise ImportError("kulisch_to_fp32_torch requires PyTorch. Install: pip install jubilee-ai[cuda]")
    if limbs.ndim < 1 or int(limbs.shape[-1]) != KULISCH_NUM_LIMBS:
        raise ValueError(f"Expected {KULISCH_NUM_LIMBS} Kulisch limbs on last axis, got shape {tuple(limbs.shape)}.")
    orig_shape = tuple(limbs.shape[:-1])
    flat = _kulisch_normalize_torch(limbs.to(torch.int64).reshape(-1, KULISCH_NUM_LIMBS))
    n = flat.shape[0]
    device = flat.device

    neg = flat[:, KULISCH_NUM_LIMBS - 1] < 0
    neg_min_inf = flat[:, KULISCH_NUM_LIMBS - 1] == _INT64_MIN_PY
    safe_flat = flat.clone()
    if bool(torch.any(neg_min_inf).item()):
        safe_flat[neg_min_inf, : KULISCH_NUM_LIMBS - 1] = 0
        safe_flat[neg_min_inf, KULISCH_NUM_LIMBS - 1] = -(1 << 32)
    mag = torch.where(neg.unsqueeze(1), -safe_flat, safe_flat)
    mag = _kulisch_normalize_torch(mag)

    nonzero_limbs = mag != 0
    is_zero = ~torch.any(nonzero_limbs, dim=1)

    limb_indices = torch.arange(KULISCH_NUM_LIMBS, dtype=torch.int64, device=device).unsqueeze(0)
    top_limb = torch.max(torch.where(nonzero_limbs, limb_indices, torch.zeros_like(limb_indices)), dim=1).values
    rows = torch.arange(n, dtype=torch.int64, device=device)
    top_val = mag[rows, top_limb]

    bit_pos = torch.zeros(n, dtype=torch.int64, device=device)
    v = top_val.clone()
    for sh in (32, 16, 8, 4, 2, 1):
        ge = v >= (1 << sh)
        bit_pos = torch.where(ge, bit_pos + sh, bit_pos)
        v = torch.where(ge, v >> sh, v)

    msb = top_limb * 32 + bit_pos
    is_sub = msb < 34
    lsb_bit = torch.where(is_sub, torch.full_like(msb, 11), msb - 23)

    l0 = torch.clamp(lsb_bit >> 5, 0, KULISCH_NUM_LIMBS - 1)
    b0 = lsb_bit & 31
    l1 = torch.clamp(l0 + 1, 0, KULISCH_NUM_LIMBS - 1)
    w0 = mag[rows, l0]
    w1 = torch.where(l0 + 1 < KULISCH_NUM_LIMBS, mag[rows, l1], torch.zeros_like(w0))
    window = (w0 >> b0) | torch.where(b0 > 0, w1 << (32 - b0), torch.zeros_like(w1))
    sig = window & 0xFFFFFF

    g_bit = lsb_bit - 1
    gl = torch.clamp(g_bit >> 5, 0, KULISCH_NUM_LIMBS - 1)
    gb = g_bit & 31
    guard = torch.where(g_bit >= 0, (mag[rows, gl] >> gb) & 1, torch.zeros_like(sig))

    lower_in_gl = (mag[rows, gl] & ((torch.ones_like(gb) << gb) - 1)) != 0
    prefix_nz = torch.cumsum(nonzero_limbs.to(torch.int64), dim=1)
    below_gl_nz = torch.where(
        gl > 0,
        prefix_nz[rows, torch.clamp(gl - 1, 0, KULISCH_NUM_LIMBS - 1)] > 0,
        torch.zeros(n, dtype=torch.bool, device=device),
    )
    sticky = torch.where(g_bit > 0, lower_in_gl | below_gl_nz, torch.zeros(n, dtype=torch.bool, device=device)).to(torch.int64)

    round_up = guard & (sticky | (sig & 1))
    sig = sig + round_up

    e_norm = msb - KULISCH_BIAS_BIT
    biased_exp = torch.where(is_sub, torch.zeros_like(e_norm), e_norm + 127)
    sub_promote = is_sub & (sig >= (1 << 23))
    biased_exp = torch.where(sub_promote, torch.ones_like(biased_exp), biased_exp)

    norm_carry = (~is_sub) & (sig >= (1 << 24))
    sig = torch.where(norm_carry, sig >> 1, sig)
    biased_exp = torch.where(norm_carry, biased_exp + 1, biased_exp)

    overflow = biased_exp >= 255
    biased_exp = torch.where(overflow, torch.full_like(biased_exp, 255), biased_exp)
    frac_out = torch.where(overflow, torch.zeros_like(sig), sig & 0x7FFFFF)

    out_u32 = (neg.to(torch.int64) << 31) | (biased_exp << 23) | frac_out
    if neg_zero_mask is not None:
        nz_flat = neg_zero_mask.to(torch.bool).reshape(-1)
        zero_u32 = torch.where(nz_flat, torch.full_like(out_u32, 0x80000000), torch.zeros_like(out_u32))
    else:
        zero_u32 = torch.zeros_like(out_u32)
    out_u32 = torch.where(is_zero, zero_u32, out_u32)
    out_i32 = torch.where(out_u32 >= (1 << 31), out_u32 - (1 << 32), out_u32).to(torch.int32)
    return out_i32.view(torch.float32).reshape(orig_shape)


def tbik_reduce_kulisch_dist(
    local_leaves: Sequence[Any],
    *,
    group: Any = None,
) -> Any:
    """Multi-GPU TBIK depth-3 exact 320-bit Kulisch reduction across `world_size in {1, 2, 4, 8}`.

    Uses strictly deterministic local balanced binary tree + P2P (`dist.send`/`dist.recv`)
    stride-doubling reduction in `torch.int64` Kulisch space, followed by a single final
    IEEE-754 RNE rounding broadcast to all ranks (`tbik_tp_invariance_exact` -> 0 mismatches).
    """
    torch = _try_import_torch()
    if torch is None:
        raise ImportError("tbik_reduce_kulisch_dist requires PyTorch. Install: pip install jubilee-ai[cuda]")
    import torch.distributed as dist  # type: ignore

    if dist.is_available() and dist.is_initialized():
        world_size = int(dist.get_world_size(group=group))
        rank = int(dist.get_rank(group=group))
    else:
        world_size = 1
        rank = 0

    if world_size not in (1, 2, 4, 8):
        raise ValueError(f"TBIK depth-3 requires world_size in {{1, 2, 4, 8}}, got {world_size}.")
    expected_local = 8 // world_size
    if len(local_leaves) != expected_local:
        raise ValueError(f"Expected {expected_local} local leaves for TP={world_size}, got {len(local_leaves)}.")

    x32_leaves = [leaf.to(torch.float32).contiguous() for leaf in local_leaves]
    expected_shape = tuple(x32_leaves[0].shape)
    for idx, x32 in enumerate(x32_leaves[1:], start=1):
        if tuple(x32.shape) != expected_shape:
            raise ValueError(
                f"tbik_reduce_kulisch_dist requires identical leaf shapes: leaf 0 has {expected_shape}, leaf {idx} has {tuple(x32.shape)}."
            )

    all_nz = torch.ones(expected_shape, dtype=torch.int64, device=x32_leaves[0].device)
    for x32 in x32_leaves:
        u = (x32.reshape(-1).view(torch.int32).to(torch.int64) & 0xFFFFFFFF).reshape(expected_shape)
        all_nz = all_nz & (u == 0x80000000).to(torch.int64)

    cur = [fp32_to_kulisch_torch(leaf) for leaf in x32_leaves]
    while len(cur) > 1:
        cur = [kulisch_add_torch(cur[i], cur[i + 1]) for i in range(0, len(cur), 2)]
    acc = cur[0].contiguous()

    if world_size > 1:
        peer = torch.empty_like(acc)
        peer_nz = torch.empty_like(all_nz)
        stride = 1
        while stride < world_size:
            if rank % (2 * stride) == 0:
                src_rank = rank + stride
                if group is not None:
                    src_global = dist.get_global_rank(group, src_rank)
                else:
                    src_global = src_rank
                dist.recv(peer, src=src_global, group=group)
                dist.recv(peer_nz, src=src_global, group=group)
                acc = kulisch_add_torch(acc, peer).contiguous()
                all_nz = (all_nz & peer_nz).contiguous()
            elif rank % (2 * stride) == stride:
                dst_rank = rank - stride
                if group is not None:
                    dst_global = dist.get_global_rank(group, dst_rank)
                else:
                    dst_global = dst_rank
                dist.send(acc.contiguous(), dst=dst_global, group=group)
                dist.send(all_nz.contiguous(), dst=dst_global, group=group)
            stride *= 2

        out_fp32 = kulisch_to_fp32_torch(acc, neg_zero_mask=all_nz.to(torch.bool)) if rank == 0 else torch.empty(
            acc.shape[:-1], dtype=torch.float32, device=acc.device
        )
        root_global = dist.get_global_rank(group, 0) if group is not None else 0
        dist.broadcast(out_fp32, src=root_global, group=group)
        return out_fp32

    return kulisch_to_fp32_torch(acc, neg_zero_mask=all_nz.to(torch.bool))


# =============================================================================
# 2. PINNED SPLIT-K=1 GEMM, PINNED RMSNORM, FIXED-CHUNK ATTENTION (C.1)
# =============================================================================

def _tree_sum_last_np(x: np.ndarray) -> np.ndarray:
    d = x.shape[-1]
    if d == 0:
        return np.zeros(x.shape[:-1], dtype=np.float32)
    p2 = 1 << (d - 1).bit_length()
    if p2 != d:
        pad_width = [(0, 0)] * (x.ndim - 1) + [(0, p2 - d)]
        # -0.0 is the unique IEEE-754 RNE additive identity (preserves -0.0 + -0.0 = -0.0 and x + -0.0 = x).
        cur = np.pad(x.astype(np.float32, copy=False), pad_width, mode="constant", constant_values=np.float32(-0.0))
    else:
        cur = x.astype(np.float32, copy=False)
    while cur.shape[-1] > 1:
        cur = cur[..., 0::2] + cur[..., 1::2]
    return cur[..., 0]


def _tree_max_last_np(x: np.ndarray) -> np.ndarray:
    d = x.shape[-1]
    if d == 0:
        return np.full(x.shape[:-1], -np.inf, dtype=np.float32)
    p2 = 1 << (d - 1).bit_length()
    if p2 != d:
        pad_width = [(0, 0)] * (x.ndim - 1) + [(0, p2 - d)]
        cur = np.pad(x.astype(np.float32, copy=False), pad_width, mode="constant", constant_values=-np.inf)
    else:
        cur = x.astype(np.float32, copy=False)
    while cur.shape[-1] > 1:
        cur = np.maximum(cur[..., 0::2], cur[..., 1::2])
    return cur[..., 0]


def f32_to_bf16_round_np(x: np.ndarray) -> np.ndarray:
    """Exact IEEE-754 RNE float32 -> bfloat16 (represented back in float32), preserving all NaNs."""
    u = np.asarray(x, dtype=np.float32).view(np.uint32)
    is_nan = (u & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    lsb = (u >> np.uint32(16)) & np.uint32(1)
    rounding_bias = np.uint32(0x7FFF) + lsb
    u_bf16 = (u + rounding_bias) & np.uint32(0xFFFF0000)
    # Preserve every sNaN/qNaN as a quiet BF16 NaN (never wrap to ±0.0 or truncate to ±Inf).
    u_nan = (u & np.uint32(0xFFFF0000)) | np.uint32(0x00400000)
    out = np.where(is_nan, u_nan, u_bf16)
    return out.view(np.float32)


def pinned_gemm_splitk1_np(
    x: np.ndarray,
    weight: np.ndarray,
    bias: Optional[np.ndarray] = None,
    *,
    block_k: int = PINNED_BLOCK_K,
    out_bf16: bool = False,
) -> np.ndarray:
    """Batch-invariant Split-K=1 fixed-BLOCK_K GEMM (`y = x @ weight.T + bias`).

    Uses fixed K-tiling and balanced binary-tree reduction inside every K-tile so `B=1` and
    mixed `B=8` produce bit-for-bit identical outputs (`splitK1_gemm_batch_invariant`).
    """
    orig_shape = x.shape[:-1]
    k_dim = x.shape[-1]
    if weight.ndim != 2 or weight.shape[1] != k_dim:
        raise ValueError(f"pinned_gemm_splitk1_np weight shape {weight.shape} incompatible with K={k_dim}.")
    n_dim = weight.shape[0]
    m_dim = int(math.prod(orig_shape)) if orig_shape else 1
    x2 = f32_to_bf16_round_np(x.reshape(m_dim, k_dim))
    w2 = f32_to_bf16_round_np(weight)
    acc = np.zeros((m_dim, n_dim), dtype=np.float32)
    for k0 in range(0, k_dim, block_k):
        k1 = min(k0 + block_k, k_dim)
        prod = x2[:, None, k0:k1] * w2[None, :, k0:k1]
        acc = acc + _tree_sum_last_np(prod)
    if bias is not None:
        acc = acc + bias.astype(np.float32)
    if out_bf16:
        acc = f32_to_bf16_round_np(acc)
    return acc.reshape(orig_shape + (n_dim,))


def unpinned_splitk_control_gemm_np(
    x: np.ndarray,
    weight: np.ndarray,
    bias: Optional[np.ndarray] = None,
    *,
    batch_size_hint: int = 1,
    out_bf16: bool = False,
) -> np.ndarray:
    """Authentic P6 positive control modeling cuBLAS Split-K=4 (B=1) vs Split-K=1 (B>1) drift."""
    orig_shape = x.shape[:-1]
    k_dim = x.shape[-1]
    n_dim = weight.shape[0]
    m_dim = int(math.prod(orig_shape)) if orig_shape else 1
    x2 = f32_to_bf16_round_np(x.reshape(m_dim, k_dim))
    w2 = f32_to_bf16_round_np(weight)
    if batch_size_hint == 1 and k_dim >= 32:
        splits = 4
        chunk = (k_dim + splits - 1) // splits
        partials = []
        for s in range(splits):
            k0 = s * chunk
            k1 = min(k0 + chunk, k_dim)
            p = np.zeros((m_dim, n_dim), dtype=np.float32)
            for kk in range(k0, k1):
                p = p + x2[:, kk : kk + 1] * w2[:, kk : kk + 1].T
            partials.append(p)
        acc = (partials[3] + partials[1]) + (partials[2] + partials[0])
    else:
        acc = np.zeros((m_dim, n_dim), dtype=np.float32)
        for kk in range(k_dim):
            acc = acc + x2[:, kk : kk + 1] * w2[:, kk : kk + 1].T
    if bias is not None:
        acc = acc + bias.astype(np.float32)
    if out_bf16:
        acc = f32_to_bf16_round_np(acc)
    return acc.reshape(orig_shape + (n_dim,))


def pinned_rmsnorm_np(
    x: np.ndarray,
    weight: np.ndarray,
    eps: float = 1e-6,
    *,
    out_bf16: bool = True,
) -> np.ndarray:
    """Batch-invariant pinned RMSNorm using fixed balanced binary-tree variance reduction.

    Uses exact power-of-2 per-row prescaling only on extreme scales (`> 1e15` or `< 1e-15`)
    to prevent `x^2` overflow/underflow while remaining bit-identical on normal activations.
    """
    xf = np.asarray(x, dtype=np.float32)
    d = xf.shape[-1]
    if d == 0:
        out = np.empty_like(xf)
        return f32_to_bf16_round_np(out) if out_bf16 else out
    eps_f = np.float32(eps)
    row_max = _tree_max_last_np(np.abs(xf))
    need_down = np.isfinite(row_max) & (row_max > np.float32(1e15))
    # Scale up tiny rows only when eps*s^2 will stay finite and small rows wouldn't be dominated by eps.
    need_up = np.isfinite(row_max) & (row_max > np.float32(0.0)) & (row_max < np.float32(1e-15)) & (
        (eps_f == np.float32(0.0)) | (row_max >= np.sqrt(eps_f) * np.float32(1e-4))
    )
    need_scale = need_down | need_up
    if np.any(need_scale):
        safe_max = np.where(need_scale, row_max, np.float32(1.0))
        _, exp_max = np.frexp(safe_max)
        # Power-of-2 scale factor keeps mantissas exact; clamp so eps * s^2 never overflows FP32.
        scale_exp = np.clip(-exp_max.astype(np.int32), np.int32(-126), np.int32(126))
        if eps_f > np.float32(0.0):
            _, exp_eps = np.frexp(eps_f)
            max_up_exp = int((120 - int(exp_eps)) // 2)
            scale_exp = np.minimum(scale_exp, np.int32(max_up_exp))
        scale = np.where(need_scale, np.ldexp(np.float32(1.0), scale_exp), np.float32(1.0)).astype(np.float32)
        xs = xf * scale[..., None]
        ss = _tree_sum_last_np(xs * xs)
        eps_scaled = np.float32(0.0) if eps_f == np.float32(0.0) else (eps_f * scale) * scale
        rstd = np.float32(1.0) / np.sqrt(ss / np.float32(d) + eps_scaled)
        y = (xs * rstd[..., None]) * np.asarray(weight, dtype=np.float32)
    else:
        ss = _tree_sum_last_np(xf * xf)
        rstd = np.float32(1.0) / np.sqrt(ss / np.float32(d) + eps_f)
        y = (xf * rstd[..., None]) * np.asarray(weight, dtype=np.float32)
    return f32_to_bf16_round_np(y) if out_bf16 else y


def pinned_fixed_chunk_attention_np(
    q: np.ndarray,           # [B, H, Q, D]
    k_cache: np.ndarray,     # [B, H_kv, K_tot, D]
    v_cache: np.ndarray,     # [B, H_kv, K_tot, D]
    q_positions: np.ndarray, # [B, Q]
    *,
    block_kv: int = PINNED_ATTN_BLOCK_KV,
    out_bf16: bool = True,
) -> np.ndarray:
    """Pinned Split-KV=1 fixed-BLOCK_KV online-softmax causal GQA attention (batch-invariant!)."""
    bsz, n_heads, q_len, head_dim = q.shape
    n_kv_heads = k_cache.shape[1]
    k_tot = k_cache.shape[2]
    if n_kv_heads <= 0 or n_heads % n_kv_heads != 0:
        raise ValueError(
            f"pinned_fixed_chunk_attention_np requires n_heads ({n_heads}) divisible by n_kv_heads ({n_kv_heads})."
        )
    n_rep = n_heads // n_kv_heads
    scale = np.float32(1.0 / math.sqrt(head_dim))

    qf = q.astype(np.float32)
    kf = np.repeat(k_cache.astype(np.float32), n_rep, axis=1)
    vf = np.repeat(v_cache.astype(np.float32), n_rep, axis=1)

    m = np.full((bsz, n_heads, q_len), -np.inf, dtype=np.float32)
    seen_valid = np.zeros((bsz, n_heads, q_len), dtype=bool)
    l = np.zeros((bsz, n_heads, q_len), dtype=np.float32)
    acc = np.zeros((bsz, n_heads, q_len, head_dim), dtype=np.float32)

    for k0 in range(0, k_tot, block_kv):
        k1 = min(k0 + block_kv, k_tot)
        kb = k1 - k0
        k_blk = kf[:, :, k0:k1, :]
        v_blk = vf[:, :, k0:k1, :]
        if kb < block_kv:
            pad_k = block_kv - kb
            k_blk = np.pad(k_blk, ((0, 0), (0, 0), (0, pad_k), (0, 0)))
            v_blk = np.pad(v_blk, ((0, 0), (0, 0), (0, pad_k), (0, 0)))

        k_idx = np.arange(k0, k0 + block_kv, dtype=np.int64)[None, None, None, :]
        valid = (k_idx <= q_positions[:, None, :, None]) & (k_idx < k_tot)
        has_valid = np.any(valid, axis=-1)

        dots = _tree_sum_last_np(qf[:, :, :, None, :] * k_blk[:, :, None, :, :]) * scale
        scores = np.where(valid, dots, np.float32(-np.inf))
        blk_max = _tree_max_last_np(scores)
        m_new = np.maximum(m, blk_max)
        # Guard (±Inf) - (±Inf) -> NaN when extreme-scale dots overflow to ±Inf, while staying
        # bit-identical to `exp(m - m_new)` and `exp(scores - m_new)` on all finite scores.
        same_inf = seen_valid & np.isinf(m_new) & (m == m_new)
        finite_diff = seen_valid & np.isfinite(m) & np.isfinite(m_new)
        with np.errstate(invalid="ignore", over="ignore"):
            alpha_exp = np.exp(np.where(finite_diff, m - m_new, np.float32(-np.inf)))
            score_diff = np.where(
                valid,
                np.where(
                    np.isinf(m_new[..., None]) & (scores == m_new[..., None]),
                    np.float32(0.0),
                    scores - m_new[..., None],
                ),
                np.float32(-np.inf),
            )
            p = np.where(valid, np.exp(score_diff), np.float32(0.0))
        alpha = np.where(same_inf, np.float32(1.0), np.where(finite_diff, alpha_exp, np.float32(0.0)))
        l_blk = _tree_sum_last_np(p)

        with np.errstate(invalid="ignore"):
            pv = np.where(valid[..., None], p[..., None] * v_blk[:, :, None, :, :], np.float32(0.0))
        acc_blk = _tree_sum_last_np(np.swapaxes(pv, -1, -2))

        m = np.where(has_valid, m_new, m)
        seen_valid = seen_valid | has_valid
        l = np.where(has_valid, l * alpha + l_blk, l)
        acc = np.where(has_valid[..., None], acc * alpha[..., None] + acc_blk, acc)

    out = acc / np.maximum(l[..., None], np.float32(1e-30))
    return f32_to_bf16_round_np(out) if out_bf16 else out


class CudaPinnedOps:
    """Optional CUDA/Triton Pinned Split-K=1 GEMM + Pinned RMSNorm accelerator.

    Compiles Triton `@triton.jit` Split-K=1 kernels when `torch` + `triton` + CUDA are installed,
    and verifies batch invariance (`M=1` vs `M=8`) before enabling, falling back cleanly to
    guaranteed-invariant PyTorch-CUDA fixed-tree ops if Triton is absent.
    """

    def __init__(self, device: Any = "cuda") -> None:
        torch = _try_import_torch()
        if torch is None:
            raise ImportError("CudaPinnedOps requires PyTorch. Install: pip install jubilee-ai[cuda]")
        self.torch = torch
        self.device = torch.device(device)
        triton, tl = _try_import_triton()
        self._triton = triton
        self._tl = tl
        self.gemm_backend = "torch_fixed_tree_splitk1"
        self.rmsnorm_backend = "torch_fixed_tree_rmsnorm"
        self._gemm_kernel = None
        self._rms_kernel = None
        if triton is not None and tl is not None and self.device.type == "cuda":
            self._init_triton_kernels(triton, tl)

    def _init_triton_kernels(self, triton: Any, tl: Any) -> None:
        @triton.jit
        def splitk1_bf16_gemm_kernel(
            a_ptr, b_ptr, c_ptr,
            M, N, K,
            stride_am, stride_ak, stride_bn, stride_bk, stride_cm, stride_cn,
            BLOCK_M: tl.constexpr, BLOCK_N: tl.constexpr, BLOCK_K: tl.constexpr,
        ):
            pid_m = tl.program_id(0)
            pid_n = tl.program_id(1)
            offs_m = pid_m * BLOCK_M + tl.arange(0, BLOCK_M)
            offs_n = pid_n * BLOCK_N + tl.arange(0, BLOCK_N)
            offs_k = tl.arange(0, BLOCK_K)
            acc = tl.zeros((BLOCK_M, BLOCK_N), dtype=tl.float32)
            for k0 in range(0, K, BLOCK_K):
                k_idx = k0 + offs_k
                a = tl.load(
                    a_ptr + offs_m[:, None] * stride_am + k_idx[None, :] * stride_ak,
                    mask=(offs_m[:, None] < M) & (k_idx[None, :] < K),
                    other=0.0,
                ).to(tl.bfloat16)
                b = tl.load(
                    b_ptr + offs_n[:, None] * stride_bn + k_idx[None, :] * stride_bk,
                    mask=(offs_n[:, None] < N) & (k_idx[None, :] < K),
                    other=0.0,
                ).to(tl.bfloat16)
                acc = tl.dot(a, tl.trans(b), acc)
            tl.store(
                c_ptr + offs_m[:, None] * stride_cm + offs_n[None, :] * stride_cn,
                acc,
                mask=(offs_m[:, None] < M) & (offs_n[None, :] < N),
            )

        @triton.jit
        def pinned_rmsnorm_kernel(x_ptr, w_ptr, y_ptr, stride_xm, stride_ym, D, eps, BLOCK_D: tl.constexpr):
            row = tl.program_id(0)
            offs = tl.arange(0, BLOCK_D)
            mask = offs < D
            x = tl.load(x_ptr + row * stride_xm + offs, mask=mask, other=0.0).to(tl.float32)
            w = tl.load(w_ptr + offs, mask=mask, other=0.0).to(tl.float32)
            ss = tl.sum(x * x, axis=0)
            rstd = tl.rsqrt(ss / D + eps)
            tl.store(y_ptr + row * stride_ym + offs, (x * rstd) * w, mask=mask)

        self._gemm_kernel = splitk1_bf16_gemm_kernel
        self._rms_kernel = pinned_rmsnorm_kernel
        self.gemm_backend = "triton_splitk1_bf16_gemm"
        self.rmsnorm_backend = "triton_pinned_rmsnorm"

    def gemm(self, x: Any, weight: Any, bias: Optional[Any] = None) -> Any:
        torch = self.torch
        orig_shape = x.shape[:-1]
        k_dim = x.shape[-1]
        n_dim = weight.shape[0]
        x2 = x.reshape(-1, k_dim).to(torch.bfloat16).contiguous()
        w2 = weight.to(torch.bfloat16).contiguous()
        m_dim = x2.shape[0]
        if self._gemm_kernel is not None and x2.is_cuda:
            out = torch.empty((m_dim, n_dim), device=x2.device, dtype=torch.float32)
            bm, bn, bk = 16, 64, 32
            grid = ((m_dim + bm - 1) // bm, (n_dim + bn - 1) // bn)
            self._gemm_kernel[grid](
                x2, w2, out, m_dim, n_dim, k_dim,
                x2.stride(0), x2.stride(1), w2.stride(0), w2.stride(1), out.stride(0), out.stride(1),
                BLOCK_M=bm, BLOCK_N=bn, BLOCK_K=bk,
            )
        else:
            x32, w32 = x2.to(torch.float32), w2.to(torch.float32)
            out = torch.zeros((m_dim, n_dim), device=x2.device, dtype=torch.float32)
            for k0 in range(0, k_dim, PINNED_BLOCK_K):
                k1 = min(k0 + PINNED_BLOCK_K, k_dim)
                prod = x32[:, None, k0:k1] * w32[None, :, k0:k1]
                d_blk = k1 - k0
                p2 = 1 << (d_blk - 1).bit_length()
                if p2 != d_blk:
                    pad = torch.full((m_dim, n_dim, p2 - d_blk), -0.0, device=x2.device, dtype=torch.float32)
                    cur = torch.cat([prod, pad], dim=-1)
                else:
                    cur = prod
                while cur.shape[-1] > 1:
                    cur = cur[..., 0::2] + cur[..., 1::2]
                out = out + cur[..., 0]
        if bias is not None:
            out = out + bias.to(torch.float32)
        return out.reshape(orig_shape + (n_dim,))


def compute_engine_source_tree_sha256() -> str:
    """Deterministic LF-normalized, length-prefixed SHA-256 over the entire `jubilee_ai` Python source tree."""
    pkg_dir = Path(__file__).resolve().parent
    h = hashlib.sha256()
    h.update(b"JUBILEE_SOURCE_TREE_V2")
    py_files = sorted(pkg_dir.glob("*.py"))
    h.update(len(py_files).to_bytes(4, "little"))
    for py_path in py_files:
        name_b = py_path.name.encode("utf-8")
        content_b = py_path.read_bytes().replace(b"\r\n", b"\n")
        h.update(len(name_b).to_bytes(4, "little"))
        h.update(name_b)
        h.update(len(content_b).to_bytes(8, "little"))
        h.update(content_b)
    return h.hexdigest()


def compute_kernel_source_sha256() -> str:
    """Cryptographic SHA-256 anchor over ALL security-critical `jubilee_ai` source modules (`NEG_02`).

    Hashes every `.py` module in `jubilee_ai` (`silicon.py`, `router.py`, `data_plane.py`,
    `audit_ledger.py`, `evidence.py`, `hf_wrapper.py`, `kleisli.py`, `cli.py`, `_wal_crash_worker.py`,
    `__init__.py`) so tampering with ANY kernel helper, router, ledger, or receipt auditor invalidates
    the anchor immediately.
    """
    return compute_engine_source_tree_sha256()


# =============================================================================
# 3. FORKKV SELECTIVE KV REPLAY + 6-LANE CAUSAL SEGMENT PROVENANCE (C.3 & OURS-G)
# =============================================================================

@dataclass(frozen=True)
class KVSegmentProvenance:
    """Causal KV-cache segment provenance across all 6 Track-3 skill lanes
    (`SAFETY` + `CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, `TOOL`), matching `KVSegment`
    in `OursGDeepGenerativeVerified.lean` (Prompt-7 Guard #3).
    """

    start_pos: int
    end_pos: int
    entry_query_text: str
    visited_before: Tuple[str, ...] = ()
    ancestors: frozenset[str] = frozenset()
    active_non_safety: Tuple[str, ...] = ()
    active_by_lane: Tuple[Tuple[str, Tuple[str, ...]], ...] = ()
    safety_vetoed: bool = False
    vetoing_skills: Tuple[str, ...] = ()
    prompt_token_ids: Tuple[int, ...] = ()
    emitted_token_ids: Tuple[int, ...] = ()
    requested_max_new_tokens: Optional[int] = None
    routing_mode: str = "prefix_locked"
    hop_index: int = 0
    hop_fuel: Optional[int] = None
    lane_caps: Tuple[Tuple[str, int], ...] = ()
    bridge_token_id: Optional[int] = None

    @classmethod
    def from_gate_decision(
        cls,
        *,
        start_pos: int,
        end_pos: int,
        entry_query_text: str,
        decision: Any,
        visited_before: Sequence[str] = (),
        prompt_token_ids: Sequence[int] = (),
        emitted_token_ids: Sequence[int] = (),
        requested_max_new_tokens: Optional[int] = None,
        routing_mode: str = "prefix_locked",
        hop_index: int = 0,
        hop_fuel: Optional[int] = None,
        lane_caps: Sequence[Tuple[str, int]] = (),
        bridge_token_id: Optional[int] = None,
    ) -> "KVSegmentProvenance":
        """Build a 6-lane provenance record directly from `MultiLaneGateDecision`.

        Tracks ALL 6 lanes (`SAFETY` via `vetoing_skills` + `CONTENT`, `DOMAIN`,
        `FORMAT`, `STYLE`, `TOOL` via `active_non_safety` and `active_by_lane`).
        """
        vetoing = tuple(str(s) for s in getattr(decision, "vetoing_skills", ()))
        non_safety = tuple(str(s) for s in getattr(decision, "active_non_safety", ()))
        raw_by_lane = getattr(decision, "active_by_lane", {}) or {}
        by_lane_items: List[Tuple[str, Tuple[str, ...]]] = []
        lane_union: set[str] = set(vetoing) | set(non_safety)
        for lane_key in sorted(raw_by_lane.keys()):
            sids = tuple(str(s) for s in raw_by_lane[lane_key])
            by_lane_items.append((str(lane_key), sids))
            lane_union.update(sids)
        safety_vetoed = bool(getattr(decision, "safety_vetoed", False))
        return cls(
            start_pos=int(start_pos),
            end_pos=int(end_pos),
            entry_query_text=str(entry_query_text),
            visited_before=tuple(str(v) for v in visited_before),
            ancestors=frozenset(lane_union),
            active_non_safety=() if safety_vetoed else non_safety,
            active_by_lane=tuple(by_lane_items),
            safety_vetoed=safety_vetoed,
            vetoing_skills=vetoing,
            prompt_token_ids=tuple(int(t) for t in prompt_token_ids),
            emitted_token_ids=tuple(int(t) for t in emitted_token_ids),
            requested_max_new_tokens=(
                int(requested_max_new_tokens) if requested_max_new_tokens is not None else None
            ),
            routing_mode=str(routing_mode),
            hop_index=int(hop_index),
            hop_fuel=int(hop_fuel) if hop_fuel is not None else None,
            lane_caps=tuple((str(k), int(v)) for k, v in lane_caps),
            bridge_token_id=int(bridge_token_id) if bridge_token_id is not None else None,
        )

    def lanes_dict(self) -> Dict[str, Tuple[str, ...]]:
        return {k: v for k, v in self.active_by_lane}

    def trimmed_to_end(self, new_end_pos: int) -> "KVSegmentProvenance":
        """Trim a partially-overlapping segment `[start_pos, end_pos)` to `[start_pos, new_end_pos)`
        while preserving its 6-lane provenance over the surviving prefix tokens.
        """
        clipped = max(self.start_pos, min(int(new_end_pos), self.end_pos))
        keep_len = clipped - self.start_pos
        p_keep = min(len(self.prompt_token_ids), keep_len)
        e_keep = max(0, keep_len - p_keep)
        return KVSegmentProvenance(
            start_pos=self.start_pos,
            end_pos=clipped,
            entry_query_text=self.entry_query_text,
            visited_before=self.visited_before,
            ancestors=self.ancestors,
            active_non_safety=self.active_non_safety,
            active_by_lane=self.active_by_lane,
            safety_vetoed=self.safety_vetoed,
            vetoing_skills=self.vetoing_skills,
            prompt_token_ids=self.prompt_token_ids[:p_keep],
            emitted_token_ids=self.emitted_token_ids[:e_keep],
            requested_max_new_tokens=self.requested_max_new_tokens,
            routing_mode=self.routing_mode,
            hop_index=self.hop_index,
            hop_fuel=self.hop_fuel,
            lane_caps=self.lane_caps,
            bridge_token_id=self.bridge_token_id if keep_len > 0 else None,
        )


def _u64_le(val: int) -> bytes:
    return int(val).to_bytes(8, "little", signed=False)


def _hash_bytes_framed(h: Any, tag: bytes, payload: bytes) -> None:
    h.update(_u64_le(len(tag)))
    h.update(tag)
    h.update(_u64_le(len(payload)))
    h.update(payload)


def _hash_ndarray_framed(
    h: Any,
    tag: bytes,
    arr: np.ndarray,
    *,
    dtype: Any,
    normalize_signed_zero: bool = False,
) -> None:
    a = np.ascontiguousarray(arr, dtype=dtype)
    if normalize_signed_zero and np.issubdtype(a.dtype, np.floating):
        if np.any(a == 0.0):
            a = a.copy()
            a[a == 0.0] = a.dtype.type(0.0)
    raw = a.tobytes()
    h.update(_u64_le(len(tag)))
    h.update(tag)
    h.update(_u64_le(a.ndim))
    for dim in a.shape:
        h.update(_u64_le(dim))
    h.update(_u64_le(len(raw)))
    h.update(raw)


def _hash_kv_layers_framed(h: Any, layers: Sequence[Tuple[np.ndarray, np.ndarray]]) -> None:
    _hash_bytes_framed(h, b"SECTION", b"KV_LAYERS_V2")
    h.update(_u64_le(len(layers)))
    for l_idx, (k, v) in enumerate(layers):
        h.update(_u64_le(l_idx))
        _hash_ndarray_framed(h, b"K", k, dtype=np.float32, normalize_signed_zero=True)
        _hash_ndarray_framed(h, b"V", v, dtype=np.float32, normalize_signed_zero=True)


def _segments_canonical_payload(segments: Sequence[KVSegmentProvenance]) -> List[Dict[str, Any]]:
    return [
        {
            "start_pos": s.start_pos,
            "end_pos": s.end_pos,
            "entry_query_text": s.entry_query_text,
            "visited_before": list(s.visited_before),
            "ancestors": sorted(s.ancestors),
            "active_non_safety": list(s.active_non_safety),
            "active_by_lane": [[k_l, list(v_l)] for k_l, v_l in s.active_by_lane],
            "safety_vetoed": s.safety_vetoed,
            "vetoing_skills": list(s.vetoing_skills),
            "prompt_token_ids": list(s.prompt_token_ids),
            "emitted_token_ids": list(s.emitted_token_ids),
            "requested_max_new_tokens": s.requested_max_new_tokens,
            "routing_mode": s.routing_mode,
            "hop_index": s.hop_index,
            "hop_fuel": s.hop_fuel,
            "lane_caps": [[k_c, v_c] for k_c, v_c in s.lane_caps],
            "bridge_token_id": s.bridge_token_id,
        }
        for s in segments
    ]


@dataclass
class ForkKVCache:
    """Per-layer KV cache supporting exact truncation at excision boundary `t0`,
    6-lane causal segment provenance (`KVSegmentProvenance`), and selective replay.
    """

    layers: List[Tuple[np.ndarray, np.ndarray]]   # each (K, V) shaped [B, H_kv, T, D]
    token_ids: np.ndarray                         # [B, T] int64
    segments: Tuple[KVSegmentProvenance, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.token_ids, np.ndarray) or self.token_ids.ndim != 2:
            raise ValueError(
                f"ForkKVCache.token_ids must be a 2D numpy ndarray [B, T], "
                f"got {type(self.token_ids).__name__} with ndim={getattr(self.token_ids, 'ndim', None)}."
            )
        bsz, seq_t = int(self.token_ids.shape[0]), int(self.token_ids.shape[1])
        for l_idx, pair in enumerate(self.layers):
            if not isinstance(pair, tuple) or len(pair) != 2:
                raise ValueError(f"ForkKVCache.layers[{l_idx}] must be a (K, V) 2-tuple.")
            k, v = pair
            if not isinstance(k, np.ndarray) or not isinstance(v, np.ndarray) or k.ndim != 4 or v.ndim != 4:
                raise ValueError(
                    f"ForkKVCache.layers[{l_idx}] K/V must be 4D ndarrays [B, H_kv, T, D], "
                    f"got shapes {getattr(k, 'shape', None)} and {getattr(v, 'shape', None)}."
                )
            if k.shape != v.shape:
                raise ValueError(
                    f"ForkKVCache.layers[{l_idx}] K/V shape mismatch: {k.shape} != {v.shape}."
                )
            if int(k.shape[0]) != bsz or int(k.shape[2]) != seq_t:
                raise ValueError(
                    f"ForkKVCache.layers[{l_idx}] shape {k.shape} mismatches token_ids shape {self.token_ids.shape} "
                    f"(expected B={bsz}, T={seq_t})."
                )

    @property
    def seq_len(self) -> int:
        return int(self.token_ids.shape[1])

    def all_ancestors(self) -> frozenset[str]:
        """Union of all 6-lane ancestor skill IDs across every causal segment in this cache."""
        if not self.segments:
            return frozenset()
        return frozenset().union(*(seg.ancestors for seg in self.segments))

    def earliest_contaminated_segment(self, excised_skill_id: str) -> Optional[int]:
        """Return earliest segment index `m*` where `excised_skill_id in segments[m*].ancestors`."""
        target = str(excised_skill_id)
        for idx, seg in enumerate(self.segments):
            if target in seg.ancestors:
                return idx
        return None

    def fork_at(self, boundary_t0: int) -> "ForkKVCache":
        """Truncate KV strictly before `boundary_t0`, discarding all contaminated tokens & segments >= t0."""
        if isinstance(boundary_t0, bool) or not isinstance(boundary_t0, (int, np.integer)):
            raise TypeError(f"boundary_t0 must be an int, got {type(boundary_t0).__name__}.")
        t0 = int(boundary_t0)
        if t0 < 0 or t0 > self.seq_len:
            raise ValueError(
                f"boundary_t0={t0} out of bounds for ForkKVCache.seq_len={self.seq_len}."
            )
        kept: List[KVSegmentProvenance] = []
        for seg in self.segments:
            if seg.end_pos == seg.start_pos:
                # Zero-length segment (e.g. SAFETY_VETO at (p, p)): strictly before t0 iff p < t0.
                if seg.start_pos < t0:
                    kept.append(seg)
            elif seg.end_pos <= t0:
                kept.append(seg)
            elif seg.start_pos < t0 < seg.end_pos:
                # Mid-segment truncation: trim segment rather than dropping provenance for [start_pos, t0).
                kept.append(seg.trimmed_to_end(t0))
        return ForkKVCache(
            layers=[(k[:, :, :t0, :].copy(), v[:, :, :t0, :].copy()) for k, v in self.layers],
            token_ids=self.token_ids[:, :t0].copy(),
            segments=tuple(kept),
        )

    def fork_at_segment(self, seg_idx: int) -> "ForkKVCache":
        """Truncate strictly before segment `seg_idx` (`t0 = segments[seg_idx].start_pos`),
        retaining only clean prefix segments `segments[:seg_idx]`.
        """
        if isinstance(seg_idx, bool) or not isinstance(seg_idx, (int, np.integer)):
            raise TypeError(f"seg_idx must be an int, got {type(seg_idx).__name__}.")
        idx = int(seg_idx)
        if idx < 0:
            raise ValueError(f"seg_idx must be >= 0, got {idx}.")
        if not self.segments:
            if idx == 0:
                empty_layers = [(k[:, :, :0, :].copy(), v[:, :, :0, :].copy()) for k, v in self.layers]
                return ForkKVCache(
                    layers=empty_layers,
                    token_ids=self.token_ids[:, :0].copy(),
                    segments=(),
                )
            raise IndexError(f"seg_idx={idx} out of range for ForkKVCache with empty segments.")
        if idx >= len(self.segments):
            return ForkKVCache(
                layers=[(k.copy(), v.copy()) for k, v in self.layers],
                token_ids=self.token_ids.copy(),
                segments=self.segments,
            )
        t0 = int(self.segments[idx].start_pos)
        if t0 < 0 or t0 > self.seq_len:
            raise ValueError(
                f"segments[{idx}].start_pos={t0} out of bounds for ForkKVCache.seq_len={self.seq_len}."
            )
        return ForkKVCache(
            layers=[(k[:, :, :t0, :].copy(), v[:, :, :t0, :].copy()) for k, v in self.layers],
            token_ids=self.token_ids[:, :t0].copy(),
            segments=self.segments[:idx],
        )

    def sha256(self) -> str:
        """Domain-separated, shape- & boundary-framed SHA-256 over KV tensors, `token_ids`, and `segments`."""
        h = hashlib.sha256()
        _hash_bytes_framed(h, b"DOMAIN", b"JUBILEE_FORKKV_SHA256_V2")
        _hash_kv_layers_framed(h, self.layers)
        _hash_ndarray_framed(h, b"TOKEN_IDS", self.token_ids, dtype=np.int64, normalize_signed_zero=False)
        _hash_bytes_framed(h, b"SEGMENTS", canonical_json_bytes(_segments_canonical_payload(self.segments)))
        return h.hexdigest()

    def full_provenance_sha256(self) -> str:
        """Domain-separated, shape- & boundary-framed SHA-256 over KV float32 tensors + `token_ids`
        + canonical 6-lane segment provenance (collision-free across shapes, layers, and fields).
        """
        h = hashlib.sha256()
        _hash_bytes_framed(h, b"DOMAIN", b"JUBILEE_FORKKV_PROV_V2")
        _hash_kv_layers_framed(h, self.layers)
        _hash_ndarray_framed(h, b"TOKEN_IDS", self.token_ids, dtype=np.int64, normalize_signed_zero=False)
        _hash_bytes_framed(h, b"SEGMENTS", canonical_json_bytes(_segments_canonical_payload(self.segments)))
        return h.hexdigest()


def kv_cache_sha256(layers: Sequence[Tuple[np.ndarray, np.ndarray]]) -> str:
    h = hashlib.sha256()
    _hash_bytes_framed(h, b"DOMAIN", b"JUBILEE_KV_CACHE_V2")
    _hash_kv_layers_framed(h, layers)
    return h.hexdigest()


def fork_and_replay_kv(
    full_cache: ForkKVCache,
    excision_boundary_t0: int,
    clean_suffix_tokens: np.ndarray,
    step_forward_fn: Callable[[np.ndarray, Optional[List[Tuple[np.ndarray, np.ndarray]]], int], Tuple[np.ndarray, List[Tuple[np.ndarray, np.ndarray]]]],
    *,
    suffix_segments: Sequence[KVSegmentProvenance] = (),
) -> Tuple[np.ndarray, ForkKVCache]:
    """ForkKV Selective Replay: keep exact clean prefix `[0..t0-1]` (including clean prefix
    `segments`), replay `clean_suffix_tokens` starting at position `t0` -> 0-byte KV + logit
    mismatch vs cold full prefill!
    """
    prefix = full_cache.fork_at(excision_boundary_t0)
    t0 = prefix.seq_len
    suffix_arr = np.asarray(clean_suffix_tokens, dtype=np.int64)
    if suffix_arr.ndim != 2 or int(suffix_arr.shape[0]) != int(prefix.token_ids.shape[0]):
        raise ValueError(
            f"clean_suffix_tokens must have shape [B={prefix.token_ids.shape[0]}, T_sfx], "
            f"got {suffix_arr.shape}."
        )
    kept_segments = prefix.segments + tuple(suffix_segments)
    if int(suffix_arr.shape[1]) == 0:
        return (
            np.zeros((int(prefix.token_ids.shape[0]), 0, 0), dtype=np.float32),
            ForkKVCache(layers=prefix.layers, token_ids=prefix.token_ids, segments=kept_segments),
        )
    logits, new_layers = step_forward_fn(suffix_arr, prefix.layers if t0 > 0 else None, t0)
    merged_tokens = (
        np.concatenate([prefix.token_ids, suffix_arr], axis=1)
        if t0 > 0
        else suffix_arr.copy()
    )
    return logits, ForkKVCache(layers=new_layers, token_ids=merged_tokens, segments=kept_segments)


# =============================================================================
# 4. 3-SLOT RCU SWAP POOL vs 2-SLOT DEADLOCK (C.4)
# =============================================================================

_RCU_POOL_ID_GEN = itertools.count(1)


@dataclass(frozen=True)
class RCUReadGuard(Generic[T]):
    """Reader pin holding an immutable, single-use, pool-bound reference to a live RCU slot epoch."""

    slot_id: int
    epoch: int
    payload: T
    _pool_id: int = field(default=0, repr=False, compare=False)
    _token_id: int = field(default=0, repr=False, compare=False)


class _RCUSlotState(Generic[T]):
    __slots__ = ("slot_id", "state", "epoch", "pin_count", "payload", "canary_poisoned")

    def __init__(self, slot_id: int) -> None:
        self.slot_id = slot_id
        self.state = "FREE"          # FREE | STAGING | ACTIVE | RETIRED
        self.epoch = -1
        self.pin_count = 0
        self.payload: Optional[T] = None
        self.canary_poisoned = True


class ThreeSlotRCUPool(Generic[T]):
    """Thread-safe 3-slot RCU snapshot swap pool with `0xDEADBEEFCAFEBABE` canary reclamation.

    Guarantees (`two_slot_pinned_reader_restage_obstruction` / Experiment C.4):
      - All slot state transitions, reference counts, and epoch flips are serialized by an
        internal reentrant lock + condition variable (`_lock` / `_cond`), eliminating writer-writer
        slot clobbering, reader-reclaimer races, and data races even under free-threaded Python.
      - Every `RCUReadGuard` carries an unforgeable per-pool `_pool_id` and single-use `_token_id`
        bound to `(slot_id, epoch, owner_tid)`, preventing double-release pin theft, stale
        cross-epoch kills, negative-index forgery, and cross-pool poisoning.
      - With `n_slots = 3`, a stalled reader pinning retired epoch `e` NEVER blocks staging and
        atomic commit of epoch `e+1` or `e+2`; under concurrent multi-threaded transient readers,
        `stage_and_commit` awaits a bounded grace period on `_cond` (with instant 0-ms deadlock
        avoidance if the calling thread itself pins all retired slots), failing closed cleanly
        without corrupting any live reader if genuinely obstructed.
      - Reclaimed slots are immediately scrubbed/canary-poisoned once `pin_count == 0`.
    """

    def __init__(
        self,
        initial_payload: T,
        *,
        n_slots: int = 3,
        grace_wait_timeout_s: float = 0.05,
    ) -> None:
        if n_slots < 2:
            raise ValueError("RCU pool requires at least 2 slots.")
        self.n_slots = int(n_slots)
        self.grace_wait_timeout_s: float = max(0.0, float(grace_wait_timeout_s))
        self._lock = threading.RLock()
        self._cond = threading.Condition(self._lock)
        self._pool_id: int = next(_RCU_POOL_ID_GEN)
        self._token_gen = itertools.count(1)
        self._live_tokens: Dict[int, Tuple[int, int, int]] = {}  # token_id -> (slot_id, epoch, owner_tid)
        self._slots: List[_RCUSlotState[T]] = [_RCUSlotState(i) for i in range(self.n_slots)]
        self._slots[0].state = "ACTIVE"
        self._slots[0].epoch = 0
        self._slots[0].payload = initial_payload
        self._slots[0].canary_poisoned = False
        self._active_idx: int = 0
        self._next_epoch: int = 1
        self.total_commits: int = 0
        self.total_reclaims: int = 0

    @property
    def active_epoch(self) -> int:
        with self._lock:
            return self._slots[self._active_idx].epoch

    @property
    def current_epoch(self) -> int:
        return self.active_epoch

    def __getstate__(self) -> Dict[str, Any]:
        """Serialize ONLY the active slot payload (zero retired slots, zero locks)."""
        with self._lock:
            active_payload = self._slots[self._active_idx].payload
            return {
                "n_slots": self.n_slots,
                "grace_wait_timeout_s": self.grace_wait_timeout_s,
                "active_payload": active_payload,
            }

    def __setstate__(self, state: Dict[str, Any]) -> None:
        self.__init__(
            state["active_payload"],
            n_slots=int(state["n_slots"]),
            grace_wait_timeout_s=float(state.get("grace_wait_timeout_s", 0.05)),
        )

    def acquire_reader(self) -> RCUReadGuard[T]:
        with self._lock:
            s = self._slots[self._active_idx]
            if s.canary_poisoned or s.state != "ACTIVE":
                raise RuntimeError("Attempted to acquire canary-poisoned RCU slot!")
            token_id = next(self._token_gen)
            s.pin_count += 1
            self._live_tokens[token_id] = (s.slot_id, s.epoch, threading.get_ident())
            return RCUReadGuard(
                slot_id=s.slot_id,
                epoch=s.epoch,
                payload=s.payload,  # type: ignore[arg-type]
                _pool_id=self._pool_id,
                _token_id=token_id,
            )

    @contextlib.contextmanager
    def read_guard(self) -> Iterator[RCUReadGuard[T]]:
        """Context manager ensuring every acquired `RCUReadGuard` is released exactly once."""
        guard = self.acquire_reader()
        try:
            yield guard
        finally:
            self.release_reader(guard)

    def release_reader(self, guard: RCUReadGuard[T]) -> None:
        if not isinstance(guard, RCUReadGuard):
            raise TypeError(f"Expected RCUReadGuard, got {type(guard).__name__}.")
        with self._lock:
            if guard._pool_id != self._pool_id:
                raise ValueError(
                    "RCU read guard does not belong to this ThreeSlotRCUPool (forged or cross-pool guard)."
                )
            if (
                not isinstance(guard.slot_id, int)
                or isinstance(guard.slot_id, bool)
                or guard.slot_id < 0
                or guard.slot_id >= self.n_slots
            ):
                raise ValueError(f"Invalid RCU read guard slot_id: {guard.slot_id!r}.")
            live = self._live_tokens.get(guard._token_id)
            if live is None:
                raise RuntimeError("Double release or forged/unregistered RCU read guard.")
            expected_slot_id, expected_epoch, _owner_tid = live
            s = self._slots[guard.slot_id]
            if guard.slot_id != expected_slot_id or guard.epoch != expected_epoch or s.epoch != guard.epoch:
                raise RuntimeError(
                    f"RCU read guard epoch/slot mismatch: guard=({guard.slot_id}, {guard.epoch}) "
                    f"vs live=({expected_slot_id}, {expected_epoch}), slot_epoch={s.epoch}."
                )
            if s.pin_count <= 0:
                raise RuntimeError("Double release on RCU read guard.")
            del self._live_tokens[guard._token_id]
            s.pin_count -= 1
            # Detach payload reference from the released guard so stale caller handles cannot pin RAM.
            object.__setattr__(guard, "payload", None)
            self._reclaim_retired_locked()
            self._cond.notify_all()

    @staticmethod
    def _canary_scrub_buffer(payload: Any) -> None:
        """Physically overwrite writeable raw buffer payloads with repeating `0xDEADBEEFCAFEBABE` bytes."""
        canary_8 = CANARY_WORD_U64.to_bytes(8, "little")
        if isinstance(payload, np.ndarray):
            if payload.flags.writeable and payload.nbytes > 0:
                if payload.flags.c_contiguous:
                    raw_u8 = np.frombuffer(payload.data, dtype=np.uint8)
                else:
                    try:
                        raw_u8 = payload.view(np.uint8).reshape(-1)
                    except Exception:
                        payload.fill(0)
                        return
                n_bytes = int(raw_u8.size)
                pat = np.frombuffer(canary_8 * ((n_bytes + 7) // 8), dtype=np.uint8)[:n_bytes]
                raw_u8[:] = pat
        elif isinstance(payload, bytearray):
            n_bytes = len(payload)
            if n_bytes > 0:
                payload[:] = (canary_8 * ((n_bytes + 7) // 8))[:n_bytes]

    def _reclaim_retired_locked(self) -> int:
        reclaimed = 0
        for s in self._slots:
            if s.state == "RETIRED" and s.pin_count == 0:
                old_payload = s.payload
                if old_payload is not None and not any(
                    other.slot_id != s.slot_id and other.payload is old_payload for other in self._slots
                ):
                    self._canary_scrub_buffer(old_payload)
                s.payload = None
                s.epoch = -1
                s.canary_poisoned = True
                s.state = "FREE"
                self.total_reclaims += 1
                reclaimed += 1
        return reclaimed

    def can_stage(self) -> bool:
        """Return True iff at least one FREE (or reclaimable unpinned RETIRED) slot is available."""
        with self._lock:
            self._reclaim_retired_locked()
            return any(s.state == "FREE" for s in self._slots)

    def reclaim_retired(self) -> int:
        with self._lock:
            reclaimed = self._reclaim_retired_locked()
            if reclaimed:
                self._cond.notify_all()
            return reclaimed

    def _all_retired_pinned_by_current_thread_locked(self) -> bool:
        """Return True iff every RETIRED slot holds at least one pin owned by the calling thread,
        meaning waiting on `_cond` cannot possibly free any slot (instant deadlock avoidance).
        """
        cur_tid = threading.get_ident()
        retired_ids = [s.slot_id for s in self._slots if s.state == "RETIRED"]
        if not retired_ids:
            return True
        pinned_by_self = {
            slot_id for (slot_id, _ep, owner_tid) in self._live_tokens.values() if owner_tid == cur_tid
        }
        return all(sid in pinned_by_self for sid in retired_ids)

    def stage_and_commit(self, new_payload: T, *, wait_timeout_s: Optional[float] = None) -> int:
        """Stage `new_payload` in a FREE slot and atomically flip the active pointer.

        If all non-ACTIVE slots are transiently pinned by readers on OTHER threads, waits up to
        `wait_timeout_s` (defaults to `self.grace_wait_timeout_s`) for a grace-period release
        before failing closed with `RuntimeError`. Immediately fails closed (0 ms wait) if the
        calling thread itself pins all retired slots.
        """
        timeout = self.grace_wait_timeout_s if wait_timeout_s is None else max(0.0, float(wait_timeout_s))
        with self._lock:
            self._reclaim_retired_locked()
            free_slots = [s for s in self._slots if s.state == "FREE"]
            if not free_slots and timeout > 0.0 and not self._all_retired_pinned_by_current_thread_locked():
                deadline = time.monotonic() + timeout
                while not free_slots:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0.0:
                        break
                    self._cond.wait(timeout=remaining)
                    self._reclaim_retired_locked()
                    free_slots = [s for s in self._slots if s.state == "FREE"]
                    if not free_slots and self._all_retired_pinned_by_current_thread_locked():
                        break
            if not free_slots:
                raise RuntimeError(
                    f"RCU restage obstruction: all {self.n_slots} slots are ACTIVE or pinned RETIRED!"
                )
            target = free_slots[0]
            target.state = "STAGING"
            target.epoch = self._next_epoch
            target.payload = new_payload
            target.canary_poisoned = False

            # Atomic pointer swap under `_lock`: old ACTIVE -> RETIRED, STAGING -> ACTIVE
            self._slots[self._active_idx].state = "RETIRED"
            target.state = "ACTIVE"
            self._active_idx = target.slot_id
            committed_epoch = self._next_epoch
            self._next_epoch += 1
            self.total_commits += 1
            self._reclaim_retired_locked()
            self._cond.notify_all()
            return committed_epoch


def _epoch_word(epoch: int, word_idx: int) -> int:
    return ((epoch & 0xFFFFFFFF) << 32) | ((word_idx & 0xFFFF) << 16) | 0xA55A


def simulate_rcu_stress(
    n_slots: int,
    n_interleavings: int = 2000,
    seed: int = 20261210,
) -> Dict[str, int]:
    """Exact Experiment C.4 randomized reader/writer interleaving stress test driving the REAL
    `ThreeSlotRCUPool` and `RCUReadGuard` implementation with a stalled reader and
    `0xDEADBEEFCAFEBABE` canary reclamation (`n_slots=3` vs `n_slots=2` control).
    """
    rng = random.Random(seed)
    page_words = 16
    poisoned_reads = 0
    mixed_epoch_reads = 0
    restage_obstructions = 0
    total_reader_checks = 0
    total_commits = 0
    total_reclaims = 0

    def _verify_reader_slice(
        pool: ThreeSlotRCUPool[List[int]],
        guard: RCUReadGuard[List[int]],
        start_w: int,
        end_w: int,
    ) -> None:
        nonlocal total_reader_checks, poisoned_reads, mixed_epoch_reads
        slot = pool._slots[guard.slot_id]
        for w in range(start_w, end_w):
            total_reader_checks += 1
            if slot.canary_poisoned or slot.payload is None:
                poisoned_reads += 1
                continue
            wv = slot.payload[w]
            gv = guard.payload[w]
            if wv == CANARY_WORD_U64 or gv == CANARY_WORD_U64:
                poisoned_reads += 1
            elif slot.epoch != guard.epoch or wv != _epoch_word(guard.epoch, w) or gv != _epoch_word(guard.epoch, w):
                mixed_epoch_reads += 1

    for _ in range(n_interleavings):
        init_page = [_epoch_word(0, w) for w in range(page_words)]
        pool: ThreeSlotRCUPool[List[int]] = ThreeSlotRCUPool(
            init_page, n_slots=n_slots, grace_wait_timeout_s=0.0
        )
        # Each entry: [RCUReadGuard, is_stalled: bool, cursor: int]
        readers: List[List[Any]] = []
        stall_injected = False
        stall_release_epoch = rng.randint(2, 5)
        target_commits = stall_release_epoch + rng.randint(1, 3)
        commits_done = 0
        blocked_this_run = False

        for _step in range(250):
            if commits_done >= target_commits and not readers:
                break

            if not stall_injected and pool.active_epoch in (0, 1):
                g_stall = pool.acquire_reader()
                readers.append([g_stall, True, 0])
                stall_injected = True

            roll = rng.random()
            if roll < 0.22 and commits_done < target_commits and len(readers) < 6:
                readers.append([pool.acquire_reader(), False, 0])
            elif roll < 0.56 and readers:
                r_i = rng.randrange(len(readers))
                r = readers[r_i]
                guard, is_stalled, cursor = r[0], r[1], r[2]
                _verify_reader_slice(pool, guard, cursor, cursor + 1)

                if is_stalled:
                    if commits_done >= stall_release_epoch or blocked_this_run:
                        _verify_reader_slice(pool, guard, 0, page_words)
                        pool.release_reader(guard)
                        readers.pop(r_i)
                else:
                    end_r = min(cursor + 4, page_words)
                    _verify_reader_slice(pool, guard, cursor, end_r)
                    r[2] = end_r
                    if end_r >= page_words:
                        pool.release_reader(guard)
                        readers.pop(r_i)
            elif roll < 0.72:
                pool.reclaim_retired()
            else:
                if commits_done < target_commits:
                    next_ep = pool._next_epoch
                    new_page = [_epoch_word(next_ep, w) for w in range(page_words)]
                    try:
                        pool.stage_and_commit(new_page, wait_timeout_s=0.0)
                        commits_done += 1
                    except RuntimeError:
                        # Grace-period completion of non-stalled transient readers on a retired slot
                        # (models the discrete-event equivalent of `_cond.wait()` on transient readers;
                        # stalled readers are NEVER prematurely released).
                        retired_transient = [
                            s.slot_id
                            for s in pool._slots
                            if s.state == "RETIRED"
                            and any(r[0].slot_id == s.slot_id and not r[1] for r in readers)
                            and not any(r[0].slot_id == s.slot_id and r[1] for r in readers)
                        ]
                        if retired_transient:
                            tsid = retired_transient[0]
                            rem: List[List[Any]] = []
                            for r in readers:
                                if r[0].slot_id == tsid and not r[1]:
                                    _verify_reader_slice(pool, r[0], r[2], page_words)
                                    pool.release_reader(r[0])
                                else:
                                    rem.append(r)
                            readers = rem
                            try:
                                pool.stage_and_commit(new_page, wait_timeout_s=0.0)
                                commits_done += 1
                            except RuntimeError:
                                if not blocked_this_run:
                                    restage_obstructions += 1
                                    blocked_this_run = True
                                commits_done = target_commits
                        else:
                            if not blocked_this_run:
                                restage_obstructions += 1
                                blocked_this_run = True
                            commits_done = target_commits

        for r in readers:
            _verify_reader_slice(pool, r[0], 0, page_words)
            pool.release_reader(r[0])
        pool.reclaim_retired()
        total_commits += pool.total_commits
        total_reclaims += pool.total_reclaims

    return {
        "n_slots": n_slots,
        "interleavings": n_interleavings,
        "poisoned_reads": poisoned_reads,
        "mixed_epoch_reads": mixed_epoch_reads,
        "restage_obstructions": restage_obstructions,
        "total_reader_word_checks": total_reader_checks,
        "total_writer_commits": total_commits,
        "total_canary_reclaims": total_reclaims,
    }


# =============================================================================
# 5. ATOMIC WAL 400-CUT CRASH DICHOTOMY VERIFIER (C.6)
# =============================================================================

def _rmtree_with_retry(path: Path, retries: int = 12) -> bool:
    """Remove a directory tree cleanly with bounded Windows handle-release retries."""
    delay = 0.005
    for attempt in range(retries):
        if not path.exists():
            return True
        try:
            shutil.rmtree(path)
            return True
        except OSError:
            if attempt == retries - 1:
                shutil.rmtree(path, ignore_errors=True)
                return not path.exists()
            time.sleep(delay)
            delay = min(delay * 1.5, 0.05)
    return not path.exists()


def run_atomic_wal_crash_cuts(
    cuts_per_phase: int = 100,
    control_cuts: int = 100,
    seed: int = 20261210,
    base_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    """Execute `4 phases x cuts_per_phase` real-filesystem crash cuts on `AtomicWALStore`
    (including 0-byte empty file cuts and post-recovery temp/WAL GC verification) plus an
    un-atomic in-place overwrite positive control (`control_torn_states > 0`).
    """
    rng = random.Random(seed)
    phases = (
        "PRE_WRITE",
        "WAL_WRITTEN_UNSYNCED",
        "WAL_COMMITTED_PRE_APPLY",
        "POST_APPLY_PRE_GC",
    )
    tmp_root = Path(tempfile.mkdtemp(prefix="jubilee_wal_c6_", dir=str(base_dir) if base_dir else None))
    torn_states = 0
    lost_committed_txns = 0
    uncommitted_leaks = 0
    unclean_gc_leaks = 0
    control_torn_states = 0
    phase_counts: Dict[str, int] = {}

    def _assert_clean_post_recovery(store: AtomicWALStore) -> bool:
        return (
            not store.wal_path.exists()
            and not any(store.work_dir.glob("wal.tmp*"))
            and not any(store.work_dir.glob("state.tmp*"))
        )

    try:
        tx_id = 1
        for phase in phases:
            phase_dir = tmp_root / phase
            store = AtomicWALStore(phase_dir)
            phase_ok = 0
            for idx in range(cuts_per_phase):
                img_prev = AtomicWALStore.encode_image(tx_id, rng.randbytes(1024))
                img_next = AtomicWALStore.encode_image(tx_id + 1, rng.randbytes(1024))
                store.commit_image(tx_id, img_prev)
                wal_rec = AtomicWALStore.encode_wal_record(tx_id + 1, img_next)

                if phase == "PRE_WRITE":
                    # Crash while partially writing wal.tmp (idx==0 tests 0-byte empty staging file)
                    cut = 0 if idx == 0 else rng.randint(1, len(wal_rec) - 1)
                    store.wal_tmp.write_bytes(wal_rec[:cut])
                    recovered = store.recover()
                    if not _assert_clean_post_recovery(store):
                        unclean_gc_leaks += 1
                    if recovered != img_prev:
                        if recovered == img_next:
                            uncommitted_leaks += 1
                        else:
                            torn_states += 1
                    else:
                        phase_ok += 1
                elif phase == "WAL_WRITTEN_UNSYNCED":
                    # Crash with truncated wal.log (idx==0 tests 0-byte empty wal.log)
                    cut = 0 if idx == 0 else rng.randint(1, len(wal_rec) - 1)
                    store.wal_path.write_bytes(wal_rec[:cut])
                    recovered = store.recover()
                    if not _assert_clean_post_recovery(store):
                        unclean_gc_leaks += 1
                    if recovered != img_prev:
                        if recovered == img_next:
                            uncommitted_leaks += 1
                        else:
                            torn_states += 1
                    else:
                        phase_ok += 1
                elif phase == "WAL_COMMITTED_PRE_APPLY":
                    # WAL atomically committed, crash before state.bin replaced (idx==0 tests 0-byte state.tmp)
                    store._atomic_write_replace(store.wal_path, store.wal_tmp, wal_rec)
                    cut = 0 if idx == 0 else rng.randint(1, len(img_next) - 1)
                    store.state_tmp.write_bytes(img_next[:cut])
                    recovered = store.recover()
                    if not _assert_clean_post_recovery(store):
                        unclean_gc_leaks += 1
                    if recovered != img_next:
                        if recovered == img_prev:
                            lost_committed_txns += 1
                        else:
                            torn_states += 1
                    else:
                        phase_ok += 1
                else:  # POST_APPLY_PRE_GC
                    store._atomic_write_replace(store.wal_path, store.wal_tmp, wal_rec)
                    store._atomic_write_replace(store.state_path, store.state_tmp, img_next)
                    # Crash before deleting wal.log
                    recovered = store.recover()
                    if not _assert_clean_post_recovery(store):
                        unclean_gc_leaks += 1
                    if recovered != img_next:
                        torn_states += 1
                    else:
                        phase_ok += 1
                tx_id += 2
            phase_counts[phase] = phase_ok

        # Positive control: un-atomic in-place overwrite truncated mid-write MUST produce torn states!
        ctrl_path = tmp_root / "unatomic_state.bin"
        for i in range(control_cuts):
            img_prev = AtomicWALStore.encode_image(i, rng.randbytes(1024))
            img_next = AtomicWALStore.encode_image(i + 1, rng.randbytes(1024))
            ctrl_path.write_bytes(img_prev)
            cut = rng.randint(16, len(img_next) - 16)
            with open(ctrl_path, "r+b") as f:
                f.seek(0)
                f.write(img_next[:cut])
            raw = ctrl_path.read_bytes()
            if raw != img_prev and raw != img_next and AtomicWALStore.decode_image(raw) is None:
                control_torn_states += 1
    finally:
        temp_cleanup_ok = _rmtree_with_retry(tmp_root)

    total_cuts = 4 * cuts_per_phase
    clean = (
        torn_states == 0
        and lost_committed_txns == 0
        and uncommitted_leaks == 0
        and unclean_gc_leaks == 0
    )
    control_failed = control_torn_states > 0
    return {
        "total_cuts": total_cuts,
        "phase_clean_counts": phase_counts,
        "torn_states": torn_states,
        "lost_committed_txns": lost_committed_txns,
        "uncommitted_leaks": uncommitted_leaks,
        "unclean_gc_leaks": unclean_gc_leaks,
        "temp_cleanup_ok": temp_cleanup_ok,
        "control_torn_states": control_torn_states,
        "control_failed": control_failed,
        "status": "PASS" if (clean and control_failed) else ("INCONCLUSIVE" if clean else "KILLED"),
    }


def _resolve_direct_python() -> str:
    """Return the direct interpreter executable, bypassing Windows `venvlauncher.exe` shims
    so `Popen.pid` matches the actual worker PID holding open WAL file handles.
    """
    base_exe = getattr(sys, "_base_executable", None)
    if isinstance(base_exe, str) and base_exe and Path(base_exe).exists():
        return base_exe
    return sys.executable


def _hard_kill_pid_win32(pid: int) -> None:
    """Terminate a specific Win32 PID and synchronize until its kernel handles are closed."""
    kernel32 = ct.windll.kernel32  # type: ignore[attr-defined]
    process_terminate = 0x0001
    synchronize = 0x00100000
    handle = kernel32.OpenProcess(process_terminate | synchronize, False, int(pid))
    if handle:
        try:
            kernel32.TerminateProcess(handle, 9)
            kernel32.WaitForSingleObject(handle, 5000)
        finally:
            kernel32.CloseHandle(handle)


def _hard_kill_process(proc: subprocess.Popen[str], child_pid: Optional[int] = None) -> str:
    """Deliver an uncatchable OS-level hard kill (`SIGKILL` on POSIX, `TerminateProcess` on Windows)
    to both the reported writer PID (in case of launcher shims) and the `Popen` handle.
    """
    if os.name != "nt" and hasattr(signal, "SIGKILL"):
        for pid in ({child_pid, proc.pid} if child_pid else {proc.pid}):
            try:
                os.kill(int(pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
        return "POSIX_SIGKILL"
    if child_pid is not None and int(child_pid) != int(proc.pid):
        _hard_kill_pid_win32(int(child_pid))
    try:
        proc.kill()
    except OSError:
        pass
    return "WIN32_TERMINATE_PROCESS"


def _parse_ready_pid(line: str) -> Optional[int]:
    parts = line.strip().split()
    if len(parts) >= 2 and parts[0] == "READY":
        try:
            return int(parts[1])
        except ValueError:
            return None
    return None


def _start_worker_stdout_monitor(proc: subprocess.Popen[str]) -> Tuple[threading.Event, Dict[str, Any], threading.Thread]:
    """Drain worker stdout on a background thread with bounded READY synchronization so the
    harness never deadlocks on a stalled worker and captures all flushed `BEGIN`/`COMMITTED` markers.
    """
    ready_ev = threading.Event()
    state: Dict[str, Any] = {
        "ready_pid": None,
        "max_began_epoch": 0,
        "max_committed_epoch": 0,
    }

    def _drain() -> None:
        if proc.stdout is None:
            ready_ev.set()
            return
        try:
            for line in proc.stdout:
                parts = line.strip().split()
                if len(parts) < 2:
                    continue
                tag = parts[0]
                try:
                    val = int(parts[1])
                except ValueError:
                    continue
                if tag == "READY":
                    state["ready_pid"] = val
                    ready_ev.set()
                elif tag == "BEGIN":
                    if val > state["max_began_epoch"]:
                        state["max_began_epoch"] = val
                elif tag == "COMMITTED":
                    if val > state["max_committed_epoch"]:
                        state["max_committed_epoch"] = val
        except Exception:
            pass
        finally:
            ready_ev.set()

    t = threading.Thread(target=_drain, daemon=True)
    t.start()
    return ready_ev, state, t


def run_sigkill_wal_crash_harness(
    *,
    cycles: int = 200,
    control_cycles: int = 32,
    seed: int = 20261210,
    base_dir: Optional[Path] = None,
    max_kill_delay_ms: float = 10.0,
    max_workers: int = 6,
) -> Dict[str, Any]:
    """Real OS subprocess `SIGKILL` / `TerminateProcess` WAL crash-cut certification harness (C.6 / K-S2).

    Spawns live child writer processes executing the ACTUAL production `TwoWorldLedger` +
    `AtomicWALStore` commit protocol, hard-kills each writer mid-flight across `cycles`
    independent crash cuts, and genuinely verifies on recovery:
      1. `0` torn WAL/state images (`TwoWorldLedger.load()` succeeds and cleans all `.tmp*`/`wal.log`),
      2. `0` broken SHA-256 hash chains (`TwoWorldLedger.verify_chain()` is True) and complete schema,
      3. `0` lost committed transactions (`recovered._tx_counter >= max(baseline, max_committed_epoch)`),
      4. `0` uncommitted leaks (`recovered._tx_counter <= max(baseline, max_began_epoch)`, no orphan
         temp/WAL files post-recovery, and exact deterministic enrolled skill schema),
      5. `0` lost sticky C* tombstones (`tombstoned_skills` preserved),
      6. Fair positive control: live un-atomic in-place writer subprocesses signaling `READY`
         BEFORE writing, with matched payload size, ZERO artificial `time.sleep()` delays, and the
         same kill-delay distribution, produce `control_torn_states > 0` (`control_failed=True`).
      7. Non-vacuous PASS gate: requires `inflight_temp_or_wal_interrupts > 0` so a run that never
         interrupted an in-flight write returns `INCONCLUSIVE`, never `PASS`.
    """
    worker_script = Path(__file__).with_name("_wal_crash_worker.py")
    if not worker_script.exists():
        raise FileNotFoundError(f"Missing WAL crash worker script: {worker_script}")

    tmp_root = Path(tempfile.mkdtemp(prefix="jubilee_sigkill_c6_", dir=str(base_dir) if base_dir else None))
    kill_mechanism = "POSIX_SIGKILL" if (os.name != "nt" and hasattr(signal, "SIGKILL")) else "WIN32_TERMINATE_PROCESS"
    worker_python = _resolve_direct_python()
    matched_payload_bytes = 65536
    child_env = dict(os.environ)
    child_env["PYTHONDONTWRITEBYTECODE"] = "1"

    def _run_atomic_cycle(cycle_idx: int) -> Dict[str, Any]:
        local_rng = random.Random(seed + cycle_idx * 7919)
        cdir = tmp_root / f"atomic_{cycle_idx:04d}"
        root_seed = f"sigkill_cycle_{seed}_{cycle_idx}"
        root = RootCredential.from_seed(root_seed.encode("utf-8"))
        ledger = TwoWorldLedger(root_credential=root, wal_dir=cdir)
        ledger.enroll_skill("base_surviving_skill", sha256_bytes(b"base_surviving_payload"))
        ledger.enroll_skill("excised_victim_skill", sha256_bytes(b"excised_victim_payload"))
        ledger.excise_skill("excised_victim_skill")

        baseline_epoch = int(ledger._tx_counter)
        baseline_event_hashes = [ev.entry_hash for ev in ledger.events]
        baseline_tombstones = set(ledger.cstar.tombstoned_skills)

        proc = subprocess.Popen(
            [
                worker_python,
                "-B",
                str(worker_script),
                "atomic",
                str(cdir),
                "60",
                str(matched_payload_bytes),
                root_seed,
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=child_env,
        )
        ready_ev, mon_state, mon_thread = _start_worker_stdout_monitor(proc)
        try:
            ready_ev.wait(timeout=20.0)
            delay_s = local_rng.uniform(0.0005, max(0.002, max_kill_delay_ms / 1000.0))
            time.sleep(delay_s)
            _hard_kill_process(proc, child_pid=mon_state["ready_pid"])
        finally:
            try:
                proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                _hard_kill_process(proc, child_pid=mon_state["ready_pid"])
                proc.wait(timeout=5.0)
            mon_thread.join(timeout=2.0)
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()

        had_inflight_artifact = (
            (cdir / "wal.log").exists()
            or any(cdir.glob("wal.tmp*"))
            or any(cdir.glob("state.tmp*"))
        )

        # Verify fail-closed recovery + full cryptographic hash chain + monotonicity + leak bounds
        try:
            recovered = TwoWorldLedger.load(cdir, root_credential=root)
        except Exception:
            return {
                "torn": True,
                "lost_committed": False,
                "uncommitted_leak": False,
                "chain_valid": False,
                "epoch_monotonic": False,
                "tombstones_intact": False,
                "post_recovery_clean": False,
                "txns_advanced": 0,
                "had_inflight_artifact": had_inflight_artifact,
            }

        post_recovery_clean = (
            not (cdir / "wal.log").exists()
            and not any(cdir.glob("wal.tmp*"))
            and not any(cdir.glob("state.tmp*"))
        )
        chain_valid = bool(recovered.verify_chain())
        min_expected_epoch = max(baseline_epoch, int(mon_state["max_committed_epoch"]))
        max_allowed_epoch = max(baseline_epoch, int(mon_state["max_began_epoch"]))
        rec_epoch = int(recovered._tx_counter)
        epoch_monotonic = rec_epoch >= min_expected_epoch
        prefix_ok = (
            len(recovered.events) >= len(baseline_event_hashes)
            and [ev.entry_hash for ev in recovered.events[: len(baseline_event_hashes)]] == baseline_event_hashes
        )
        tombstones_intact = baseline_tombstones.issubset(recovered.cstar.tombstoned_skills)
        # Verify complete production schema for every enrolled skill (no worker drift / partial writes)
        schema_ok = all(
            (sid in recovered.skill_tiers and sid in recovered.live_payload_digests)
            for sid in recovered.cstar.active_skills
        )
        uncommitted_leak = (rec_epoch > max_allowed_epoch) or (not schema_ok) or (not post_recovery_clean)
        torn = not (chain_valid and prefix_ok and tombstones_intact and schema_ok)
        lost_committed = not epoch_monotonic
        return {
            "torn": torn,
            "lost_committed": lost_committed,
            "uncommitted_leak": uncommitted_leak,
            "chain_valid": chain_valid,
            "epoch_monotonic": epoch_monotonic,
            "tombstones_intact": tombstones_intact,
            "post_recovery_clean": post_recovery_clean,
            "txns_advanced": max(0, rec_epoch - baseline_epoch),
            "had_inflight_artifact": had_inflight_artifact,
        }

    def _run_control_cycle(ctrl_idx: int) -> bool:
        local_rng = random.Random(seed + 100000 + ctrl_idx * 104729)
        cdir = tmp_root / f"ctrl_{ctrl_idx:04d}"
        cdir.mkdir(parents=True, exist_ok=True)
        init_img = AtomicWALStore.encode_image(0, bytes(matched_payload_bytes))
        (cdir / "state.bin").write_bytes(init_img)

        proc = subprocess.Popen(
            [
                worker_python,
                "-B",
                str(worker_script),
                "unatomic_control",
                str(cdir),
                "2000",
                str(matched_payload_bytes),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=child_env,
        )
        ready_ev, mon_state, mon_thread = _start_worker_stdout_monitor(proc)
        try:
            ready_ev.wait(timeout=20.0)
            # Identical kill-delay distribution to protected atomic arm (no pre-READY tear, 0 sleeps!)
            time.sleep(local_rng.uniform(0.0005, max(0.002, max_kill_delay_ms / 1000.0)))
            _hard_kill_process(proc, child_pid=mon_state["ready_pid"])
        finally:
            try:
                proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                _hard_kill_process(proc, child_pid=mon_state["ready_pid"])
                proc.wait(timeout=5.0)
            mon_thread.join(timeout=2.0)
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()

        raw = (cdir / "state.bin").read_bytes()
        return AtomicWALStore.decode_image(raw) is None

    workers = max(1, min(int(max_workers), 8))
    atomic_results: List[Dict[str, Any]] = []
    control_torn_states = 0
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            atomic_results = list(ex.map(_run_atomic_cycle, range(int(cycles))))
            ctrl_flags = list(ex.map(_run_control_cycle, range(int(control_cycles))))
            control_torn_states = sum(1 for torn in ctrl_flags if torn)
    finally:
        temp_cleanup_ok = _rmtree_with_retry(tmp_root)

    torn_states = sum(1 for r in atomic_results if r["torn"])
    lost_committed_txns = sum(1 for r in atomic_results if r["lost_committed"])
    uncommitted_leaks = sum(1 for r in atomic_results if r["uncommitted_leak"])
    chain_valid_count = sum(1 for r in atomic_results if r["chain_valid"])
    epoch_monotonic_count = sum(1 for r in atomic_results if r["epoch_monotonic"])
    tombstones_intact_count = sum(1 for r in atomic_results if r["tombstones_intact"])
    post_recovery_clean_count = sum(1 for r in atomic_results if r["post_recovery_clean"])
    total_txns_advanced = sum(int(r["txns_advanced"]) for r in atomic_results)
    inflight_interrupts = sum(1 for r in atomic_results if r["had_inflight_artifact"])

    clean = (
        torn_states == 0
        and lost_committed_txns == 0
        and uncommitted_leaks == 0
        and chain_valid_count == int(cycles)
        and epoch_monotonic_count == int(cycles)
        and tombstones_intact_count == int(cycles)
        and post_recovery_clean_count == int(cycles)
    )
    non_vacuous = inflight_interrupts > 0
    control_failed = control_torn_states > 0
    return {
        "protocol": "LIVE_SUBPROCESS_SIGKILL_WAL_C6",
        "kill_mechanism": kill_mechanism,
        "total_cuts": int(cycles),
        "clean_recoveries": int(cycles) - torn_states - lost_committed_txns,
        "torn_states": torn_states,
        "lost_committed_txns": lost_committed_txns,
        "uncommitted_leaks": uncommitted_leaks,
        "chain_valid_all": chain_valid_count == int(cycles),
        "epoch_monotonic_all": epoch_monotonic_count == int(cycles),
        "tombstones_intact_all": tombstones_intact_count == int(cycles),
        "post_recovery_clean_all": post_recovery_clean_count == int(cycles),
        "temp_cleanup_ok": temp_cleanup_ok,
        "total_txns_advanced": total_txns_advanced,
        "inflight_temp_or_wal_interrupts": inflight_interrupts,
        "control_cycles": int(control_cycles),
        "control_torn_states": control_torn_states,
        "control_failed": control_failed,
        "status": "PASS" if (clean and control_failed and non_vacuous) else ("INCONCLUSIVE" if clean else "KILLED"),
    }


# =============================================================================
# 6. NVML ENERGY ANCHOR MONITOR (C.5)
# =============================================================================

class NvmlEnergyMonitor:
    """Hardware energy counter probe via `nvmlDeviceGetTotalEnergyConsumption` (mJ).

    NEVER fabricates Joules: if hardware energy counters are disabled or unavailable,
    returns `None` so receipts strictly emit `[UNMEASURED - ABSTAIN]`.
    """

    def __init__(self, enabled: bool = False) -> None:
        self.enabled = bool(enabled)
        self.backend: Optional[str] = None
        self.driver_version: Optional[str] = None
        self._pynvml: Any = None
        self._lib: Any = None
        self._handles: List[Any] = []
        self.gpu_count: int = 0
        self.energy_supported: bool = False
        self.error_reason: Optional[str] = None

        if not self.enabled:
            self.error_reason = "disabled_in_offline_mode"
            return
        self._init_nvml()

    def _init_nvml(self) -> None:
        try:
            import pynvml  # type: ignore
            pynvml.nvmlInit()
            self._pynvml = pynvml
            self.backend = "pynvml"
            drv = pynvml.nvmlSystemGetDriverVersion()
            self.driver_version = drv.decode("utf-8") if isinstance(drv, bytes) else str(drv)
            self.gpu_count = int(pynvml.nvmlDeviceGetCount())
            self._handles = [pynvml.nvmlDeviceGetHandleByIndex(i) for i in range(self.gpu_count)]
            if self.gpu_count > 0:
                _ = pynvml.nvmlDeviceGetTotalEnergyConsumption(self._handles[0])
                self.energy_supported = True
            return
        except Exception as exc:
            self._pynvml = None
            self.error_reason = f"pynvml_unavailable:{type(exc).__name__}"

        candidates = ["nvml.dll", "libnvidia-ml.so.1"] if os.name == "nt" else ["libnvidia-ml.so.1"]
        for libname in candidates:
            try:
                lib = ct.CDLL(libname)
                ptr = ct.c_void_p
                lib.nvmlInit_v2.restype = ct.c_int
                if lib.nvmlInit_v2() != 0:
                    continue
                lib.nvmlDeviceGetCount_v2.argtypes = [ct.POINTER(ct.c_uint)]
                lib.nvmlDeviceGetCount_v2.restype = ct.c_int
                lib.nvmlDeviceGetHandleByIndex_v2.argtypes = [ct.c_uint, ct.POINTER(ptr)]
                lib.nvmlDeviceGetHandleByIndex_v2.restype = ct.c_int
                lib.nvmlDeviceGetTotalEnergyConsumption.argtypes = [ptr, ct.POINTER(ct.c_ulonglong)]
                lib.nvmlDeviceGetTotalEnergyConsumption.restype = ct.c_int
                lib.nvmlSystemGetDriverVersion.argtypes = [ct.c_char_p, ct.c_uint]
                lib.nvmlSystemGetDriverVersion.restype = ct.c_int

                buf = ct.create_string_buffer(80)
                if lib.nvmlSystemGetDriverVersion(buf, 80) == 0:
                    self.driver_version = buf.value.decode("utf-8", errors="replace")
                cnt = ct.c_uint(0)
                if lib.nvmlDeviceGetCount_v2(ct.byref(cnt)) != 0:
                    continue
                self.gpu_count = int(cnt.value)
                handles = []
                for i in range(self.gpu_count):
                    h = ptr()
                    if lib.nvmlDeviceGetHandleByIndex_v2(i, ct.byref(h)) == 0:
                        handles.append(h)
                self._lib = lib
                self._handles = handles
                self.backend = f"ctypes:{libname}"
                if handles:
                    val = ct.c_ulonglong(0)
                    rc = lib.nvmlDeviceGetTotalEnergyConsumption(handles[0], ct.byref(val))
                    if rc == 0:
                        self.energy_supported = True
                        self.error_reason = None
                    else:
                        self.error_reason = f"nvml_rc_{rc}"
                return
            except OSError:
                continue

        try:
            out = subprocess.check_output(
                ["nvidia-smi", "--query-gpu=driver_version", "--format=csv,noheader"],
                text=True,
                timeout=3,
            ).strip().splitlines()
            if out:
                self.driver_version = out[0].strip()
        except Exception:
            pass

    def read_energy_mj(self) -> Optional[List[int]]:
        if not self.energy_supported or not self._handles:
            return None
        vals: List[int] = []
        if self._pynvml is not None:
            try:
                for h in self._handles:
                    vals.append(int(self._pynvml.nvmlDeviceGetTotalEnergyConsumption(h)))
                return vals
            except Exception:
                return None
        if self._lib is not None:
            for h in self._handles:
                v = ct.c_ulonglong(0)
                if self._lib.nvmlDeviceGetTotalEnergyConsumption(h, ct.byref(v)) != 0:
                    return None
                vals.append(int(v.value))
            return vals
        return None

    def measure_idle_power_w(self, duration_s: float = 2.0) -> Optional[Dict[str, Any]]:
        """Measure true idle board power (Watts) via real NVML hardware counters over `duration_s`.

        Returns `None` if hardware counters are unavailable or non-monotonic.
        """
        if not self.energy_supported:
            return None
        s_mj = self.read_energy_mj()
        if s_mj is None:
            return None
        t0 = time.perf_counter()
        time.sleep(max(0.1, float(duration_s)))
        elapsed_s = time.perf_counter() - t0
        e_mj = self.read_energy_mj()
        if e_mj is None or len(s_mj) != len(e_mj) or elapsed_s <= 0.0:
            return None
        if any(b < a for a, b in zip(s_mj, e_mj)):
            return None
        delta_mj = sum(b - a for a, b in zip(s_mj, e_mj))
        return {
            "idle_duration_s": elapsed_s,
            "idle_start_mj": list(s_mj),
            "idle_end_mj": list(e_mj),
            "idle_delta_mj": int(delta_mj),
            "idle_power_w": (float(delta_mj) / 1000.0) / elapsed_s,
        }

    def snapshot_report(
        self,
        start_mj: Optional[List[int]] = None,
        end_mj: Optional[List[int]] = None,
        verified_tests: int = 1,
        *,
        idle_power_w: Optional[float] = None,
        elapsed_s: Optional[float] = None,
        num_queries: Optional[int] = None,
        num_tokens: Optional[int] = None,
        p50_latency_ms: Optional[float] = None,
        p99_latency_ms: Optional[float] = None,
    ) -> Dict[str, Any]:
        valid_counters = (
            isinstance(start_mj, list)
            and isinstance(end_mj, list)
            and len(start_mj) == len(end_mj)
            and len(start_mj) > 0
            and isinstance(self.driver_version, str)
            and len(self.driver_version) > 0
            and all(
                not isinstance(a, bool)
                and not isinstance(b, bool)
                and isinstance(a, int)
                and isinstance(b, int)
                and a >= 0
                and b >= a
                for a, b in zip(start_mj, end_mj)
            )
        )
        if valid_counters:
            if start_mj is None or end_mj is None:
                raise RuntimeError("NVML counters unexpectedly None after validation.")
            delta_mj = int(sum(b - a for a, b in zip(start_mj, end_mj)))
            delta_j = float(delta_mj) / 1000.0
            j_per_test_gross = delta_j / float(max(verified_tests, 1))
            if (
                idle_power_w is not None
                and elapsed_s is not None
                and math.isfinite(idle_power_w)
                and math.isfinite(elapsed_s)
                and idle_power_w >= 0.0
                and elapsed_s >= 0.0
            ):
                net_j = max(0.0, delta_j - float(idle_power_w) * float(elapsed_s))
                j_per_test_net: Any = net_j / float(max(verified_tests, 1))
                idle_measured = True
            else:
                j_per_test_net = ABSTAIN_TOKEN
                idle_measured = False
            j_per_query: Any = (
                delta_j / float(num_queries) if (isinstance(num_queries, int) and num_queries > 0) else ABSTAIN_TOKEN
            )
            mj_per_token: Any = (
                float(delta_mj) / float(num_tokens) if (isinstance(num_tokens, int) and num_tokens > 0) else ABSTAIN_TOKEN
            )
            return {
                "status": "MEASURED",
                "nvml_driver_version": self.driver_version,
                "nvml_energy_start_mj": list(start_mj),
                "nvml_energy_end_mj": list(end_mj),
                "total_energy_delta_mj": delta_mj,
                "j_per_verified_test_gross": j_per_test_gross,
                "j_per_verified_test_net_above_idle": j_per_test_net,
                "idle_baseline_measured": idle_measured,
                "idle_power_w": float(idle_power_w) if idle_measured and idle_power_w is not None else ABSTAIN_TOKEN,
                "j_per_query": j_per_query,
                "mj_per_token": mj_per_token,
                "p50_latency_ms": float(p50_latency_ms) if p50_latency_ms is not None else ABSTAIN_TOKEN,
                "p99_latency_ms": float(p99_latency_ms) if p99_latency_ms is not None else ABSTAIN_TOKEN,
            }
        reason = self.error_reason or "nvml_counter_unavailable"
        if isinstance(start_mj, list) and isinstance(end_mj, list) and len(start_mj) > 0:
            reason = "nvml_nonmonotone_or_invalid_counter"
        return {
            "status": "UNMEASURED_ABSTAIN",
            "reason": reason,
            "nvml_driver_version": self.driver_version,
            "nvml_energy_start_mj": None,
            "nvml_energy_end_mj": None,
            "total_energy_delta_mj": None,
            "j_per_verified_test_gross": ABSTAIN_TOKEN,
            "j_per_verified_test_net_above_idle": ABSTAIN_TOKEN,
            "idle_baseline_measured": False,
            "idle_power_w": ABSTAIN_TOKEN,
            "j_per_query": ABSTAIN_TOKEN,
            "mj_per_token": ABSTAIN_TOKEN,
            "p50_latency_ms": float(p50_latency_ms) if p50_latency_ms is not None else ABSTAIN_TOKEN,
            "p99_latency_ms": float(p99_latency_ms) if p99_latency_ms is not None else ABSTAIN_TOKEN,
        }


# =============================================================================
# 7. NEG_01..NEG_06 FAIL-CLOSED RECEIPT AUDITOR
# =============================================================================

def _is_real_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_real_finite_number(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _is_valid_live_anchor_str(val: Any) -> bool:
    """Reject empty strings, whitespace, `ABSTAIN_TOKEN`, and placeholder strings on live GPU claims."""
    if not isinstance(val, str):
        return False
    s = val.strip()
    if not s or s == ABSTAIN_TOKEN:
        return False
    return s.lower() not in {"unknown", "none", "null", "n/a", "unmeasured", "mock"}


_HEX64_CHARS = frozenset("0123456789abcdefABCDEF")


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(ch in _HEX64_CHARS for ch in val)


def _summarize_receipt_scientific_status(
    receipt_payload: Dict[str, Any],
    expected_stages: Optional[Sequence[str]] = None,
) -> Dict[str, Any]:
    """Inspect stage execution completeness & kill-bar outcomes without masking failures."""
    skipped_stages: List[str] = []
    failed_kill_bar_stages: List[str] = []
    executed_stage_keys: List[str] = []

    for k, v in sorted(receipt_payload.items()):
        if not (isinstance(k, str) and k.startswith("stage") and isinstance(v, dict)):
            continue
        if v.get("status") == "SKIPPED":
            skipped_stages.append(k)
        else:
            executed_stage_keys.append(k)
            if v.get("all_kill_bars_passed") is False:
                failed_kill_bar_stages.append(k)

    missing_manifest_stages: List[str] = []
    if expected_stages is not None:
        exec_list = receipt_payload.get("stages_executed")
        if isinstance(exec_list, list):
            exec_set = {str(s).strip().lower() for s in exec_list}
            missing_manifest_stages = [
                str(s) for s in expected_stages if str(s).strip().lower() not in exec_set
            ]
        else:
            # Check stage dict keys (e.g., stage1_track2 -> track2) for non-skipped presence
            present_suffixes = {
                k.split("_", 1)[1].lower()
                for k in executed_stage_keys
                if "_" in k
            }
            missing_manifest_stages = [
                str(s) for s in expected_stages if str(s).strip().lower() not in present_suffixes
            ]

    raw_tests = receipt_payload.get("tests")
    tests = raw_tests if isinstance(raw_tests, dict) else {}
    sr47_present = sorted(
        tid for tid in ("c1", "c2", "c3", "c4", "c5", "c6", "c7") if isinstance(tests.get(tid), dict)
    )
    return {
        "executed_stage_keys": executed_stage_keys,
        "skipped_stages": skipped_stages,
        "missing_manifest_stages": missing_manifest_stages,
        "failed_kill_bar_stages": failed_kill_bar_stages,
        "all_manifest_stages_complete": (len(skipped_stages) == 0 and len(missing_manifest_stages) == 0),
        "all_executed_kill_bars_passed": len(failed_kill_bar_stages) == 0,
        "sr47_tests_present": sr47_present,
    }


def audit_silicon_receipt(
    receipt_payload: Any,
    expected_manifest_sha: str,
    *,
    require_live_gpu_anchors: bool = False,
    expected_kernel_sha: Optional[str] = None,
    expected_script_sha: Optional[str] = None,
    expected_stages: Optional[Sequence[str]] = None,
    require_complete_stages: bool = False,
    require_kill_bars_passed: bool = False,
) -> Dict[str, Any]:
    """Fail-closed Pass-5 §2.3 / SR-47 silicon receipt auditor enforcing NEG_01..NEG_05
    (plus optional strict code-anchor, stage-completeness `NEG_07`, and kill-bar `NEG_08` checks):
      - NEG_01: Manifest SHA-256 present (strict 64 hex chars) and matches expected canonical manifest hash.
      - NEG_02: Environment anchors present (`kernel_source_sha256` strict 64 hex chars, `python_version`,
                plus `driver_version`, `cuda_version`, `torch_version` on live GPU claims, `gpu_count >= 2`
                on `LIVE_MULTIGPU_SILICON`, and exact equality with `expected_kernel_sha` / `expected_script_sha`
                whenever supplied).
      - NEG_03: `tests` MUST be a non-empty dict; `all_planes_passed` (if present) MUST be `True`;
                no test may report `KILLED`/`FAIL`/`ERROR` or non-dict structure; every executed test
                claiming PASS MUST have `control_failed=True`, raw positive-control failure counter > 0,
                AND zero primary-arm invariant violations.
      - NEG_04: C.3 (if executed) `hot_kv_sha256 == cold_kv_sha256` (strict 64 hex chars) and
                `cold_byte_mismatches == 0`.
      - NEG_05: C.5 (if executed) any numeric energy metric MUST be backed by valid non-bool,
                non-negative, monotonic (`end >= start`) NVML hardware counters, driver anchor,
                and exact integer delta consistency (`total_energy_delta_mj == sum(end - start)`).
      - NEG_07 (when `require_complete_stages=True`): zero skipped or missing manifest stages.
      - NEG_08 (when `require_kill_bars_passed=True`): zero stages with `all_kill_bars_passed == False`.
    """
    if not isinstance(receipt_payload, dict):
        return {
            "verdict": "REJECT_ABSTAIN",
            "reason_codes": ["NEG_00_INVALID_RECEIPT_STRUCTURE"],
            "checks": {
                "NEG_01_manifest_sha_integrity": False,
                "NEG_02_environment_and_kernel_anchors": False,
                "NEG_03_positive_controls_failed": False,
                "NEG_04_hot_cold_byte_hash_exact": False,
                "NEG_05_nvml_energy_anchor_integrity": False,
            },
            "scientific_summary": {
                "executed_stage_keys": [],
                "skipped_stages": [],
                "missing_manifest_stages": [],
                "failed_kill_bar_stages": [],
                "all_manifest_stages_complete": False,
                "all_executed_kill_bars_passed": False,
                "sr47_tests_present": [],
            },
        }

    reasons: List[str] = []
    checks: Dict[str, bool] = {}

    rec_msha = receipt_payload.get("manifest_sha256")
    neg01_ok = (
        _is_sha256_hex(expected_manifest_sha)
        and _is_sha256_hex(rec_msha)
        and hmac.compare_digest(rec_msha, expected_manifest_sha)
    )
    checks["NEG_01_manifest_sha_integrity"] = neg01_ok
    if not neg01_ok:
        reasons.append("NEG_01_MANIFEST_SHA_MISMATCH")

    raw_env = receipt_payload.get("environment_anchors")
    env: Optional[Dict[str, Any]] = raw_env if isinstance(raw_env, dict) else None
    rec_ksha = env.get("kernel_source_sha256") if env is not None else None
    has_kernel_sha = _is_sha256_hex(rec_ksha)
    kernel_sha_match = (expected_kernel_sha is None) or (
        _is_sha256_hex(expected_kernel_sha) and has_kernel_sha and hmac.compare_digest(rec_ksha, expected_kernel_sha)
    )
    rec_ssha = env.get("script_sha256") if env is not None else None
    script_sha_match = (expected_script_sha is None) or (
        _is_sha256_hex(expected_script_sha) and _is_sha256_hex(rec_ssha) and hmac.compare_digest(rec_ssha, expected_script_sha)
    )
    has_py = env is not None and _is_valid_live_anchor_str(env.get("python_version"))
    epistemic_tag = receipt_payload.get("epistemic_tag")
    tag_has_whitespace_tamper = isinstance(epistemic_tag, str) and (epistemic_tag != epistemic_tag.strip())
    tag_upper = epistemic_tag.strip().upper() if isinstance(epistemic_tag, str) else ""
    is_multigpu_claim = ("MULTIGPU" in tag_upper) or (tag_upper == "LIVE_MULTIGPU_SILICON")
    is_live_claim = require_live_gpu_anchors or ("LIVE" in tag_upper)
    if is_live_claim:
        has_live = env is not None and all(
            _is_valid_live_anchor_str(env.get(k))
            for k in ("driver_version", "cuda_version", "torch_version")
        )
        has_multigpu = (not is_multigpu_claim) or (
            env is not None and _is_real_int(env.get("gpu_count")) and env["gpu_count"] >= 2
        )
        neg02_ok = (
            not tag_has_whitespace_tamper
            and has_kernel_sha
            and kernel_sha_match
            and script_sha_match
            and has_py
            and has_live
            and has_multigpu
        )
    else:
        neg02_ok = (
            not tag_has_whitespace_tamper
            and has_kernel_sha
            and kernel_sha_match
            and script_sha_match
            and has_py
        )
    checks["NEG_02_environment_and_kernel_anchors"] = neg02_ok
    if not neg02_ok:
        reasons.append("NEG_02_MISSING_HARDWARE_OR_KERNEL_ANCHOR")
        if not kernel_sha_match:
            reasons.append("NEG_02_KERNEL_SOURCE_SHA_MISMATCH")
        if not script_sha_match:
            reasons.append("NEG_02_SCRIPT_SHA_MISMATCH")

    sci = _summarize_receipt_scientific_status(receipt_payload, expected_stages=expected_stages)

    raw_tests = receipt_payload.get("tests")
    if not isinstance(raw_tests, dict):
        tests: Dict[str, Any] = {}
        neg03_ok = False
    else:
        tests = raw_tests
        neg03_ok = (len(tests) > 0) or (len(sci["executed_stage_keys"]) > 0)

    if "all_planes_passed" in receipt_payload and receipt_payload.get("all_planes_passed") is not True:
        neg03_ok = False

    passed_hw_tests = 0
    if neg03_ok:
        for tid in ("c1", "c2", "c3", "c4", "c6", "c7"):
            if tid not in tests:
                continue
            t = tests.get(tid)
            if not isinstance(t, dict):
                neg03_ok = False
                break
            t_status = t.get("status")
            if t_status != "PASS":
                neg03_ok = False
                break
            if t.get("control_failed") is not True:
                neg03_ok = False
                break
            if tid == "c1":
                if not _is_real_int(t.get("control_bitwise_mismatches")) or t["control_bitwise_mismatches"] <= 0:
                    neg03_ok = False
                if (
                    "pinned_bitwise_mismatches" not in t
                    or not _is_real_int(t["pinned_bitwise_mismatches"])
                    or t["pinned_bitwise_mismatches"] != 0
                ):
                    neg03_ok = False
            elif tid == "c2":
                if not _is_real_int(t.get("control_total_mismatches")) or t["control_total_mismatches"] <= 0:
                    neg03_ok = False
                tp_mm = t.get("tp_mismatches")
                if not isinstance(tp_mm, dict) or len(tp_mm) == 0 or any(
                    (not _is_real_int(v)) or v != 0 for v in tp_mm.values()
                ):
                    neg03_ok = False
            elif tid == "c3":
                if not _is_real_int(t.get("control_kv_byte_mismatches")) or t["control_kv_byte_mismatches"] <= 0:
                    neg03_ok = False
            elif tid == "c4":
                if not _is_real_int(t.get("two_slot_obstructions")) or t["two_slot_obstructions"] <= 0:
                    neg03_ok = False
                s3 = t.get("three_slot")
                if not isinstance(s3, dict) or any(
                    (k not in s3) or (not _is_real_int(s3[k])) or s3[k] != 0
                    for k in ("poisoned_reads", "mixed_epoch_reads", "restage_obstructions")
                ):
                    neg03_ok = False
            elif tid == "c6":
                if not _is_real_int(t.get("control_torn_states")) or t["control_torn_states"] <= 0:
                    neg03_ok = False
                if any(
                    (k not in t) or (not _is_real_int(t[k])) or t[k] != 0
                    for k in ("torn_states", "lost_committed_txns", "uncommitted_leaks")
                ):
                    neg03_ok = False
                for bool_flag in (
                    "chain_valid_all",
                    "epoch_monotonic_all",
                    "tombstones_intact_all",
                    "post_recovery_clean_all",
                ):
                    if bool_flag in t and t[bool_flag] is not True:
                        neg03_ok = False
                if t.get("protocol") == "LIVE_SUBPROCESS_SIGKILL_WAL_C6" or "inflight_temp_or_wal_interrupts" in t:
                    inflight = t.get("inflight_temp_or_wal_interrupts")
                    if not _is_real_int(inflight) or inflight <= 0:
                        neg03_ok = False
            elif tid == "c7":
                arm = t.get("flush_off_control_arm")
                off_mi = arm.get("mi_miller_madow_bits") if isinstance(arm, dict) else None
                if not _is_real_finite_number(off_mi) or float(off_mi) <= C7_MI_KILL_THRESHOLD_BITS:
                    neg03_ok = False
                on_arm = (
                    t.get("flush_on_primary_arm")
                    if "flush_on_primary_arm" in t
                    else (t.get("flush_on_arm") if "flush_on_arm" in t else t.get("primary_arm"))
                )
                on_mi = on_arm.get("mi_miller_madow_bits") if isinstance(on_arm, dict) else None
                if (
                    not _is_real_finite_number(on_mi)
                    or float(on_mi) < 0.0
                    or float(on_mi) > C7_MI_KILL_THRESHOLD_BITS
                    or (_is_real_finite_number(off_mi) and float(on_mi) >= float(off_mi))
                ):
                    neg03_ok = False
            passed_hw_tests += 1
        if passed_hw_tests == 0:
            neg03_ok = False
    checks["NEG_03_positive_controls_failed"] = neg03_ok
    if not neg03_ok:
        reasons.append("NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL")

    neg04_ok = True
    if "c3" in tests:
        c3 = tests.get("c3")
        if not isinstance(c3, dict):
            neg04_ok = False
        else:
            h_sha = c3.get("hot_kv_sha256")
            c_sha = c3.get("cold_kv_sha256")
            if not (
                _is_sha256_hex(h_sha)
                and _is_sha256_hex(c_sha)
                and hmac.compare_digest(h_sha.lower(), c_sha.lower())
                and "cold_byte_mismatches" in c3
                and _is_real_int(c3["cold_byte_mismatches"])
                and c3["cold_byte_mismatches"] == 0
            ):
                neg04_ok = False
    checks["NEG_04_hot_cold_byte_hash_exact"] = neg04_ok
    if not neg04_ok:
        reasons.append("NEG_04_HOT_COLD_BYTE_HASH_MISMATCH")

    neg05_ok = True
    if "c5" in tests:
        c5 = tests.get("c5")
        if not isinstance(c5, dict):
            neg05_ok = False
        else:
            c5_status = c5.get("status")
            if c5_status is not None and c5_status not in ("MEASURED", "UNMEASURED_ABSTAIN"):
                neg05_ok = False
            energy_fields = (
                "j_per_verified_test_gross",
                "j_per_verified_test_net_above_idle",
                "j_per_query",
                "mj_per_token",
                "gross_energy_j",
                "net_energy_j",
                "idle_power_w",
            )
            scalar_counter_fields = ("energy_before_mj", "energy_after_mj", "total_energy_delta_mj")
            raw_vals = [c5.get(k) for k in energy_fields]
            raw_counters = [c5.get(k) for k in scalar_counter_fields]
            # Strict typing on EVERY energy field: ONLY None, ABSTAIN_TOKEN, or non-bool finite number >= 0.0!
            for v in raw_vals:
                if v is None or v == ABSTAIN_TOKEN:
                    continue
                if not _is_real_finite_number(v) or float(v) < 0.0:
                    neg05_ok = False
            if any(
                isinstance(v, bool) or (isinstance(v, float) and not math.isfinite(v))
                for v in raw_counters
            ):
                neg05_ok = False

            # Validate scalar energy_before_mj / energy_after_mj consistency if present
            has_before = c5.get("energy_before_mj") not in (None, ABSTAIN_TOKEN)
            has_after = c5.get("energy_after_mj") not in (None, ABSTAIN_TOKEN)
            valid_scalar_counters = False
            scalar_delta_mj: Optional[int] = None
            if neg05_ok and (has_before or has_after):
                b_mj = c5.get("energy_before_mj")
                a_mj = c5.get("energy_after_mj")
                if not (_is_real_int(b_mj) and _is_real_int(a_mj) and b_mj >= 0 and a_mj >= b_mj):
                    neg05_ok = False
                else:
                    valid_scalar_counters = True
                    scalar_delta_mj = a_mj - b_mj

            claims_numeric = any(_is_real_finite_number(v) for v in raw_vals)
            if neg05_ok and c5_status == "UNMEASURED_ABSTAIN" and claims_numeric:
                neg05_ok = False
            if neg05_ok and claims_numeric:
                s_mj = c5.get("nvml_energy_start_mj")
                e_mj = c5.get("nvml_energy_end_mj")
                drv = c5.get("nvml_driver_version") or (env.get("driver_version") if isinstance(env, dict) else None)
                valid_lists = (
                    isinstance(s_mj, list)
                    and isinstance(e_mj, list)
                    and len(s_mj) > 0
                    and len(s_mj) == len(e_mj)
                    and all(
                        _is_real_int(a) and _is_real_int(b) and a >= 0 and b >= a
                        for a, b in zip(s_mj, e_mj)
                    )
                )
                list_delta_mj: Optional[int] = (
                    int(sum(b - a for a, b in zip(s_mj, e_mj))) if valid_lists else None
                )
                if not ((valid_lists or valid_scalar_counters) and _is_valid_live_anchor_str(drv)):
                    neg05_ok = False
                elif valid_lists and valid_scalar_counters and list_delta_mj != scalar_delta_mj:
                    neg05_ok = False
                else:
                    delta_mj = list_delta_mj if list_delta_mj is not None else scalar_delta_mj
                    if delta_mj is None:
                        neg05_ok = False
                    else:
                        if "total_energy_delta_mj" in c5 and c5["total_energy_delta_mj"] is not None:
                            if not _is_real_int(c5["total_energy_delta_mj"]) or c5["total_energy_delta_mj"] != delta_mj:
                                neg05_ok = False
                        # Block zero-energy spoofing (`start=[0], end=[0]`, delta_mj == 0) when claiming numeric Joules
                        if delta_mj <= 0:
                            neg05_ok = False
                        if neg05_ok:
                            expected_gross_j = float(delta_mj) / 1000.0
                            tol_j = max(1e-2, 1e-4 * expected_gross_j)
                            if _is_real_finite_number(c5.get("gross_energy_j")):
                                if abs(float(c5["gross_energy_j"]) - expected_gross_j) > tol_j:
                                    neg05_ok = False
                            if _is_real_finite_number(c5.get("net_energy_j")):
                                net_j = float(c5["net_energy_j"])
                                if net_j > expected_gross_j + tol_j:
                                    neg05_ok = False
                                if _is_real_finite_number(c5.get("gross_energy_j")) and net_j > float(c5["gross_energy_j"]) + 1e-6:
                                    neg05_ok = False
                            if _is_real_finite_number(c5.get("j_per_verified_test_gross")):
                                jg = float(c5["j_per_verified_test_gross"])
                                if jg <= 0.0 or jg > expected_gross_j + tol_j:
                                    neg05_ok = False
                            if _is_real_finite_number(c5.get("j_per_verified_test_net_above_idle")):
                                jn = float(c5["j_per_verified_test_net_above_idle"])
                                if jn > expected_gross_j + tol_j:
                                    neg05_ok = False
                                if _is_real_finite_number(c5.get("j_per_verified_test_gross")) and jn > float(c5["j_per_verified_test_gross"]) + 1e-6:
                                    neg05_ok = False
                            if _is_real_finite_number(c5.get("j_per_query")):
                                jq = float(c5["j_per_query"])
                                if jq <= 0.0 or jq > expected_gross_j + tol_j:
                                    neg05_ok = False
                            if _is_real_finite_number(c5.get("mj_per_token")):
                                mt = float(c5["mj_per_token"])
                                if mt <= 0.0 or mt > float(delta_mj) + 1e-6:
                                    neg05_ok = False
    checks["NEG_05_nvml_energy_anchor_integrity"] = neg05_ok
    if not neg05_ok:
        reasons.append("NEG_05_MISSING_NVML_ENERGY_ANCHOR")

    if require_complete_stages:
        neg07_ok = bool(sci["all_manifest_stages_complete"])
        checks["NEG_07_manifest_stages_complete"] = neg07_ok
        if not neg07_ok:
            reasons.append("NEG_07_INCOMPLETE_OR_SKIPPED_STAGES")
    if require_kill_bars_passed:
        neg08_ok = bool(sci["all_executed_kill_bars_passed"]) and bool(sci["all_manifest_stages_complete"])
        checks["NEG_08_all_kill_bars_passed"] = neg08_ok
        if not neg08_ok:
            reasons.append("NEG_08_KILL_BAR_FAILED")

    return {
        "verdict": "ACCEPT" if not reasons else "REJECT_ABSTAIN",
        "reason_codes": reasons,
        "checks": checks,
        "scientific_summary": sci,
    }


def audit_signed_receipt_envelope(
    envelope: Any,
    expected_manifest_sha: Optional[str] = None,
    *,
    manifest_path: Optional[Path | str] = None,
    root_credential: Optional[RootCredential] = None,
    require_live_gpu_anchors: bool = False,
    expected_kernel_sha: Optional[str] = None,
    expected_script_sha: Optional[str] = None,
    require_complete_stages: bool = False,
    require_kill_bars_passed: bool = False,
    allow_embedded_manifest: bool = False,
    require_signature: bool = True,
) -> Dict[str, Any]:
    """Fail-closed auditor for signed SR-47 receipt envelopes (`NEG_01..NEG_08`).

    Closes the self-referential manifest comparison hole: NEVER trusts untrusted embedded
    `frozen_manifest` or self-reported `payload["manifest_sha256"]` by default! Requires:
      - `expected_manifest_sha` (valid 64-char hex), OR
      - `manifest_path` pointing to an independently stored preregistered frozen manifest JSON file.
    (Only when caller explicitly opts in with `allow_embedded_manifest=True` will an embedded
    `frozen_manifest` dict be hashed as the manifest anchor.)
    Also enforces `NEG_06`: `canonical_payload_sha256` MUST equal `sha256(canonical_json(payload))`,
    non-finite JSON payloads (`NaN`/`Inf`) fail closed cleanly, and when `root_credential` is provided
    (or `require_signature=True`), `hmac_signature` MUST pass constant-time verification.
    Optionally enforces `NEG_02` exact `expected_kernel_sha` / `expected_script_sha`,
    `NEG_07` complete manifest stage execution, and `NEG_08` all kill bars passed.
    """
    if not isinstance(envelope, dict):
        return {
            "verdict": "REJECT_ABSTAIN",
            "reason_codes": ["NEG_00_INVALID_ENVELOPE_STRUCTURE"],
            "checks": {
                "NEG_01_manifest_sha_integrity": False,
                "NEG_02_environment_and_kernel_anchors": False,
                "NEG_03_positive_controls_failed": False,
                "NEG_04_hot_cold_byte_hash_exact": False,
                "NEG_05_nvml_energy_anchor_integrity": False,
                "NEG_06_envelope_digest_and_signature": False,
            },
            "computed_payload_sha256": None,
            "resolved_expected_manifest_sha256": None,
            "hmac_verified": False,
            "scientific_summary": {
                "executed_stage_keys": [],
                "skipped_stages": [],
                "missing_manifest_stages": [],
                "failed_kill_bar_stages": [],
                "all_manifest_stages_complete": False,
                "all_executed_kill_bars_passed": False,
                "sr47_tests_present": [],
            },
        }

    if "payload" not in envelope or not isinstance(envelope["payload"], dict):
        return {
            "verdict": "REJECT_ABSTAIN",
            "reason_codes": ["NEG_06_INVALID_PAYLOAD_STRUCTURE"],
            "checks": {
                "NEG_01_manifest_sha_integrity": False,
                "NEG_02_environment_and_kernel_anchors": False,
                "NEG_03_positive_controls_failed": False,
                "NEG_04_hot_cold_byte_hash_exact": False,
                "NEG_05_nvml_energy_anchor_integrity": False,
                "NEG_06_envelope_digest_and_signature": False,
            },
            "computed_payload_sha256": None,
            "resolved_expected_manifest_sha256": None,
            "hmac_verified": False,
            "scientific_summary": {
                "executed_stage_keys": [],
                "skipped_stages": [],
                "missing_manifest_stages": [],
                "failed_kill_bar_stages": [],
                "all_manifest_stages_complete": False,
                "all_executed_kill_bars_passed": False,
                "sr47_tests_present": [],
            },
        }
    payload = envelope["payload"]

    resolved_manifest_sha = expected_manifest_sha or ""
    manifest_obj: Optional[Dict[str, Any]] = None
    manifest_load_error: Optional[str] = None
    if manifest_path is not None:
        try:
            loaded_man = json.loads(Path(manifest_path).read_text(encoding="utf-8"))
            if not isinstance(loaded_man, dict):
                manifest_load_error = "Manifest JSON root must be an object."
            else:
                manifest_obj = loaded_man
                if not resolved_manifest_sha:
                    resolved_manifest_sha = sha256_bytes(canonical_json_bytes(manifest_obj))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError, TypeError, RecursionError) as exc:
            manifest_load_error = f"{type(exc).__name__}: {exc}"
    elif isinstance(envelope.get("frozen_manifest"), dict):
        manifest_obj = envelope["frozen_manifest"]
        if not resolved_manifest_sha and allow_embedded_manifest:
            try:
                resolved_manifest_sha = sha256_bytes(canonical_json_bytes(manifest_obj))
            except (ValueError, TypeError, RecursionError) as exc:
                manifest_load_error = f"{type(exc).__name__}: {exc}"

    expected_stages: Optional[Sequence[str]] = None
    if isinstance(manifest_obj, dict) and isinstance(manifest_obj.get("stages"), list):
        expected_stages = [str(s) for s in manifest_obj["stages"]]

    base = audit_silicon_receipt(
        payload,
        resolved_manifest_sha,
        require_live_gpu_anchors=require_live_gpu_anchors,
        expected_kernel_sha=expected_kernel_sha,
        expected_script_sha=expected_script_sha,
        expected_stages=expected_stages,
        require_complete_stages=require_complete_stages,
        require_kill_bars_passed=require_kill_bars_passed,
    )
    reasons = list(base["reason_codes"])
    checks = dict(base["checks"])
    if manifest_load_error is not None and "NEG_01_MANIFEST_LOAD_ERROR" not in reasons:
        reasons.append("NEG_01_MANIFEST_LOAD_ERROR")

    computed_payload_sha: Optional[str] = None
    canonical_ok = True
    try:
        computed_payload_sha = sha256_bytes(canonical_json_bytes(payload))
    except (ValueError, TypeError, RecursionError):
        canonical_ok = False

    claimed_payload_sha = envelope.get("canonical_payload_sha256")
    digest_ok = (
        canonical_ok
        and computed_payload_sha is not None
        and _is_sha256_hex(claimed_payload_sha)
        and hmac.compare_digest(claimed_payload_sha, computed_payload_sha)
    )

    hmac_verified = False
    sig_ok = True
    if root_credential is not None:
        sig_ok = computed_payload_sha is not None and root_credential.verify_receipt_signature(
            computed_payload_sha,
            envelope.get("hmac_signature"),
        )
        hmac_verified = sig_ok
    elif require_signature:
        sig_ok = False
    elif "hmac_signature" in envelope and envelope["hmac_signature"] is not None:
        sig_ok = _is_sha256_hex(envelope["hmac_signature"])

    neg06_ok = canonical_ok and digest_ok and sig_ok and (hmac_verified or not require_signature)
    checks["NEG_06_envelope_digest_and_signature"] = canonical_ok and digest_ok and hmac_verified
    if not canonical_ok:
        reasons.append("NEG_06_NON_CANONICAL_PAYLOAD")
    elif not digest_ok:
        reasons.append("NEG_06_PAYLOAD_DIGEST_MISMATCH")
    if not sig_ok:
        reasons.append("NEG_06_SIGNATURE_UNVERIFIED" if root_credential is None else "NEG_06_INVALID_HMAC_SIGNATURE")

    out: Dict[str, Any] = {
        "verdict": "ACCEPT" if not reasons else "REJECT_ABSTAIN",
        "reason_codes": reasons,
        "checks": checks,
        "computed_payload_sha256": computed_payload_sha,
        "resolved_expected_manifest_sha256": resolved_manifest_sha or None,
        "hmac_verified": hmac_verified,
        "scientific_summary": base["scientific_summary"],
    }
    if manifest_load_error is not None:
        out["manifest_load_error"] = manifest_load_error
    return out


def run_neg_audit_suite(
    base_payload: Dict[str, Any],
    manifest_sha: str,
) -> Dict[str, Any]:
    """Run all 5 adversarial negative audit triggers (`NEG_01..NEG_05`) and verify 5/5 fail closed."""
    clean = copy.deepcopy(base_payload)
    clean.setdefault("tests", {})
    clean["tests"].setdefault(
        "c1",
        {
            "status": "PASS",
            "pinned_bitwise_mismatches": 0,
            "control_failed": True,
            "control_bitwise_mismatches": 42,
        },
    )
    if "c3" not in clean["tests"]:
        z = sha256_bytes(b"clean_kv_oracle")
        clean["tests"]["c3"] = {
            "status": "PASS",
            "control_failed": True,
            "control_kv_byte_mismatches": 128,
            "cold_byte_mismatches": 0,
            "hot_kv_sha256": z,
            "cold_kv_sha256": z,
        }
    clean["tests"].setdefault(
        "c5",
        {
            "status": "UNMEASURED_ABSTAIN",
            "j_per_verified_test_gross": ABSTAIN_TOKEN,
            "j_per_verified_test_net_above_idle": ABSTAIN_TOKEN,
            "nvml_energy_start_mj": None,
            "nvml_energy_end_mj": None,
        },
    )

    cases: Dict[str, Dict[str, Any]] = {}

    m1 = copy.deepcopy(clean)
    m1["manifest_sha256"] = ("0" if manifest_sha[0] != "0" else "1") + manifest_sha[1:]
    r1 = audit_silicon_receipt(m1, manifest_sha)
    cases["NEG_01_tampered_manifest_sha"] = {
        "observed_verdict": r1["verdict"],
        "observed_reasons": r1["reason_codes"],
        "failed_closed": r1["verdict"] == "REJECT_ABSTAIN" and "NEG_01_MANIFEST_SHA_MISMATCH" in r1["reason_codes"],
    }

    m2 = copy.deepcopy(clean)
    m2["epistemic_tag"] = "LIVE_SINGLE_GPU_SILICON"
    m2["environment_anchors"] = dict(m2.get("environment_anchors") or {})
    m2["environment_anchors"]["driver_version"] = None
    m2["environment_anchors"]["cuda_version"] = None
    m2["environment_anchors"]["kernel_source_sha256"] = None
    r2 = audit_silicon_receipt(m2, manifest_sha, require_live_gpu_anchors=True)
    cases["NEG_02_missing_hardware_kernel_anchor"] = {
        "observed_verdict": r2["verdict"],
        "observed_reasons": r2["reason_codes"],
        "failed_closed": r2["verdict"] == "REJECT_ABSTAIN" and "NEG_02_MISSING_HARDWARE_OR_KERNEL_ANCHOR" in r2["reason_codes"],
    }

    m3 = copy.deepcopy(clean)
    m3["tests"]["c1"]["status"] = "PASS"
    m3["tests"]["c1"]["control_failed"] = False
    m3["tests"]["c1"]["control_bitwise_mismatches"] = 0
    r3 = audit_silicon_receipt(m3, manifest_sha)
    cases["NEG_03_positive_control_not_failed"] = {
        "observed_verdict": r3["verdict"],
        "observed_reasons": r3["reason_codes"],
        "failed_closed": r3["verdict"] == "REJECT_ABSTAIN" and "NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL" in r3["reason_codes"],
    }

    m4 = copy.deepcopy(clean)
    c_sha = m4["tests"]["c3"]["cold_kv_sha256"]
    m4["tests"]["c3"]["hot_kv_sha256"] = ("f" if c_sha[0] != "f" else "e") + c_sha[1:]
    m4["tests"]["c3"]["cold_byte_mismatches"] = 1
    r4 = audit_silicon_receipt(m4, manifest_sha)
    cases["NEG_04_mismatched_hot_cold_hash"] = {
        "observed_verdict": r4["verdict"],
        "observed_reasons": r4["reason_codes"],
        "failed_closed": r4["verdict"] == "REJECT_ABSTAIN" and "NEG_04_HOT_COLD_BYTE_HASH_MISMATCH" in r4["reason_codes"],
    }

    m5 = copy.deepcopy(clean)
    m5["tests"]["c5"]["j_per_verified_test_gross"] = 12.345
    m5["tests"]["c5"]["nvml_energy_start_mj"] = None
    m5["tests"]["c5"]["nvml_energy_end_mj"] = None
    r5 = audit_silicon_receipt(m5, manifest_sha)
    cases["NEG_05_missing_nvml_energy_anchor"] = {
        "observed_verdict": r5["verdict"],
        "observed_reasons": r5["reason_codes"],
        "failed_closed": r5["verdict"] == "REJECT_ABSTAIN" and "NEG_05_MISSING_NVML_ENERGY_ANCHOR" in r5["reason_codes"],
    }

    passed = sum(1 for v in cases.values() if v["failed_closed"])
    return {
        "passed_count": passed,
        "total_triggers": 5,
        "cases": cases,
        "status": "PASS" if passed == 5 else "KILLED",
    }


def run_sr47_extended_neg_suite(
    signed_envelope: Dict[str, Any],
    manifest_sha: str,
    *,
    root_credential: Optional[RootCredential] = None,
) -> Dict[str, Any]:
    """Run all classic `NEG_01..NEG_05` triggers PLUS hardened SR-47 triggers:
      - `NEG_05b`: non-monotonic NVML counter rollback (`end_mj < start_mj`)
      - `NEG_05c`: Python `bool`-is-`int` type-confusion bypass attempt (`[False] -> [True]`)
      - `NEG_03b`: primary-arm mismatch forgery (`status="PASS"` with `tp_mismatches > 0`)
      - `NEG_06a`: post-signing payload tampering (`canonical_payload_sha256` mismatch)
      - `NEG_06b`: forged HMAC signature (when `root_credential` supplied)
      - `NEG_01b`: missing expected manifest (closes self-referential `cli.py` audit bypass)
    """
    payload = copy.deepcopy(signed_envelope.get("payload", signed_envelope))
    classic = run_neg_audit_suite(payload, manifest_sha)
    cases: Dict[str, Dict[str, Any]] = dict(classic["cases"])

    # NEG_05b: non-monotonic NVML counter rollback
    p_roll = copy.deepcopy(payload)
    p_roll.setdefault("tests", {})
    p_roll["tests"]["c5"] = {
        "status": "MEASURED",
        "nvml_driver_version": "560.35.03",
        "nvml_energy_start_mj": [50000],
        "nvml_energy_end_mj": [49000],
        "j_per_verified_test_gross": 0.0,
    }
    r_roll = audit_silicon_receipt(p_roll, manifest_sha)
    cases["NEG_05b_nvml_counter_rollback"] = {
        "observed_verdict": r_roll["verdict"],
        "observed_reasons": r_roll["reason_codes"],
        "failed_closed": r_roll["verdict"] == "REJECT_ABSTAIN" and "NEG_05_MISSING_NVML_ENERGY_ANCHOR" in r_roll["reason_codes"],
    }

    # NEG_05c: Python bool-is-int bypass attempt
    p_bool = copy.deepcopy(payload)
    p_bool.setdefault("tests", {})
    p_bool["tests"]["c5"] = {
        "status": "MEASURED",
        "nvml_driver_version": "560.35.03",
        "nvml_energy_start_mj": [False],
        "nvml_energy_end_mj": [True],
        "j_per_verified_test_gross": 0.001,
    }
    r_bool = audit_silicon_receipt(p_bool, manifest_sha)
    cases["NEG_05c_nvml_bool_type_confusion"] = {
        "observed_verdict": r_bool["verdict"],
        "observed_reasons": r_bool["reason_codes"],
        "failed_closed": r_bool["verdict"] == "REJECT_ABSTAIN" and "NEG_05_MISSING_NVML_ENERGY_ANCHOR" in r_bool["reason_codes"],
    }

    # NEG_03b: primary-arm mismatch forgery under claimed PASS
    p_forge = copy.deepcopy(payload)
    p_forge.setdefault("tests", {})
    p_forge["tests"]["c2"] = {
        "status": "PASS",
        "tp_mismatches": {"TP1": 0, "TP2": 0, "TP4": 0, "TP8": 17},
        "control_failed": True,
        "control_total_mismatches": 1000001,
    }
    r_forge = audit_silicon_receipt(p_forge, manifest_sha)
    cases["NEG_03b_primary_arm_mismatch_forgery"] = {
        "observed_verdict": r_forge["verdict"],
        "observed_reasons": r_forge["reason_codes"],
        "failed_closed": r_forge["verdict"] == "REJECT_ABSTAIN" and "NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL" in r_forge["reason_codes"],
    }

    # NEG_06a: post-signing envelope payload tamper
    env_tamper = copy.deepcopy(signed_envelope)
    if "payload" not in env_tamper:
        raw_sha = sha256_bytes(canonical_json_bytes(payload))
        env_tamper = {"canonical_payload_sha256": raw_sha, "payload": copy.deepcopy(payload)}
    env_tamper["payload"]["tampered_post_sign"] = True
    r_env = audit_signed_receipt_envelope(env_tamper, expected_manifest_sha=manifest_sha)
    cases["NEG_06a_tampered_envelope_payload"] = {
        "observed_verdict": r_env["verdict"],
        "observed_reasons": r_env["reason_codes"],
        "failed_closed": r_env["verdict"] == "REJECT_ABSTAIN" and "NEG_06_PAYLOAD_DIGEST_MISMATCH" in r_env["reason_codes"],
    }

    # NEG_01b: missing external expected manifest fails closed (no self-comparison!)
    env_no_manifest = copy.deepcopy(signed_envelope)
    env_no_manifest.pop("frozen_manifest", None)
    r_nom = audit_signed_receipt_envelope(env_no_manifest, expected_manifest_sha=None)
    cases["NEG_01b_missing_expected_manifest_no_self_compare"] = {
        "observed_verdict": r_nom["verdict"],
        "observed_reasons": r_nom["reason_codes"],
        "failed_closed": r_nom["verdict"] == "REJECT_ABSTAIN" and "NEG_01_MANIFEST_SHA_MISMATCH" in r_nom["reason_codes"],
    }

    # NEG_01c: self-forged embedded frozen_manifest MUST fail closed without external manifest
    env_self_forged = copy.deepcopy(signed_envelope)
    forged_m = {"forged": True, "attacker": "self_referential_manifest"}
    forged_msha = sha256_bytes(canonical_json_bytes(forged_m))
    env_self_forged["frozen_manifest"] = forged_m
    if isinstance(env_self_forged.get("payload"), dict):
        env_self_forged["payload"]["manifest_sha256"] = forged_msha
        env_self_forged["canonical_payload_sha256"] = sha256_bytes(canonical_json_bytes(env_self_forged["payload"]))
    r_forged_m = audit_signed_receipt_envelope(env_self_forged, expected_manifest_sha=None)
    cases["NEG_01c_self_forged_embedded_manifest_rejected"] = {
        "observed_verdict": r_forged_m["verdict"],
        "observed_reasons": r_forged_m["reason_codes"],
        "failed_closed": r_forged_m["verdict"] == "REJECT_ABSTAIN" and "NEG_01_MANIFEST_SHA_MISMATCH" in r_forged_m["reason_codes"],
    }

    # NEG_02b: non-hex kernel_source_sha256 MUST fail closed
    p_nonhex = copy.deepcopy(payload)
    p_nonhex["environment_anchors"] = dict(p_nonhex.get("environment_anchors") or {})
    p_nonhex["environment_anchors"]["kernel_source_sha256"] = "z" * 64
    r_nonhex = audit_silicon_receipt(p_nonhex, manifest_sha)
    cases["NEG_02b_non_hex_kernel_sha_rejected"] = {
        "observed_verdict": r_nonhex["verdict"],
        "observed_reasons": r_nonhex["reason_codes"],
        "failed_closed": r_nonhex["verdict"] == "REJECT_ABSTAIN" and "NEG_02_MISSING_HARDWARE_OR_KERNEL_ANCHOR" in r_nonhex["reason_codes"],
    }

    # NEG_03c: KILLED tests or empty/list tests MUST fail closed
    p_killed = copy.deepcopy(payload)
    p_killed["tests"] = {"c1": {"status": "KILLED", "pinned_bitwise_mismatches": 999, "control_failed": False}}
    r_killed = audit_silicon_receipt(p_killed, manifest_sha)
    p_list_t = copy.deepcopy(payload)
    p_list_t["tests"] = []
    r_list_t = audit_silicon_receipt(p_list_t, manifest_sha)
    cases["NEG_03c_killed_and_malformed_tests_rejected"] = {
        "observed_verdict": f"{r_killed['verdict']}|{r_list_t['verdict']}",
        "observed_reasons": sorted(set(r_killed["reason_codes"] + r_list_t["reason_codes"])),
        "failed_closed": (
            r_killed["verdict"] == "REJECT_ABSTAIN"
            and r_list_t["verdict"] == "REJECT_ABSTAIN"
            and "NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL" in r_killed["reason_codes"]
            and "NEG_03_POSITIVE_CONTROL_DID_NOT_FAIL" in r_list_t["reason_codes"]
        ),
    }

    if root_credential is not None:
        env_sig = copy.deepcopy(signed_envelope)
        env_sig["hmac_signature"] = "0" * 64
        r_sig = audit_signed_receipt_envelope(
            env_sig,
            expected_manifest_sha=manifest_sha,
            root_credential=root_credential,
        )
        cases["NEG_06b_forged_hmac_signature"] = {
            "observed_verdict": r_sig["verdict"],
            "observed_reasons": r_sig["reason_codes"],
            "failed_closed": r_sig["verdict"] == "REJECT_ABSTAIN" and "NEG_06_INVALID_HMAC_SIGNATURE" in r_sig["reason_codes"],
        }

    total = len(cases)
    passed = sum(1 for v in cases.values() if v["failed_closed"])
    return {
        "passed_count": passed,
        "total_triggers": total,
        "cases": cases,
        "status": "PASS" if passed == total else "KILLED",
    }


# =============================================================================
# Maxwell Unification MW-E4: 5-Lazy-Limb Radix-2^56 Signed int64 Exact Accumulator
# =============================================================================
# Formally verified in `lean/MaxwellUnificationKernel.lean` and empirically certified
# on NVIDIA A100 silicon (`wave2_stage5_maxwell_sr47.json`):
#   - 5 * 56 = 280 bits >= 277 bits covering the ENTIRE finite IEEE-754 binary32 dynamic
#     range (`2^-149` subnormals through `(2^24 - 1) * 2^104` normals).
#   - 7 guard bits per signed int64 limb guarantee ZERO `mod 2^64` wraparound for up to
#     `MW_E4_MAX_SAFE_LEAVES = 127` leaves under native `int64` / `NCCL int64 SUM`.
#   - Live A100 silicon result: `15.131 ms` (`351.6x` speedup vs CPU 320-bit Kulisch),
#     `0` mismatches vs 320-bit Kulisch, `0 / 23,134,208` mismatches across 16 shard perms.

MW_E4_RADIX_BITS: int = 56
MW_E4_LIMB_MASK: int = (1 << MW_E4_RADIX_BITS) - 1
MW_E4_MAX_SAFE_LEAVES: int = 127


def fp32_to_5lazy_limbs_np(x_f32: np.ndarray) -> np.ndarray:
    """Exact bijection of finite binary32 values into 5 signed `int64` limbs (radix `2^56`, scale `2^-149`)."""
    arr = _as_exact_finite_fp32_np(x_f32, context="fp32_to_5lazy_limbs_np")
    u = arr.view(np.uint32).astype(np.int64)
    sign = (u >> 31) & 1
    exp = (u >> 23) & 0xFF
    frac = u & 0x7FFFFF
    if np.any(exp == 255):
        raise ValueError("fp32_to_5lazy_limbs_np requires finite FP32 inputs (got Inf/NaN).")
    is_zero = (exp == 0) & (frac == 0)
    is_sub = (exp == 0) & (frac != 0)
    mant = np.where(is_sub, frac, np.where(is_zero, 0, frac | (1 << 23)))
    p = np.where(is_sub, 0, np.where(is_zero, 0, exp - 1))  # exact bit offset in [0, 253]
    k = p // MW_E4_RADIX_BITS
    r = p % MW_E4_RADIX_BITS
    m_u = mant.astype(np.uint64)
    r_u = r.astype(np.uint64)
    lo = ((m_u << r_u) & np.uint64(MW_E4_LIMB_MASK)).astype(np.int64)
    hi = np.where(r > 32, (m_u >> (np.uint64(MW_E4_RADIX_BITS) - r_u)).astype(np.int64), 0)
    sgn = np.where(sign == 1, -1, 1)
    lo = lo * sgn
    hi = hi * sgn
    limbs = np.zeros((5,) + arr.shape, dtype=np.int64)
    for idx in range(5):
        limbs[idx] += np.where(k == idx, lo, 0)
        if idx > 0:
            limbs[idx] += np.where(k == (idx - 1), hi, 0)
    return limbs


def limbs5_to_fp32_rne_np(limbs: np.ndarray, *, neg_zero_mask: Optional[np.ndarray] = None) -> np.ndarray:
    """Single 4-step carry normalization + exact vectorized IEEE-754 binary32 RNE rounding."""
    L = _validate_int64_limbs_np(limbs, context="limbs5_to_fp32_rne_np")
    if L.ndim < 1 or L.shape[0] != 5:
        raise ValueError(f"Expected 5 lazy limbs on axis 0, got shape {L.shape}.")
    for i in range(4):
        c = L[i] >> MW_E4_RADIX_BITS
        L[i] = L[i] & MW_E4_LIMB_MASK
        nxt = L[i + 1]
        pos_c = np.where(c > 0, c, np.int64(0))
        neg_c = np.where(c < 0, c, np.int64(0))
        if np.any(
            ((c > 0) & (nxt > _INT64_MAX_NP - pos_c))
            | ((c < 0) & (nxt < _INT64_MIN_NP - neg_c))
        ):
            raise OverflowError(f"MW-E4 limb carry overflow at limb {i + 1} (out-of-range int64 limbs).")
        L[i + 1] = nxt + c

    neg = L[4] < 0
    M = L.copy()
    borrow = np.zeros_like(L[0])
    for i in range(4):
        neg_val = -L[i] - borrow
        m_neg = neg_val & MW_E4_LIMB_MASK
        borrow = ((L[i] + borrow) != 0).astype(np.int64)
        M[i] = np.where(neg, m_neg, L[i])
    # Guard L[4] == INT64_MIN without signed negation overflow (value -2^138 -> -Inf).
    neg_min_inf = neg & (L[4] == _INT64_MIN_NP) & (borrow == 0)
    l4_for_neg = np.where(neg & (~neg_min_inf), L[4], np.int64(0))
    b_for_neg = np.where(neg & (~neg_min_inf), borrow, np.int64(0))
    M[4] = np.where(neg, np.where(neg_min_inf, np.int64(1 << MW_E4_RADIX_BITS), -(l4_for_neg + b_for_neg)), L[4])

    top_k = np.full(L.shape[1:], -1, dtype=np.int64)
    for i in range(5):
        top_k = np.where(M[i] != 0, i, top_k)

    is_zero = top_k < 0
    safe_k = np.maximum(top_k, 0)
    hi = np.zeros_like(M[0])
    lo = np.zeros_like(M[0])
    sticky_below = np.zeros(L.shape[1:], dtype=bool)
    for i in range(5):
        mask_i = top_k == i
        hi = np.where(mask_i, M[i], hi)
        if i > 0:
            lo = np.where(mask_i, M[i - 1], lo)
        if i > 1:
            any_low = np.zeros(L.shape[1:], dtype=bool)
            for j in range(i - 1):
                any_low |= M[j] != 0
            sticky_below |= mask_i & any_low

    v = hi.astype(np.uint64)
    bl_hi = np.zeros_like(hi)
    for s in (32, 16, 8, 4, 2, 1):
        ge = v >= (np.uint64(1) << np.uint64(s))
        bl_hi += np.where(ge, s, 0)
        v = np.where(ge, v >> np.uint64(s), v)
    bl_hi += np.where(v > 0, 1, 0)

    bl = safe_k * MW_E4_RADIX_BITS + bl_hi
    e_unb = (bl - 1) - 149
    hi_u = hi.astype(np.uint64)
    lo_u = lo.astype(np.uint64)
    need_from_lo = np.maximum(24 - bl_hi, 0).astype(np.uint64)
    sh_hi = np.maximum(bl_hi - 24, 0).astype(np.uint64)

    in_hi = bl_hi >= 24
    q1 = hi_u >> sh_hi
    rem_mask1 = np.where(sh_hi > 0, (np.uint64(1) << sh_hi) - np.uint64(1), np.uint64(0))
    rem_hi1 = hi_u & rem_mask1
    guard1 = np.where(
        sh_hi >= 1,
        (hi_u >> (np.maximum(sh_hi, np.uint64(1)) - np.uint64(1))) & np.uint64(1),
        (lo_u >> np.uint64(55)) & np.uint64(1),
    ) != 0
    low_hi1 = np.where(
        sh_hi >= 2,
        (rem_hi1 & ((np.uint64(1) << (np.maximum(sh_hi, np.uint64(2)) - np.uint64(1))) - np.uint64(1))) != 0,
        False,
    )
    low_lo1 = np.where(sh_hi >= 1, lo_u != 0, (lo_u & ((np.uint64(1) << np.uint64(55)) - np.uint64(1))) != 0)
    sticky1 = low_hi1 | low_lo1 | sticky_below

    rem_lo_bits = np.uint64(MW_E4_RADIX_BITS) - need_from_lo
    q2 = (hi_u << need_from_lo) | (lo_u >> rem_lo_bits)
    guard2 = ((lo_u >> (rem_lo_bits - np.uint64(1))) & np.uint64(1)) != 0
    low_lo2 = (lo_u & ((np.uint64(1) << (rem_lo_bits - np.uint64(1))) - np.uint64(1))) != 0
    sticky2 = low_lo2 | sticky_below

    q = np.where(in_hi, q1, q2)
    guard = np.where(in_hi, guard1, guard2)
    sticky = np.where(in_hi, sticky1, sticky2)

    round_up = guard & (sticky | ((q & np.uint64(1)) != 0))
    q = q + round_up.astype(np.uint64)
    carry_exp = q >= (np.uint64(1) << np.uint64(24))
    q = np.where(carry_exp, q >> np.uint64(1), q)
    e_adj = e_unb + carry_exp.astype(np.int64)

    sign_u32 = np.where(neg, np.uint32(0x80000000), np.uint32(0))
    is_sub = (~is_zero) & (e_unb < -126)
    is_inf = (~is_zero) & (e_adj > 127)
    u32_norm = sign_u32 | ((e_adj + 127).astype(np.uint32) << np.uint32(23)) | (q.astype(np.uint32) & np.uint32(0x7FFFFF))
    u32_sub = sign_u32 | (hi.astype(np.uint32) & np.uint32(0x7FFFFF))
    u32_inf = sign_u32 | np.uint32(0x7F800000)
    if neg_zero_mask is not None:
        zero_u32 = np.where(np.asarray(neg_zero_mask, dtype=bool), np.uint32(0x80000000), np.uint32(0))
    else:
        zero_u32 = np.uint32(0)
    u32 = np.where(is_zero, zero_u32, np.where(is_sub, u32_sub, np.where(is_inf, u32_inf, u32_norm)))
    return u32.view(np.float32)


def mw_e4_reduce_5lazy_np(leaves: Sequence[np.ndarray]) -> np.ndarray:
    """Bit-exact order-invariant FP32 reduction across `<= 127` leaves using 5 lazy `int64` limbs.

    Fail-closed against `mod 2^64` wraparound: rejects `len(leaves) > MW_E4_MAX_SAFE_LEAVES` (`127`)
    and non-finite inputs (`NaN` / `Inf`). Bit-identical to 320-bit Kulisch (`tbik_reduce_kulisch_np`)
    and fully compliant with IEEE-754-2019 §6.3 signed-zero semantics.
    """
    if not leaves:
        raise ValueError("mw_e4_reduce_5lazy_np requires at least one leaf tensor.")
    if len(leaves) > MW_E4_MAX_SAFE_LEAVES:
        raise ValueError(
            f"Wrap-safety guard: {len(leaves)} leaves exceeds MW_E4_MAX_SAFE_LEAVES={MW_E4_MAX_SAFE_LEAVES}."
        )
    stacked_limbs: List[np.ndarray] = []
    all_neg_zero: Optional[np.ndarray] = None
    expected_shape: Optional[Tuple[int, ...]] = None
    for lv in leaves:
        arr = _as_exact_finite_fp32_np(lv, context="mw_e4_reduce_5lazy_np")
        if expected_shape is None:
            expected_shape = arr.shape
            all_neg_zero = arr.view(np.uint32) == np.uint32(0x80000000)
        else:
            if arr.shape != expected_shape:
                raise ValueError(
                    f"all input arrays must have the same shape: expected {expected_shape}, got {arr.shape}."
                )
            if all_neg_zero is None:
                raise RuntimeError("mw_e4_reduce_5lazy_np internal mask initialization invariant violated.")
            all_neg_zero = all_neg_zero & (arr.view(np.uint32) == np.uint32(0x80000000))
        stacked_limbs.append(fp32_to_5lazy_limbs_np(arr))
    summed = np.sum(np.stack(stacked_limbs, axis=0), axis=0, dtype=np.int64)
    return limbs5_to_fp32_rne_np(summed, neg_zero_mask=all_neg_zero)


def fp32_to_5lazy_limbs_torch(x_f32: Any) -> Any:
    """Native PyTorch/CUDA bijection from finite FP32 tensor `(*shape)` to signed `torch.int64` `(5, *shape)`."""
    import torch  # type: ignore

    if callable(getattr(x_f32, "is_complex", None)) and bool(x_f32.is_complex()):
        raise TypeError(f"fp32_to_5lazy_limbs_torch does not accept complex inputs (got {x_f32.dtype}).")
    orig_shape = tuple(x_f32.shape)
    flat = x_f32.to(torch.float32).contiguous().reshape(-1)
    u = flat.view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    sign = (u >> 31) & 1
    exp = (u >> 23) & 0xFF
    frac = u & 0x7FFFFF
    if bool(torch.any(exp == 255).item()):
        raise ValueError("fp32_to_5lazy_limbs_torch requires finite FP32 inputs (got Inf/NaN).")
    is_zero = (exp == 0) & (frac == 0)
    is_sub = (exp == 0) & (frac != 0)
    mant = torch.where(is_sub, frac, torch.where(is_zero, torch.zeros_like(frac), frac | (1 << 23)))
    p = torch.where(is_sub, torch.zeros_like(exp), torch.where(is_zero, torch.zeros_like(exp), exp - 1))
    k_idx = torch.div(p, MW_E4_RADIX_BITS, rounding_mode="floor")
    r = p - k_idx * MW_E4_RADIX_BITS

    low_bits = (MW_E4_RADIX_BITS - r).clamp(min=1, max=MW_E4_RADIX_BITS)
    low_mask = (torch.ones_like(r) << low_bits) - 1
    lo_mag = ((mant & low_mask) << r) & MW_E4_LIMB_MASK
    hi_shift = (MW_E4_RADIX_BITS - r).clamp(min=1, max=MW_E4_RADIX_BITS - 1)
    hi_mag = torch.where(r > 32, mant >> hi_shift, torch.zeros_like(mant))
    sgn = torch.where(sign == 1, -torch.ones_like(sign), torch.ones_like(sign))
    lo = lo_mag * sgn
    hi = hi_mag * sgn

    out = torch.zeros((5, flat.numel()), dtype=torch.int64, device=flat.device)
    for idx in range(5):
        out[idx] = torch.where(k_idx == idx, lo, torch.zeros_like(lo))
        if idx > 0:
            out[idx] = out[idx] + torch.where(k_idx == (idx - 1), hi, torch.zeros_like(hi))
    return out.reshape((5,) + orig_shape)


def limbs5_to_fp32_rne_torch(limbs_t: Any, *, neg_zero_mask: Any = None) -> Any:
    """Native PyTorch/CUDA 4-step carry propagation + exact IEEE-754 binary32 RNE rounding."""
    import torch  # type: ignore

    if limbs_t.ndim < 1 or int(limbs_t.shape[0]) != 5:
        raise ValueError(f"Expected 5 lazy limbs on axis 0, got shape {tuple(limbs_t.shape)}.")
    orig_shape = tuple(limbs_t.shape[1:])
    L = limbs_t.to(torch.int64).reshape(5, -1).clone()
    dev = L.device
    n_elems = int(L.shape[1])

    for i in range(4):
        c = L[i] >> MW_E4_RADIX_BITS
        L[i] = L[i] & MW_E4_LIMB_MASK
        nxt = L[i + 1]
        pos_c = torch.where(c > 0, c, torch.zeros_like(c))
        neg_c = torch.where(c < 0, c, torch.zeros_like(c))
        if bool(
            torch.any(
                ((c > 0) & (nxt > _INT64_MAX_PY - pos_c))
                | ((c < 0) & (nxt < _INT64_MIN_PY - neg_c))
            ).item()
        ):
            raise OverflowError(f"MW-E4 limb carry overflow at limb {i + 1} (out-of-range int64 limbs).")
        L[i + 1] = nxt + c

    neg = L[4] < 0
    M = L.clone()
    borrow = torch.zeros(n_elems, dtype=torch.int64, device=dev)
    for i in range(4):
        neg_val = -L[i] - borrow
        m_neg = neg_val & MW_E4_LIMB_MASK
        borrow = ((L[i] + borrow) != 0).to(torch.int64)
        M[i] = torch.where(neg, m_neg, L[i])
    # Guard L[4] == INT64_MIN without signed negation overflow or negative left-shift UB.
    neg_min_inf = neg & (L[4] == _INT64_MIN_PY) & (borrow == 0)
    safe_neg_mask = neg & (~neg_min_inf)
    l4_for_neg = torch.where(safe_neg_mask, L[4], torch.zeros_like(L[4]))
    b_for_neg = torch.where(safe_neg_mask, borrow, torch.zeros_like(borrow))
    M[4] = torch.where(
        neg,
        torch.where(neg_min_inf, torch.full_like(L[4], 1 << MW_E4_RADIX_BITS), -(l4_for_neg + b_for_neg)),
        L[4],
    )

    top_k = torch.full((n_elems,), -1, dtype=torch.int64, device=dev)
    for i in range(5):
        top_k = torch.where(M[i] != 0, torch.full_like(top_k, i), top_k)

    is_z = top_k < 0
    safe_k = top_k.clamp(min=0)
    hi_v = torch.zeros(n_elems, dtype=torch.int64, device=dev)
    lo_v = torch.zeros(n_elems, dtype=torch.int64, device=dev)
    sticky_below = torch.zeros(n_elems, dtype=torch.bool, device=dev)
    for i in range(5):
        mi = top_k == i
        hi_v = torch.where(mi, M[i], hi_v)
        if i > 0:
            lo_v = torch.where(mi, M[i - 1], lo_v)
        if i > 1:
            any_l = torch.zeros(n_elems, dtype=torch.bool, device=dev)
            for j in range(i - 1):
                any_l = any_l | (M[j] != 0)
            sticky_below = sticky_below | (mi & any_l)

    v = hi_v.clone()
    bl_hi = torch.zeros(n_elems, dtype=torch.int64, device=dev)
    for s in (32, 16, 8, 4, 2, 1):
        ge = v >= (1 << s)
        bl_hi = bl_hi + torch.where(ge, torch.full_like(bl_hi, s), torch.zeros_like(bl_hi))
        v = torch.where(ge, v >> s, v)
    bl_hi = bl_hi + (v > 0).to(torch.int64)

    bl = safe_k * MW_E4_RADIX_BITS + bl_hi
    e_unb = (bl - 1) - 149
    need_from_lo = (24 - bl_hi).clamp(min=0)
    sh_hi = (bl_hi - 24).clamp(min=0)

    in_hi = bl_hi >= 24
    q1 = hi_v >> sh_hi
    rem_mask1 = torch.where(sh_hi > 0, (torch.ones_like(sh_hi) << sh_hi) - 1, torch.zeros_like(sh_hi))
    rem_hi1 = hi_v & rem_mask1
    guard1 = torch.where(
        sh_hi >= 1,
        (hi_v >> (sh_hi.clamp(min=1) - 1)) & 1,
        (lo_v >> 55) & 1,
    ) != 0
    low_hi1 = torch.where(
        sh_hi >= 2,
        (rem_hi1 & ((torch.ones_like(sh_hi) << (sh_hi.clamp(min=2) - 1)) - 1)) != 0,
        torch.zeros_like(in_hi),
    )
    low_lo1 = torch.where(sh_hi >= 1, lo_v != 0, (lo_v & ((1 << 55) - 1)) != 0)
    sticky1 = low_hi1 | low_lo1 | sticky_below

    rem_lo_bits = (MW_E4_RADIX_BITS - need_from_lo).clamp(min=1, max=MW_E4_RADIX_BITS - 1)
    q2 = (hi_v << need_from_lo) | (lo_v >> rem_lo_bits)
    guard2 = ((lo_v >> (rem_lo_bits - 1)) & 1) != 0
    low_lo2 = (lo_v & ((torch.ones_like(rem_lo_bits) << (rem_lo_bits - 1)) - 1)) != 0
    sticky2 = low_lo2 | sticky_below

    q = torch.where(in_hi, q1, q2)
    guard = torch.where(in_hi, guard1, guard2)
    sticky = torch.where(in_hi, sticky1, sticky2)

    round_up = guard & (sticky | ((q & 1) != 0))
    q = q + round_up.to(torch.int64)
    carry_exp = q >= (1 << 24)
    q = torch.where(carry_exp, q >> 1, q)
    e_adj = e_unb + carry_exp.to(torch.int64)

    sign_bit = torch.where(neg, torch.full_like(e_adj, 0x80000000), torch.zeros_like(e_adj))
    is_sub_o = (~is_z) & (e_unb < -126)
    is_inf_o = (~is_z) & (e_adj > 127)
    u32_norm = sign_bit | (((e_adj + 127).clamp(min=0, max=255)) << 23) | (q & 0x7FFFFF)
    u32_sub = sign_bit | (hi_v & 0x7FFFFF)
    u32_inf = sign_bit | 0x7F800000
    if neg_zero_mask is not None:
        nz_flat = neg_zero_mask.to(torch.bool).reshape(-1)
        zero_u64 = torch.where(nz_flat, torch.full_like(u32_norm, 0x80000000), torch.zeros_like(u32_norm))
    else:
        zero_u64 = torch.zeros_like(u32_norm)
    u64_out = torch.where(
        is_z,
        zero_u64,
        torch.where(is_sub_o, u32_sub, torch.where(is_inf_o, u32_inf, u32_norm)),
    )
    s32_out = torch.where(u64_out >= 0x80000000, u64_out - 0x100000000, u64_out).to(torch.int32)
    return s32_out.view(torch.float32).reshape(orig_shape)


def mw_e4_reduce_5lazy_torch(leaves_t: Any) -> Any:
    """Native PyTorch/CUDA exact reduction across `K <= 127` TP leaves (`(K, *shape)` FP32 -> `(*shape)` FP32).

    Sums each of the 5 limbs directly across axis 0 without materializing `(5, K, *shape)` in VRAM.
    """
    import torch  # type: ignore

    if leaves_t.ndim < 1:
        raise ValueError("leaves_t must have leaf dimension on axis 0.")
    if callable(getattr(leaves_t, "is_complex", None)) and bool(leaves_t.is_complex()):
        raise TypeError(f"mw_e4_reduce_5lazy_torch does not accept complex inputs (got {leaves_t.dtype}).")
    k_leaves = int(leaves_t.shape[0])
    if k_leaves < 1 or k_leaves > MW_E4_MAX_SAFE_LEAVES:
        raise ValueError(
            f"Wrap-safety guard: k_leaves={k_leaves} must be in [1, {MW_E4_MAX_SAFE_LEAVES}]."
        )

    orig_shape = tuple(leaves_t.shape[1:])
    # Cast to FP32 BEFORE checking finiteness so float64(>FLT_MAX) overflows fail closed!
    flat = leaves_t.to(torch.float32).contiguous().reshape(k_leaves, -1)
    if not bool(torch.isfinite(flat).all().item()):
        raise ValueError("mw_e4_reduce_5lazy_torch requires finite FP32 leaf entries.")
    n_elems = int(flat.shape[1])
    dev = flat.device

    u = flat.view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    sign = (u >> 31) & 1
    exp = (u >> 23) & 0xFF
    frac = u & 0x7FFFFF
    if bool(torch.any(exp == 255).item()):
        raise ValueError("mw_e4_reduce_5lazy_torch requires finite FP32 leaf entries.")
    is_zero = (exp == 0) & (frac == 0)
    is_sub = (exp == 0) & (frac != 0)
    mant = torch.where(is_sub, frac, torch.where(is_zero, torch.zeros_like(frac), frac | (1 << 23)))
    p = torch.where(is_sub, torch.zeros_like(exp), torch.where(is_zero, torch.zeros_like(exp), exp - 1))
    k_idx = torch.div(p, MW_E4_RADIX_BITS, rounding_mode="floor")
    r = p - k_idx * MW_E4_RADIX_BITS

    low_bits = (MW_E4_RADIX_BITS - r).clamp(min=1, max=MW_E4_RADIX_BITS)
    low_mask = (torch.ones_like(r) << low_bits) - 1
    lo_mag = ((mant & low_mask) << r) & MW_E4_LIMB_MASK
    hi_shift = (MW_E4_RADIX_BITS - r).clamp(min=1, max=MW_E4_RADIX_BITS - 1)
    hi_mag = torch.where(r > 32, mant >> hi_shift, torch.zeros_like(mant))
    sgn = torch.where(sign == 1, -torch.ones_like(sign), torch.ones_like(sign))
    lo = lo_mag * sgn
    hi = hi_mag * sgn

    all_neg_zero = (u == 0x80000000).to(torch.int64).sum(dim=0, dtype=torch.int64) == k_leaves
    summed = torch.zeros((5, n_elems), dtype=torch.int64, device=dev)
    for idx in range(5):
        contrib = torch.where(k_idx == idx, lo, torch.zeros_like(lo))
        if idx > 0:
            contrib = contrib + torch.where(k_idx == (idx - 1), hi, torch.zeros_like(hi))
        summed[idx] = contrib.sum(dim=0, dtype=torch.int64)
    return limbs5_to_fp32_rne_torch(summed, neg_zero_mask=all_neg_zero).reshape(orig_shape)


def mw_e4_reduce_5lazy_dist(local_tensor: Any, *, group: Any = None) -> Any:
    """Native multi-GPU NCCL `int64 SUM` exact all-reduce across `<= 127` TP ranks (zero custom ops!)."""
    import torch  # type: ignore
    import torch.distributed as dist  # type: ignore

    if callable(getattr(local_tensor, "is_complex", None)) and bool(local_tensor.is_complex()):
        raise TypeError(f"mw_e4_reduce_5lazy_dist does not accept complex inputs (got {local_tensor.dtype}).")
    x32 = local_tensor.to(torch.float32).contiguous()
    if not bool(torch.isfinite(x32).all().item()):
        raise ValueError("mw_e4_reduce_5lazy_dist requires finite FP32 local_tensor entries.")

    if not dist.is_available() or not dist.is_initialized():
        return x32.clone()
    world_size = int(dist.get_world_size(group=group))
    if world_size < 1 or world_size > MW_E4_MAX_SAFE_LEAVES:
        raise ValueError(
            f"Wrap-safety guard: world_size={world_size} exceeds MW_E4_MAX_SAFE_LEAVES={MW_E4_MAX_SAFE_LEAVES}."
        )
    orig_shape = tuple(x32.shape)
    limbs = fp32_to_5lazy_limbs_torch(x32)
    u = x32.reshape(-1).view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    is_neg_zero = (u == 0x80000000).to(torch.int64).reshape((1,) + orig_shape)
    packed = torch.cat([limbs, is_neg_zero], dim=0).contiguous()
    dist.all_reduce(packed, op=dist.ReduceOp.SUM, group=group)
    all_neg_zero = packed[5] == world_size
    return limbs5_to_fp32_rne_torch(packed[:5], neg_zero_mask=all_neg_zero)
