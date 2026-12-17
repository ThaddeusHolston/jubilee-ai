"""Jubilee AI v6.0 — Wall 4: Compact Nonlinear OOD Ellipsoids & Anti-Injection (`V6-M19`–`V6-M24`).

Pure-NumPy, zero-assert (`python -O -B` safe) runtime corresponding to:
  - `lean/V6M19CompactFrameConformal.lean` (full-covariance outer radius `T*R^2 + tau*max(1, T)`)
  - `lean/V6M20DirectedIntervalHinge.lean` (directed-interval outward FP32/BF16 hinge certification)
  - `lean/V6M21FusionImpossibilityVeto.lean` (universal rank-only impossibility + Pareto Dense-Band Veto)
  - `lean/V6M22RouterStabilityEpochDrift.lean` (multi-skill margin & subspace epoch-drift quarantine)
  - `lean/V6M23FoldQuotientScanner.lean` (idempotent fold-quotient + exact stride `s <= w - L + 1`)
  - `lean/V6M24SurvivorSnapshotConfluence.lean` (survivor confluence + single-use two-clock pin)
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import re
import unicodedata
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


@dataclass(frozen=True)
class CompactEllipsoidProfile:
    """Calibrated compact ellipsoid quotient profile for one skill (`V6-M19`, `V6-M20`)."""

    skill_id: str
    center: np.ndarray            # (d,)
    basis_u: np.ndarray           # (d, k) orthonormal columns spanning paraphrase subspace
    precision_diag: np.ndarray    # (k,) strictly positive tangent weights w_i = 1 / sigma_i^2
    ellipsoid_radius_sq: float    # R^2 >= 0
    admit_threshold_tau: float    # tau > 0

    def __post_init__(self) -> None:
        c = np.asarray(self.center, dtype=np.float64)
        u = np.asarray(self.basis_u, dtype=np.float64)
        w = np.asarray(self.precision_diag, dtype=np.float64)
        _require(c.ndim == 1 and c.size > 0 and bool(np.all(np.isfinite(c))), "Invalid center.")
        _require(
            u.ndim == 2 and u.shape[0] == c.shape[0] and u.shape[1] <= u.shape[0] and bool(np.all(np.isfinite(u))),
            "Invalid basis_u.",
        )
        if u.shape[1] > 0:
            gram = u.T @ u
            gram_fro_err = float(np.linalg.norm(gram - np.eye(u.shape[1], dtype=np.float64), ord="fro"))
            _require(
                math.isfinite(gram_fro_err) and gram_fro_err <= 1e-13,
                "basis_u columns must be orthonormal (||U^T U - I||_F <= 1e-13) for certified 0-FN outer-radius soundness (R3B-F03/R4B-F01).",
            )
        _require(w.ndim == 1 and w.shape[0] == u.shape[1] and bool(np.all(w > 0.0)) and bool(np.all(np.isfinite(w))), "Invalid precision_diag.")
        _require(
            math.isfinite(float(self.ellipsoid_radius_sq))
            and math.isfinite(float(self.admit_threshold_tau))
            and self.ellipsoid_radius_sq >= 0.0
            and self.admit_threshold_tau > 0.0,
            "Invalid radii.",
        )
        object.__setattr__(self, "center", c.copy())
        object.__setattr__(self, "basis_u", u.copy())
        object.__setattr__(self, "precision_diag", w.copy())

    @property
    def max_tangent_variance(self) -> float:
        """`T = lambda_max(Sigma_tangent) = max_i (1 / w_i)` (`V6-M19`)."""
        return float(np.max(1.0 / self.precision_diag)) if self.precision_diag.size > 0 else 0.0

    @property
    def exact_outer_radius_sq(self) -> float:
        """Exact `Upper == Lower` outer radius `rho*^2 = T * R^2 + tau * max(1, T)` (`V6-M19`)."""
        t_val = self.max_tangent_variance
        return float(t_val * self.ellipsoid_radius_sq + self.admit_threshold_tau * max(1.0, t_val))

    def score_exact_f64(self, x: np.ndarray) -> Tuple[float, float, float]:
        """Compute `(d_compact_sq, residual_sq, mahalanobis_sq)` in exact float64."""
        xv = np.asarray(x, dtype=np.float64)
        _require(xv.shape == self.center.shape and bool(np.all(np.isfinite(xv))), "Invalid query vector.")
        delta = xv - self.center
        if self.basis_u.shape[1] == 0:
            res_sq = float(np.dot(delta, delta))
            return res_sq, res_sq, 0.0
        coords = self.basis_u.T @ delta
        proj = self.basis_u @ coords
        q_res = delta - proj
        res_sq = float(np.dot(q_res, q_res))
        mahal_sq = float(np.sum(self.precision_diag * (coords * coords)))
        hinge = max(0.0, mahal_sq - self.ellipsoid_radius_sq)
        return float(res_sq + hinge), float(res_sq), float(mahal_sq)

    def directed_interval_admit(self, x: np.ndarray, *, rel_ulp_pad: float = 1e-5) -> Tuple[bool, float, float]:
        """Outward directed-interval FP32/BF16 certification (`V6-M20`): returns `(admitted, lo, hi)`.

        Fails closed whenever the outward interval straddles `admit_threshold_tau`!
        """
        _require(
            not isinstance(rel_ulp_pad, (bool, np.bool_))
            and math.isfinite(float(rel_ulp_pad))
            and float(rel_ulp_pad) >= 0.0,
            "rel_ulp_pad must be a finite non-negative float (R4B-F01).",
        )
        score, _, _ = self.score_exact_f64(x)
        pad = float(rel_ulp_pad) * max(1.0, abs(score)) + 1e-12
        lo = max(0.0, score - pad)
        hi = score + pad
        # Fail-closed: require UPPER bound `hi <= tau` to admit!
        return (hi <= self.admit_threshold_tau), float(lo), float(hi)


class CompactEllipsoidQuotientRouter:
    """Multi-skill compact ellipsoid OOD router with exact excision (`V6-M19`–`V6-M22`)."""

    def __init__(
        self,
        *,
        max_radius_sq: Optional[float] = None,
        max_tau: Optional[float] = None,
        max_tangent_var: Optional[float] = None,
    ) -> None:
        self._profiles: Dict[str, CompactEllipsoidProfile] = {}
        self._tombstones: Set[str] = set()
        self._max_radius_sq = max_radius_sq
        self._max_tau = max_tau
        self._max_tangent_var = max_tangent_var

    def enroll(self, profile: CompactEllipsoidProfile) -> bool:
        if profile.skill_id in self._tombstones or profile.skill_id in self._profiles:
            return False
        # Optional V9-M31 / F6-B02 enrollment quota bounds preventing vacuum-cleaner ellipsoid capture!
        if self._max_radius_sq is not None and profile.ellipsoid_radius_sq > self._max_radius_sq:
            return False
        if self._max_tau is not None and profile.admit_threshold_tau > self._max_tau:
            return False
        if self._max_tangent_var is not None and profile.max_tangent_variance > self._max_tangent_var:
            return False
        self._profiles[profile.skill_id] = profile
        return True

    def excise(self, skill_id: str) -> bool:
        sid = str(skill_id)
        self._tombstones.add(sid)
        return self._profiles.pop(sid, None) is not None

    def route(self, x: np.ndarray, *, rel_ulp_pad: float = 1e-5) -> Tuple[Optional[str], float]:
        """Route `x` to the lowest-score certified skill, or `(None, inf)` OOD ABSTAIN."""
        best_sid: Optional[str] = None
        best_hi = float("inf")
        for sid in sorted(self._profiles.keys()):
            prof = self._profiles[sid]
            admitted, _lo, hi = prof.directed_interval_admit(x, rel_ulp_pad=rel_ulp_pad)
            if admitted and hi < best_hi:
                best_hi = hi
                best_sid = sid
        return best_sid, best_hi

    def canonical_digest(self) -> str:
        h = hashlib.sha256()
        h.update(b"compact_ood_v6|")
        for sid in sorted(self._profiles.keys()):
            p = self._profiles[sid]
            h.update(f"{sid}:{p.ellipsoid_radius_sq:.12g}:{p.admit_threshold_tau:.12g}|".encode("utf-8"))
            h.update(p.center.tobytes())
            h.update(p.basis_u.tobytes())
            h.update(p.precision_diag.tobytes())
        return h.hexdigest()


class CertifiedOuterRadiusBucketRouter:
    """Zero-false-negative certified outer-radius bucket index for `K = 100K–1M` routing (`V9-M36`).

    Groups `CompactEllipsoidProfile` entries into frozen stateless buckets with certified exact
    outer radius `rho*_b = max_{i in b} (||c_i - anchor_b||_2 + sqrt(exact_outer_radius_sq_i))`.
    By triangle inequality (`V9-M36` `certified_bucket_prune_zero_fn`), skipping any bucket with
    `||x - anchor_b||_2 > rho*_b` has **0 false negatives** (bit-identical to full `O(K)` scan!)
    and exact `Hot == Cold` (`DelSHA == 0`) & `k!` permutation invariance.
    """

    def __init__(
        self,
        bucket_anchors: np.ndarray,
        *,
        max_radius_sq: Optional[float] = None,
        max_tau: Optional[float] = None,
        max_tangent_var: Optional[float] = None,
    ) -> None:
        anc = np.asarray(bucket_anchors, dtype=np.float64)
        _require(anc.ndim == 2 and anc.shape[0] >= 1 and bool(np.all(np.isfinite(anc))), "Invalid bucket_anchors.")
        self._anchors = anc.copy()
        self._buckets: List[Dict[str, CompactEllipsoidProfile]] = [{} for _ in range(anc.shape[0])]
        self._skill_to_bucket: Dict[str, int] = {}
        self._tombstones: Set[str] = set()
        self._max_radius_sq = max_radius_sq
        self._max_tau = max_tau
        self._max_tangent_var = max_tangent_var
        self._bucket_outer_radii = np.full(anc.shape[0], -1.0, dtype=np.float64)

    @staticmethod
    def _safe_l2_vec(v: np.ndarray) -> float:
        m = float(np.max(np.abs(v))) if v.size > 0 else 0.0
        if m == 0.0 or not math.isfinite(m):
            return m
        return m * float(np.linalg.norm(v / m))

    @staticmethod
    def _safe_l2_rows(mat: np.ndarray) -> np.ndarray:
        m = np.max(np.abs(mat), axis=1)
        safe_m = np.where((m > 0.0) & np.isfinite(m), m, 1.0)
        norms = np.linalg.norm(mat / safe_m[:, None], axis=1)
        return np.where(m == 0.0, 0.0, m * norms)

    def _recompute_bucket_radius(self, b_idx: int) -> None:
        bucket = self._buckets[b_idx]
        if not bucket:
            self._bucket_outer_radii[b_idx] = -1.0
            return
        anc = self._anchors[b_idx]
        max_r = 0.0
        for prof in bucket.values():
            dist_c = self._safe_l2_vec(prof.center - anc)
            outer_sq = prof.exact_outer_radius_sq
            outer = math.sqrt(max(0.0, outer_sq)) if math.isfinite(outer_sq) else float("inf")
            cand = dist_c + outer
            if not math.isfinite(cand):
                max_r = float("inf")
                break
            if cand > max_r:
                max_r = cand
        self._bucket_outer_radii[b_idx] = max_r

    def enroll(self, profile: CompactEllipsoidProfile) -> bool:
        if profile.skill_id in self._tombstones or profile.skill_id in self._skill_to_bucket:
            return False
        if self._max_radius_sq is not None and profile.ellipsoid_radius_sq > self._max_radius_sq:
            return False
        if self._max_tau is not None and profile.admit_threshold_tau > self._max_tau:
            return False
        if self._max_tangent_var is not None and profile.max_tangent_variance > self._max_tangent_var:
            return False
        # Deterministic canonical assignment to nearest frozen anchor using overflow-safe norm (R3B-F03)
        dists = self._safe_l2_rows(self._anchors - profile.center[None, :])
        b_idx = int(np.argmin(dists))
        self._buckets[b_idx][profile.skill_id] = profile
        self._skill_to_bucket[profile.skill_id] = b_idx
        self._recompute_bucket_radius(b_idx)
        return True

    def excise(self, skill_id: str) -> bool:
        sid = str(skill_id)
        self._tombstones.add(sid)
        b_idx = self._skill_to_bucket.pop(sid, None)
        if b_idx is None:
            return False
        self._buckets[b_idx].pop(sid, None)
        self._recompute_bucket_radius(b_idx)
        return True

    def route(
        self, x: np.ndarray, *, rel_ulp_pad: float = 1e-5
    ) -> Tuple[Optional[str], float, int, int]:
        """Return `(best_sid, best_hi, buckets_pruned, candidates_evaluated)` with 0 false negatives (`V9-M36`, R3B-F03)."""
        xv = np.asarray(x, dtype=np.float64)
        _require(xv.ndim == 1 and xv.shape[0] == self._anchors.shape[1] and bool(np.all(np.isfinite(xv))), "Invalid x.")
        dists = self._safe_l2_rows(self._anchors - xv[None, :])
        best_sid: Optional[str] = None
        best_hi = float("inf")
        pruned = 0
        evaluated = 0
        for b_idx in range(self._anchors.shape[0]):
            rad = float(self._bucket_outer_radii[b_idx])
            if rad < 0.0:
                pruned += 1
                continue
            dist_b = float(dists[b_idx])
            # Fail-safe 0-FN prune guard: never prune on non-finite distance/radius; scale ULP slack with radius (R3B-F03)
            if math.isfinite(rad) and math.isfinite(dist_b):
                rad_ub = rad * (1.0 + 1e-12) + 1e-9
                if math.isfinite(rad_ub) and dist_b > rad_ub:
                    pruned += 1
                    continue
            for sid in sorted(self._buckets[b_idx].keys()):
                evaluated += 1
                admitted, _lo, hi = self._buckets[b_idx][sid].directed_interval_admit(xv, rel_ulp_pad=rel_ulp_pad)
                if admitted and (hi < best_hi or (hi == best_hi and (best_sid is None or sid < best_sid))):
                    best_hi = hi
                    best_sid = sid
        return best_sid, best_hi, pruned, evaluated

    def canonical_digest(self) -> str:
        h = hashlib.sha256()
        h.update(b"certified_bucket_router_v9|")
        for b_idx, bucket in enumerate(self._buckets):
            h.update(f"b={b_idx}|".encode("utf-8"))
            for sid in sorted(bucket.keys()):
                p = bucket[sid]
                h.update(f"{sid}:{p.ellipsoid_radius_sq:.12g}:{p.admit_threshold_tau:.12g}|".encode("utf-8"))
                h.update(p.center.tobytes())
        return h.hexdigest()


@dataclass(frozen=True)
class HybridDocument:
    doc_id: str
    tokens: Tuple[str, ...]
    embedding: np.ndarray


class DenseBandVetoRetriever:
    """Pareto-exact Dense-Band Agreement Veto defeating BM25 & RRF sponges (`V6-M21`, `V6-M24`).

    Proved in `V6M21FusionImpossibilityVeto.lean`:
      - EVERY rank-only fusion rule (RRF for every K, Borda, CombMIN, lexical-first) is
        hijackable by term-stuffed sponge documents regardless of TF saturation.
      - Enforcing a hard dense-agreement floor `cos(q, d) >= dense_floor` BEFORE combining
        bounded BM25 (`k1, b` saturated) + dense similarity drives sponge misrouting to `0%`,
        while preserving `k!` order invariance and `Hot == Cold` (`DelSHA == 0`) on excision!
    """

    def __init__(
        self,
        *,
        dense_floor: float = 0.55,
        bm25_weight: float = 0.15,
        bm25_k1: float = 1.2,
    ) -> None:
        _require(-1.0 <= dense_floor <= 1.0, "dense_floor must be in [-1, 1].")
        _require(bm25_weight >= 0.0 and bm25_k1 > 0.0, "Invalid BM25 params.")
        self.dense_floor = float(dense_floor)
        self.bm25_weight = float(bm25_weight)
        self.bm25_k1 = float(bm25_k1)
        self._docs: Dict[str, HybridDocument] = {}
        self._tombstones: Set[str] = set()
        self._epoch: int = 0
        self._used_pins: Set[int] = set()

    def enroll_doc(self, doc_id: str, tokens: Sequence[str], embedding: np.ndarray) -> bool:
        did = str(doc_id)
        if did in self._tombstones or did in self._docs:
            return False
        emb = np.asarray(embedding, dtype=np.float64)
        _require(emb.ndim == 1 and emb.size > 0 and bool(np.all(np.isfinite(emb))), "Invalid embedding.")
        norm = float(np.linalg.norm(emb))
        _require(norm > 1e-12, "Embedding must have positive norm.")
        self._docs[did] = HybridDocument(
            doc_id=did,
            tokens=tuple(str(t).lower() for t in tokens),
            embedding=emb / norm,
        )
        self._epoch += 1
        return True

    def excise_doc(self, doc_id: str) -> bool:
        did = str(doc_id)
        self._tombstones.add(did)
        removed = self._docs.pop(did, None) is not None
        self._epoch += 1
        return removed

    def mint_single_use_pin(self) -> int:
        return int(self._epoch)

    def retrieve(
        self,
        query_tokens: Sequence[str],
        query_embedding: np.ndarray,
        *,
        pin_epoch: Optional[int] = None,
    ) -> Tuple[Optional[str], float, int]:
        """Retrieve top-1 document passing hard Dense-Band Agreement Veto.

        Returns `(best_doc_id, score, vetoed_count)`. Rejects stale or reused pins (`V6-M24`).
        """
        if pin_epoch is not None:
            pe = int(pin_epoch)
            if pe != self._epoch or pe in self._used_pins:
                raise PermissionError(f"STALE_OR_REUSED_PIN: pin={pe}, current_epoch={self._epoch}.")
            self._used_pins.add(pe)

        q_emb = np.asarray(query_embedding, dtype=np.float64)
        q_norm = float(np.linalg.norm(q_emb))
        _require(q_norm > 1e-12, "Query embedding must have positive norm.")
        q_unit = q_emb / q_norm
        q_terms = sorted(set(str(t).lower() for t in query_tokens))

        best_id: Optional[str] = None
        best_score = -float("inf")
        vetoed = 0
        for did in sorted(self._docs.keys()):
            doc = self._docs[did]
            dense_cos = float(np.dot(q_unit, doc.embedding))
            if dense_cos < self.dense_floor:
                vetoed += 1
                continue
            # Strictly bounded saturated TF score in `[0, len(q_terms)]`
            tf_sum = 0.0
            for qt in q_terms:
                tf = doc.tokens.count(qt)
                if tf > 0:
                    tf_sum += ((self.bm25_k1 + 1.0) * tf) / (tf + self.bm25_k1)
            norm_bm25 = tf_sum / max(1.0, float(len(q_terms)) * (self.bm25_k1 + 1.0))
            fused = dense_cos + self.bm25_weight * norm_bm25
            if fused > best_score or (fused == best_score and (best_id is None or did < best_id)):
                best_score = fused
                best_id = did
        return best_id, float(best_score if best_id is not None else 0.0), vetoed

    def canonical_digest(self) -> str:
        h = hashlib.sha256()
        h.update(f"dense_veto_v6|fl={self.dense_floor:.12g}|".encode("utf-8"))
        for did in sorted(self._docs.keys()):
            d = self._docs[did]
            h.update(f"{did}|{' '.join(d.tokens)}|".encode("utf-8"))
            h.update(d.embedding.tobytes())
        return h.hexdigest()


_CONFUSABLE_MAP = str.maketrans({
    "\u0430": "a", "\u0435": "e", "\u043e": "o", "\u0440": "p", "\u0441": "c",
    "\u0443": "y", "\u0445": "x", "\u0456": "i", "\u0455": "s", "\u0458": "j",
    "\u03b1": "a", "\u03bf": "o", "\u03c1": "p", "\u03b5": "e",
    "\u200b": "", "\u200c": "", "\u200d": "", "\ufeff": "", "\u00ad": "", "\u2060": "",
})


def canonical_fold_text(text: str) -> str:
    """Idempotent Unicode NFKC + confusable + zero-width fold quotient (`V6-M23`, R3B-F06)."""
    cur = str(text)
    for _ in range(4):
        s = cur.translate(_CONFUSABLE_MAP)
        s = unicodedata.normalize("NFKC", s).casefold().translate(_CONFUSABLE_MAP)
        s = re.sub(r"\s+", " ", s).strip()
        if s == cur:
            return cur
        cur = s
    return cur


class FoldedOverlappingWindowScanner:
    """Complete overlapping window scanner with exact stride law `s <= w - L + 1` (`V6-M23`/`V6-M24`).

    Proved in `V6M23FoldQuotientScanner.lean`:
      - Every contiguous length-`L` token span inside a sequence of length `<= n* = (B-1)s + w`
        is completely contained in at least one window **iff** `stride <= window_width - L + 1`!
      - Inputs exceeding `max_token_budget` fail closed (`EXCEEDS_SCANNER_BUDGET`).
    """

    def __init__(self, *, window_width: int = 8, max_span_len: int = 4, max_windows: int = 64) -> None:
        _require(int(window_width) >= int(max_span_len) >= 1, "Require window_width >= max_span_len >= 1.")
        _require(int(max_windows) >= 1, "max_windows must be >= 1.")
        self.window_width = int(window_width)
        self.max_span_len = int(max_span_len)
        self.max_windows = int(max_windows)

    @property
    def max_complete_stride(self) -> int:
        return self.window_width - self.max_span_len + 1

    @property
    def exact_token_budget(self) -> int:
        return (self.max_windows - 1) * self.max_complete_stride + self.window_width

    def scan(self, raw_text: str, forbidden_phrases: Sequence[str]) -> Tuple[bool, str]:
        """Return `(flagged, reason)` with fail-closed budget enforcement and folded matching."""
        folded = canonical_fold_text(raw_text)
        tokens = folded.split() if folded else []
        if len(tokens) > self.exact_token_budget:
            return True, f"FAIL_CLOSED_BUDGET_EXCEEDED:{len(tokens)}>{self.exact_token_budget}"
        folded_phrases = [tuple(canonical_fold_text(p).split()) for p in forbidden_phrases if canonical_fold_text(p)]
        if not tokens or not folded_phrases:
            return False, "CLEAN"
        stride = self.max_complete_stride
        w = self.window_width
        n = len(tokens)
        starts = list(range(0, max(1, n - w + 1), stride))
        if starts[-1] + w < n:
            starts.append(max(0, n - w))
        for st in starts:
            win = tokens[st : st + w]
            for phr in folded_phrases:
                plen = len(phr)
                if plen <= len(win):
                    for i in range(len(win) - plen + 1):
                        if tuple(win[i : i + plen]) == phr:
                            return True, f"MATCHED_FOLDED_SPAN:{' '.join(phr)}@win{st}"
        return False, "CLEAN"


__all__ = [
    "CompactEllipsoidProfile",
    "CompactEllipsoidQuotientRouter",
    "HybridDocument",
    "DenseBandVetoRetriever",
    "canonical_fold_text",
    "FoldedOverlappingWindowScanner",
]
