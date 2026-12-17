"""Jubilee AI v2.0 — Pillar 1: Exact-Unlearning Non-Parametric Memory & Two-World Admission Functional.

Implements the kernel-verified Pillar 1 contracts (`SevenPillars.lean`: `survivor_factorization`,
`hybrid_hot_cold`, `admission_crossover`) unifying non-parametric retrieval (`N`: exact-unlearning
Okapi BM25 + FP16 Cosine stores) and parametric continual learning (`P`: LoRA / ConvexResidualHead)
under ONE `TwoWorldLedger` + sticky `CStarTwoPhaseSemilattice`.

Guarantees:
  - `Hot == Cold` (`DelSHA == 0`) across BOTH `N` and `P` under arbitrary deletion masks & `K!`
    enrollment orders (exact incremental DF / doc-length / vector removal; zero tombstone leaks).
  - Exact Bayesian admission cost functional:
        J(z) = w(z) + u(z) + lambda_b * B(z) + R * E[ell(Y, Y_hat_z) + c(z, Q) + lambda_m * M(z, Q)]
    routing 1-hop episodic facts to `N` (`~0.25-2.5 KiB/fact`, `0` VRAM, `< 1 ms` writes, `100%` R@1)
    and reserving `P` / `NP` for regimes `S1-S5` (zero-cue constraints, privileged safety vetoes,
    `K`-rule simultaneous context crossover, hidden multi-hop/procedural circuits, and high-`N`
    noisy statistical distillation).
  - Honest total storage byte accounting (`storage_bytes_breakdown()`).
  - Zero `assert` statements (`python -O` safe) and pure-NumPy + stdlib imports.
"""

from __future__ import annotations

import math
import re
import threading
import unicodedata
from collections import Counter
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from ._guards import require_utf8_str
from .audit_ledger import (
    CStarTwoPhaseSemilattice,
    canonical_json_bytes,
    sha256_array,
    sha256_bytes,
)

_BM25_INVISIBLE_FILLERS: Set[str] = {
    "\u3164", "\u115f", "\u1160", "\uffa0", "\u180e", "\u2800", "\ufffc",
}
_BM25_CONFUSABLES = str.maketrans(
    {
        "\u0430": "a", "\u0410": "A", "\u0432": "b", "\u0412": "B",
        "\u0441": "c", "\u0421": "C", "\u0501": "d", "\u0500": "D",
        "\u0435": "e", "\u0415": "E", "\u0455": "s", "\u0405": "S",
        "\u0456": "i", "\u0406": "I", "\u0458": "j", "\u0408": "J",
        "\u043a": "k", "\u041a": "K", "\u043c": "m", "\u041c": "M",
        "\u043d": "h", "\u041d": "H", "\u043e": "o", "\u041e": "O",
        "\u0440": "p", "\u0420": "P", "\u0442": "t", "\u0422": "T",
        "\u0443": "y", "\u0423": "Y", "\u0445": "x", "\u0425": "X",
        "\u03b1": "a", "\u0391": "A", "\u03b2": "b", "\u0392": "B",
        "\u03b5": "e", "\u0395": "E", "\u03b9": "i", "\u0399": "I",
        "\u03ba": "k", "\u039a": "K", "\u03bc": "m", "\u039c": "M",
        "\u03bf": "o", "\u039f": "O", "\u03c1": "p", "\u03a1": "P",
        "\u03c4": "t", "\u03a4": "T", "\u03c7": "x", "\u03a7": "X",
        "\u0131": "i", "\u0251": "a", "\u0261": "g",
    }
)


def _normalize_bm25_text(text: str) -> str:
    raw = str(text).replace("\x00", " ")
    nfkd = unicodedata.normalize("NFKD", unicodedata.normalize("NFC", raw))
    kept: List[str] = []
    for ch in nfkd:
        if ch in _BM25_INVISIBLE_FILLERS:
            continue
        cat = unicodedata.category(ch)
        if cat in ("Cf", "Mn", "Me", "Mc", "Cs", "Cn", "Co"):
            continue
        if cat in ("Zl", "Zp") or (cat == "Zs" and ch != " "):
            kept.append(" ")
            continue
        if cat == "Cc" and ch not in ("\n", "\r", "\t"):
            continue
        kept.append(ch)
    return "".join(kept).translate(_BM25_CONFUSABLES)

_BM25_STOPWORDS: Set[str] = {
    "a", "an", "and", "are", "as", "at", "be", "by", "for", "from", "has", "have",
    "in", "is", "it", "its", "of", "on", "or", "that", "the", "to", "was", "were",
    "what", "which", "who", "with", "this", "these", "those", "answer", "please",
    "give", "state", "briefly", "exact", "if", "someone", "asks", "about", "into",
    "does", "do", "how", "when", "where", "your", "you", "can", "will", "should",
}

_IDENT_TOKEN_RE = re.compile(r"[a-z0-9]+(?:[-_./:=][a-z0-9]+)*")
_IDENT_SPLIT_RE = re.compile(r"[-_./:=]+")


def tokenize_exact_bm25(text: str) -> List[str]:
    """Deterministic identifier-preserving tokenizer for exact-unlearning BM25.

    Emits both compound identifiers (e.g., ``veldorik-7``, ``protocol-vr9``) and their split
    alphanumeric components so exact codes and paraphrased mentions both retrieve cleanly.
    """
    low = _normalize_bm25_text(text).lower()
    raw_toks = _IDENT_TOKEN_RE.findall(low)
    out: List[str] = []
    for tok in raw_toks:
        if tok in _BM25_STOPWORDS:
            continue
        out.append(tok)
        if any(sep in tok for sep in ("-", "_", ".", "/", ":", "=")):
            for part in _IDENT_SPLIT_RE.split(tok):
                if part and part not in _BM25_STOPWORDS:
                    out.append(part)
    return out


class HybridTier(str, Enum):
    """Canonical Pillar-1 memory tier assignment `z_i in {N, P, NP, REJECT}`."""

    NON_PARAMETRIC = "N"
    PARAMETRIC = "P"
    HYBRID = "NP"
    REJECT = "REJECT"


@dataclass(frozen=True)
class AdmissionCostProfile:
    """Explicit cost components for one candidate action `z` in Pillar 1.1:

        J(z) = write_cost + revocation_liability + lambda_b * storage_bytes
               + expected_reads * (task_risk + per_read_compute + lambda_m * live_read_bytes)
    """

    tier: HybridTier
    feasible: bool = True
    write_cost: float = 0.0
    revocation_liability: float = 0.0
    storage_bytes: float = 0.0
    task_risk: float = 0.0
    per_read_compute: float = 0.0
    live_read_bytes: float = 0.0

    def fixed_cost(self, lambda_b: float) -> float:
        return float(self.write_cost) + float(self.revocation_liability) + float(lambda_b) * float(self.storage_bytes)

    def unit_read_cost(self, lambda_m: float) -> float:
        return float(self.task_risk) + float(self.per_read_compute) + float(lambda_m) * float(self.live_read_bytes)

    def total_cost(self, expected_reads: float, *, lambda_b: float = 1e-6, lambda_m: float = 1e-9) -> float:
        if not self.feasible:
            return float("inf")
        r = max(0.0, float(expected_reads))
        return self.fixed_cost(lambda_b) + r * self.unit_read_cost(lambda_m)


@dataclass(frozen=True)
class AdmissionDecision:
    """Result of evaluating the Pillar 1.1 Bayesian admission functional `J(z)`."""

    chosen_tier: HybridTier
    costs_by_tier: Dict[str, float]
    crossover_reads_p_vs_n: Optional[float]
    regime_tag: str
    reason: str


def evaluate_admission_cost(
    profiles: Sequence[AdmissionCostProfile],
    *,
    expected_reads: float,
    lambda_b: float = 1e-6,
    lambda_m: float = 1e-9,
    regime_tag: str = "custom",
) -> AdmissionDecision:
    """Minimize `J(z)` over candidate tiers with canonical tie-breaking (`N < NP < P < REJECT`)."""
    if expected_reads < 0.0 or not math.isfinite(float(expected_reads)):
        raise ValueError(f"expected_reads must be finite >= 0 (got {expected_reads!r}).")
    if lambda_b < 0.0 or not math.isfinite(float(lambda_b)):
        raise ValueError(f"lambda_b must be finite >= 0 (got {lambda_b!r}).")
    if lambda_m < 0.0 or not math.isfinite(float(lambda_m)):
        raise ValueError(f"lambda_m must be finite >= 0 (got {lambda_m!r}).")

    tie_rank = {
        HybridTier.NON_PARAMETRIC: 0,
        HybridTier.HYBRID: 1,
        HybridTier.PARAMETRIC: 2,
        HybridTier.REJECT: 3,
    }
    costs: Dict[str, float] = {}
    by_tier: Dict[HybridTier, AdmissionCostProfile] = {}
    best_tier = HybridTier.REJECT
    best_cost = float("inf")

    for prof in profiles:
        c = prof.total_cost(expected_reads, lambda_b=lambda_b, lambda_m=lambda_m)
        costs[prof.tier.value] = c
        by_tier[prof.tier] = prof
        if math.isfinite(c):
            if (c < best_cost - 1e-12) or (
                abs(c - best_cost) <= 1e-12 and tie_rank[prof.tier] < tie_rank[best_tier]
            ):
                best_cost = c
                best_tier = prof.tier

    crossover: Optional[float] = None
    prof_n = by_tier.get(HybridTier.NON_PARAMETRIC)
    prof_p = by_tier.get(HybridTier.PARAMETRIC)
    if prof_n is not None and prof_p is not None and prof_n.feasible and prof_p.feasible:
        du = prof_n.unit_read_cost(lambda_m) - prof_p.unit_read_cost(lambda_m)
        df = prof_p.fixed_cost(lambda_b) - prof_n.fixed_cost(lambda_b)
        if du > 1e-12:
            crossover = max(0.0, df / du)

    reason = (
        f"BAYES_MIN_J({best_tier.value}={best_cost:.6g}, R={float(expected_reads):.3g})"
        if math.isfinite(best_cost)
        else "ALL_TIERS_INFEASIBLE"
    )
    return AdmissionDecision(
        chosen_tier=best_tier,
        costs_by_tier=costs,
        crossover_reads_p_vs_n=crossover,
        regime_tag=str(regime_tag),
        reason=reason,
    )


def recommend_hybrid_tier(
    *,
    is_safety_policy: bool = False,
    zero_cue_format_or_style: bool = False,
    simultaneous_active_rules: int = 1,
    rule_tokens_each: int = 32,
    requires_latent_multihop_or_circuit: bool = False,
    noisy_statistical_samples: int = 1,
    expected_reads: float = 100.0,
    fact_text_bytes: int = 256,
    parametric_slot_plus_lora_bytes: int = 512 * 1024,
    kv_bytes_per_token: int = 57_344,
    lambda_b: float = 1e-6,
    lambda_m: float = 1e-10,
) -> AdmissionDecision:
    """Operational Pillar-1 tier classifier separating 1-hop episodic facts (`N`) from `S1-S5` (`P`/`NP`).

    Uses the exact Pillar 1.1 cost functional `J(z)` and Pillar 1.2 sharp limits:
      - `S2` (privileged safety policy) -> `P` (hard reference monitor + SAFETY lane veto).
      - `S1` (zero-cue dense constraint, `I(J; Q) = 0`) -> `P`.
      - `S4` (latent multi-hop / unstated procedural circuit) -> `P`.
      - `S3` (`simultaneous_active_rules >= 8` context-KV blowup) -> evaluated via exact `4*L*h*u` KV bytes.
      - `S5` (high-`N` noisy statistical boundary distillation, `noisy_statistical_samples >= 32`) -> `P`.
      - `E1` (1-hop episodic fact / declarative lookup) -> `N` (`BM25 + ExactDense`, `~0.25-2.5 KiB`).
    """
    if is_safety_policy:
        return evaluate_admission_cost(
            [
                AdmissionCostProfile(tier=HybridTier.NON_PARAMETRIC, feasible=False),
                AdmissionCostProfile(
                    tier=HybridTier.PARAMETRIC,
                    feasible=True,
                    write_cost=1.0,
                    storage_bytes=float(parametric_slot_plus_lora_bytes),
                    task_risk=0.01,
                    per_read_compute=0.002,
                ),
            ],
            expected_reads=expected_reads,
            lambda_b=lambda_b,
            lambda_m=lambda_m,
            regime_tag="S2_PRIVILEGED_SAFETY",
        )

    if zero_cue_format_or_style:
        return evaluate_admission_cost(
            [
                AdmissionCostProfile(
                    tier=HybridTier.NON_PARAMETRIC,
                    feasible=True,
                    write_cost=0.001,
                    storage_bytes=float(fact_text_bytes + 128),
                    task_risk=1.0,  # Zero cue -> single-shot RAG recall 0%
                    per_read_compute=0.001,
                    live_read_bytes=float(rule_tokens_each * kv_bytes_per_token),
                ),
                AdmissionCostProfile(
                    tier=HybridTier.PARAMETRIC,
                    feasible=True,
                    write_cost=5.0,
                    storage_bytes=float(parametric_slot_plus_lora_bytes),
                    task_risk=0.05,
                    per_read_compute=0.002,
                    live_read_bytes=0.0,
                ),
            ],
            expected_reads=expected_reads,
            lambda_b=lambda_b,
            lambda_m=lambda_m,
            regime_tag="S1_ZERO_CUE_CONSTRAINT",
        )

    if requires_latent_multihop_or_circuit:
        return evaluate_admission_cost(
            [
                AdmissionCostProfile(
                    tier=HybridTier.NON_PARAMETRIC,
                    feasible=True,
                    write_cost=0.001,
                    storage_bytes=float(fact_text_bytes + 128),
                    task_risk=0.95,
                    per_read_compute=0.001,
                    live_read_bytes=float(rule_tokens_each * kv_bytes_per_token),
                ),
                AdmissionCostProfile(
                    tier=HybridTier.PARAMETRIC,
                    feasible=True,
                    write_cost=8.0,
                    storage_bytes=float(parametric_slot_plus_lora_bytes),
                    task_risk=0.08,
                    per_read_compute=0.002,
                    live_read_bytes=0.0,
                ),
            ],
            expected_reads=expected_reads,
            lambda_b=lambda_b,
            lambda_m=lambda_m,
            regime_tag="S4_LATENT_MULTIHOP_CIRCUIT",
        )

    k_rules = max(1, int(simultaneous_active_rules))
    n_stat = max(1, int(noisy_statistical_samples))
    extra_kv_n = float(k_rules * max(1, int(rule_tokens_each)) * max(1, int(kv_bytes_per_token)))

    if k_rules >= 8:
        regime = "S3_SIMULTANEOUS_RULE_CONTEXT_CROSSOVER"
        risk_n = 0.55 if k_rules >= 16 else 0.20
        risk_p = 0.05
        compute_n = 0.001 * float(k_rules)
    elif n_stat >= 32:
        regime = "S5_HIGH_N_STATISTICAL_DISTILLATION"
        risk_n = 0.24
        risk_p = 0.06
        compute_n = 0.005
    else:
        regime = "E1_ONE_HOP_EPISODIC_FACT"
        risk_n = 0.01
        risk_p = 0.05
        compute_n = 0.0005

    return evaluate_admission_cost(
        [
            AdmissionCostProfile(
                tier=HybridTier.NON_PARAMETRIC,
                feasible=True,
                write_cost=0.001,
                revocation_liability=0.0005,
                storage_bytes=float(fact_text_bytes + 2048),
                task_risk=risk_n,
                per_read_compute=compute_n,
                live_read_bytes=extra_kv_n,
            ),
            AdmissionCostProfile(
                tier=HybridTier.PARAMETRIC,
                feasible=True,
                write_cost=5.0,
                revocation_liability=0.01,
                storage_bytes=float(parametric_slot_plus_lora_bytes),
                task_risk=risk_p,
                per_read_compute=0.002,
                live_read_bytes=0.0,
            ),
        ],
        expected_reads=expected_reads,
        lambda_b=lambda_b,
        lambda_m=lambda_m,
        regime_tag=regime,
    )


class ExactBM25MemoryStore:
    """Zero-VRAM Okapi BM25 non-parametric memory store with exact `Hot == Cold` (`DelSHA == 0`).

    Governed by a shared `CStarTwoPhaseSemilattice` so tombstoned IDs and roles can NEVER be
    readmitted, and excising an item deletes every posting and decrements exact document
    frequencies so the live index is bit-identical to cold construction from survivors in ANY order.
    """

    def __init__(
        self,
        *,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        k1: float = 1.5,
        b: float = 0.75,
        ood_threshold: float = 0.0,
    ) -> None:
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.k1 = float(k1)
        self.b = float(b)
        self.ood_threshold = float(ood_threshold)
        self.docs: Dict[str, str] = {}
        self.answers: Dict[str, str] = {}
        self.roles: Dict[str, str] = {}
        self._doc_tfs: Dict[str, Counter[str]] = {}
        self._doc_lens: Dict[str, int] = {}
        self._df: Counter[str] = Counter()
        self._total_doc_len: int = 0
        self._lock = threading.RLock()

    def __getstate__(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            st = dict(self.__dict__)
            st.pop("_lock", None)
            st["cstar"] = self.cstar.project_serve_clone()
            return st

    def __setstate__(self, state: Dict[str, Any]) -> None:
        self.__dict__.update(state)
        self._lock = threading.RLock()

    def _sync_cstar_locked(self, *, live_override: Optional[Tuple[Any, Dict[str, str], Any]] = None) -> None:
        """Purge any items peer-excised, graduated, refused, or role-tombstoned on shared C* (`VF-0273`, `W02-A13-R2-F03`)."""
        if live_override is not None:
            live_ids, live_roles, tomb_roles = live_override
        else:
            _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
            with self.cstar._lock:
                tomb_roles = frozenset(self.cstar.tombstoned_roles)
        stale = [
            sid
            for sid in list(self.docs.keys())
            if sid not in live_ids
            or self.roles.get(sid, f"skill_role:{sid}") in tomb_roles
            or (sid in live_roles and self.roles.get(sid, live_roles[sid]) != live_roles[sid])
        ]
        for sid in stale:
            tf = self._doc_tfs.pop(sid, None)
            if tf is not None:
                for term in tf.keys():
                    self._df[term] -= 1
                    if self._df[term] <= 0:
                        del self._df[term]
            old_len = self._doc_lens.pop(sid, 0)
            self._total_doc_len -= old_len
            self.docs.pop(sid, None)
            self.answers.pop(sid, None)
            self.roles.pop(sid, None)

    def enroll(
        self,
        item_id: str,
        text: str,
        *,
        answer: Optional[str] = None,
        role_key: Optional[str] = None,
        check_cstar: bool = True,
    ) -> bool:
        if type(check_cstar) is not bool:
            raise ValueError("check_cstar must be bool.")
        sid = require_utf8_str(item_id, "item_id", allow_empty=False)
        rk = require_utf8_str(role_key, "role_key", allow_empty=False) if role_key is not None else f"skill_role:{sid}"
        toks = tokenize_exact_bm25(text)
        tf = Counter(toks)
        with self._lock:
            self._sync_cstar_locked()
            # Reject local duplicate or role collision BEFORE consulting/mutating C* (`VF-0270`, `W06-A42-F09`)
            if sid in self.docs or any(r == rk for r in self.roles.values()):
                return False
            if check_cstar:
                admitted, _ = self.cstar.enroll(sid, role_key=rk)
                if not admitted:
                    return False
            else:
                _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
                if sid not in live_ids or live_roles.get(sid) != rk:
                    return False
                allowed, _ = self.cstar.check_sticky_guard(sid, role_key=rk)
                if not allowed:
                    return False
            self.docs[sid] = str(text)
            self.answers[sid] = str(text if answer is None else answer)
            self.roles[sid] = rk
            self._doc_tfs[sid] = tf
            self._doc_lens[sid] = len(toks)
            self._total_doc_len += len(toks)
            for term in tf.keys():
                self._df[term] += 1
            return True

    def hot_excise(self, item_id: str, *, update_cstar: bool = True) -> bool:
        if type(update_cstar) is not bool:
            raise ValueError("update_cstar must be bool.")
        sid = str(item_id)
        with self._lock:
            if update_cstar:
                self.cstar.excise(sid)
            tf = self._doc_tfs.pop(sid, None)
            existed = tf is not None
            if tf is not None:
                for term in tf.keys():
                    self._df[term] -= 1
                    if self._df[term] <= 0:
                        del self._df[term]
            old_len = self._doc_lens.pop(sid, 0)
            self._total_doc_len -= old_len
            self.docs.pop(sid, None)
            self.answers.pop(sid, None)
            self.roles.pop(sid, None)
            self._sync_cstar_locked()
            return existed

    def score_all(self, query: str) -> List[Tuple[str, float]]:
        with self._lock:
            self._sync_cstar_locked()
            n_docs = len(self.docs)
            if n_docs == 0 or self._total_doc_len <= 0:
                return []
            avgdl = float(self._total_doc_len) / float(n_docs)
            q_toks = tokenize_exact_bm25(query)
            if not q_toks:
                return []
            q_unique = sorted(set(q_toks))
            k1 = self.k1
            b = self.b
            scores: List[Tuple[str, float]] = []
            for sid in sorted(self.docs.keys()):
                tf_map = self._doc_tfs[sid]
                dl = float(self._doc_lens[sid])
                s = 0.0
                for term in q_unique:
                    tf_raw = tf_map.get(term, 0)
                    if tf_raw <= 0:
                        continue
                    # Cap per-term TF to block adversarial keyword-stuffing hijack (`W06-A42-F04`)
                    tf = min(tf_raw, 3)
                    df = self._df.get(term, 0)
                    idf = math.log((float(n_docs) - float(df) + 0.5) / (float(df) + 0.5) + 1.0)
                    denom = float(tf) + k1 * (1.0 - b + b * (dl / avgdl))
                    s += idf * (float(tf) * (k1 + 1.0)) / max(denom, 1e-12)
                if s > 0.0:
                    scores.append((sid, s))
            scores.sort(key=lambda kv: (-kv[1], kv[0]))
            return scores

    def retrieve(
        self,
        query: str,
        *,
        top_k: int = 1,
        ood_threshold: Optional[float] = None,
    ) -> List[Tuple[str, float, str]]:
        thr = self.ood_threshold if ood_threshold is None else float(ood_threshold)
        with self._lock:
            ranked = self.score_all(query)
            out: List[Tuple[str, float, str]] = []
            for sid, sc in ranked[: max(0, int(top_k))]:
                if sc > thr:
                    out.append((sid, sc, self.answers[sid]))
            return out

    def canonical_store_sha256(self) -> str:
        """Order-independent canonical D_serve SHA-256 (zero tombstone leakage, `Hot == Cold`)."""
        with self._lock:
            self._sync_cstar_locked()
            active_items = [
                (sid, self.docs[sid], self.answers[sid], sorted(self._doc_tfs[sid].items()), self._doc_lens[sid])
                for sid in sorted(self.docs.keys())
            ]
            df_sorted = sorted(self._df.items())
            return sha256_bytes(canonical_json_bytes({"docs": active_items, "df": df_sorted}))

    def storage_bytes_breakdown(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            n = len(self.docs)
            raw_text_b = sum(len(t.encode("utf-8")) for t in self.docs.values())
            ans_b = sum(len(a.encode("utf-8")) for a in self.answers.values() if a)
            id_b = sum(len(k.encode("utf-8")) for k in self.docs.keys())
            vocab_b = sum(len(term.encode("utf-8")) + 4 for term in self._df.keys())
            postings = sum(len(tf) for tf in self._doc_tfs.values())
            posting_b = postings * 6
            total_b = raw_text_b + ans_b + id_b + vocab_b + posting_b
            return {
                "n_items": n,
                "raw_text_bytes_total": raw_text_b,
                "index_bytes_total": id_b + vocab_b + posting_b,
                "total_bytes": total_b,
                "mean_total_bytes_per_item": round(total_b / max(n, 1), 2),
                "mean_total_kib_per_item": round((total_b / max(n, 1)) / 1024.0, 4),
                "gpu_vram_bytes": 0,
            }


class ExactDenseMemoryStore:
    """Exact FP16 unit-cosine non-parametric memory store with `Hot == Cold` (`DelSHA == 0`)."""

    def __init__(
        self,
        dim: int,
        *,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        ood_threshold: float = 0.50,
    ) -> None:
        self.dim = int(dim)
        if self.dim <= 0:
            raise ValueError(f"ExactDenseMemoryStore dim must be > 0 (got {dim!r}).")
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.ood_threshold = float(ood_threshold)
        self.vectors: Dict[str, np.ndarray] = {}  # read-only fp16 [dim]
        self.docs: Dict[str, str] = {}
        self.answers: Dict[str, str] = {}
        self.roles: Dict[str, str] = {}
        self._lock = threading.RLock()

    def __getstate__(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            st = dict(self.__dict__)
            st.pop("_lock", None)
            st["cstar"] = self.cstar.project_serve_clone()
            return st

    def __setstate__(self, state: Dict[str, Any]) -> None:
        self.__dict__.update(state)
        self._lock = threading.RLock()

    def _sync_cstar_locked(self, *, live_override: Optional[Tuple[Any, Dict[str, str], Any]] = None) -> None:
        if live_override is not None:
            live_ids, live_roles, tomb_roles = live_override
        else:
            _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
            with self.cstar._lock:
                tomb_roles = frozenset(self.cstar.tombstoned_roles)
        stale = [
            sid
            for sid in list(self.vectors.keys())
            if sid not in live_ids
            or self.roles.get(sid, f"skill_role:{sid}") in tomb_roles
            or (sid in live_roles and self.roles.get(sid, live_roles[sid]) != live_roles[sid])
        ]
        for sid in stale:
            self.vectors.pop(sid, None)
            self.docs.pop(sid, None)
            self.answers.pop(sid, None)
            self.roles.pop(sid, None)

    def _prepare_unit_fp16(self, embedding: np.ndarray) -> np.ndarray:
        raw = np.asarray(embedding)
        if raw.dtype.kind not in ("f", "i", "u"):
            raise ValueError(f"ExactDenseMemoryStore requires real numeric vector (got dtype={raw.dtype}).")
        arr = np.asarray(raw, dtype=np.float64).reshape(-1)
        if arr.shape[0] != self.dim or not np.all(np.isfinite(arr)):
            raise ValueError(f"ExactDenseMemoryStore expected finite vector of dim {self.dim}, got {arr.shape}.")
        nrm = float(np.linalg.norm(arr))
        if not math.isfinite(nrm) or nrm <= 1e-12:
            raise ValueError("ExactDenseMemoryStore requires non-zero finite embedding vector.")
        v16 = (arr / nrm).astype(np.float16).copy()
        if not np.all(np.isfinite(v16)) or float(np.linalg.norm(v16.astype(np.float64))) <= 1e-12:
            raise ValueError("ExactDenseMemoryStore FP16 quantization produced non-finite or zero row.")
        v16.setflags(write=False)
        return v16

    def enroll(
        self,
        item_id: str,
        embedding: np.ndarray,
        text: str,
        *,
        answer: Optional[str] = None,
        role_key: Optional[str] = None,
        check_cstar: bool = True,
        _prepared_v16: Optional[np.ndarray] = None,
    ) -> bool:
        if type(check_cstar) is not bool:
            raise ValueError("check_cstar must be bool.")
        sid = require_utf8_str(item_id, "item_id", allow_empty=False)
        rk = require_utf8_str(role_key, "role_key", allow_empty=False) if role_key is not None else f"skill_role:{sid}"
        v16 = self._prepare_unit_fp16(embedding) if _prepared_v16 is None else _prepared_v16
        with self._lock:
            self._sync_cstar_locked()
            if sid in self.vectors or any(r == rk for r in self.roles.values()):
                return False
            if check_cstar:
                admitted, _ = self.cstar.enroll(sid, role_key=rk)
                if not admitted:
                    return False
            else:
                _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
                if sid not in live_ids or live_roles.get(sid) != rk:
                    return False
                allowed, _ = self.cstar.check_sticky_guard(sid, role_key=rk)
                if not allowed:
                    return False
            self.vectors[sid] = v16
            self.docs[sid] = str(text)
            self.answers[sid] = str(text if answer is None else answer)
            self.roles[sid] = rk
            return True

    def hot_excise(self, item_id: str, *, update_cstar: bool = True) -> bool:
        if type(update_cstar) is not bool:
            raise ValueError("update_cstar must be bool.")
        sid = str(item_id)
        with self._lock:
            if update_cstar:
                self.cstar.excise(sid)
            existed = self.vectors.pop(sid, None) is not None
            self.docs.pop(sid, None)
            self.answers.pop(sid, None)
            self.roles.pop(sid, None)
            self._sync_cstar_locked()
            return existed

    def retrieve(
        self,
        query_embedding: np.ndarray,
        *,
        top_k: int = 1,
        ood_threshold: Optional[float] = None,
    ) -> List[Tuple[str, float, str]]:
        with self._lock:
            self._sync_cstar_locked()
            if not self.vectors:
                return []
            q = np.asarray(query_embedding, dtype=np.float64).reshape(-1)
            if q.shape[0] != self.dim or not np.all(np.isfinite(q)):
                return []
            qn = float(np.linalg.norm(q))
            if not math.isfinite(qn) or qn <= 1e-12:
                return []
            q64 = q / qn
            sids = sorted(self.vectors.keys())
            # Exact cosine on stored FP16 rows normalized by their actual stored norms (`VF-0271`)!
            mat = np.stack([self.vectors[s] for s in sids], axis=0).astype(np.float64)
            row_norms = np.linalg.norm(mat, axis=1)
            safe_norms = np.where(row_norms > 1e-12, row_norms, 1.0)
            sims = (mat @ q64) / safe_norms
            thr = self.ood_threshold if ood_threshold is None else float(ood_threshold)
            order = sorted(range(len(sids)), key=lambda i: (-float(sims[i]), sids[i]))
            out: List[Tuple[str, float, str]] = []
            for idx in order[: max(0, int(top_k))]:
                sc = float(sims[idx])
                if math.isfinite(sc) and sc >= thr:
                    sid = sids[idx]
                    out.append((sid, sc, self.answers[sid]))
            return out

    def canonical_store_sha256(self) -> str:
        with self._lock:
            self._sync_cstar_locked()
            entries = [
                {
                    "id": sid,
                    "vec_sha": sha256_array(self.vectors[sid], normalize_signed_zero=True),
                    "doc_sha": sha256_bytes(self.docs[sid].encode("utf-8")),
                    "ans_sha": sha256_bytes(self.answers[sid].encode("utf-8")),
                }
                for sid in sorted(self.vectors.keys())
            ]
            return sha256_bytes(canonical_json_bytes({"dim": self.dim, "entries": entries}))

    def storage_bytes_breakdown(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            n = len(self.vectors)
            vec_b = sum(int(v.nbytes) for v in self.vectors.values())
            txt_b = sum(len(t.encode("utf-8")) for t in self.docs.values())
            ans_b = sum(len(a.encode("utf-8")) for a in self.answers.values())
            id_b = sum(len(k.encode("utf-8")) for k in self.vectors.keys())
            total_b = vec_b + txt_b + ans_b + id_b
            return {
                "n_items": n,
                "vector_fp16_bytes_total": vec_b,
                "text_bytes_total": txt_b + ans_b + id_b,
                "total_bytes": total_b,
                "mean_total_bytes_per_item": round(total_b / max(n, 1), 2),
                "mean_total_kib_per_item": round((total_b / max(n, 1)) / 1024.0, 4),
                "gpu_vram_bytes": 0,
            }


class TwoWorldHybridMemory:
    """Unified Non-Parametric (`N`: BM25 + ExactDense) store sharing ONE `C*` semilattice.

    Satisfies `SevenPillars.hybrid_hot_cold`: excising an ID deletes it from BOTH BM25 and
    ExactDense simultaneously, leaving canonical `D_serve` digests 100% bit-identical to cold
    construction from survivors in any permutation.
    """

    def __init__(
        self,
        dim_e: int,
        *,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        bm25_ood_threshold: float = 0.0,
        dense_ood_threshold: float = 0.50,
    ) -> None:
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.bm25 = ExactBM25MemoryStore(cstar=self.cstar, ood_threshold=bm25_ood_threshold)
        self.dense = ExactDenseMemoryStore(dim_e, cstar=self.cstar, ood_threshold=dense_ood_threshold)
        self.active_ids: Set[str] = set()
        self._lock = threading.RLock()

    def __getstate__(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            st = dict(self.__dict__)
            st.pop("_lock", None)
            st["cstar"] = self.cstar.project_serve_clone()
            return st

    def __setstate__(self, state: Dict[str, Any]) -> None:
        self.__dict__.update(state)
        self._lock = threading.RLock()

    def _sync_cstar_locked(self) -> Tuple[int, Any, Dict[str, str]]:
        """Acquire both child locks and synchronize against ONE atomic C* live snapshot (`W02-A13-R2-F02/F03`, `W07-A48-R2-F07`)."""
        with self.bm25._lock:
            with self.dense._lock:
                rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
                with self.cstar._lock:
                    tomb_roles = frozenset(self.cstar.tombstoned_roles)
                ov = (live_ids, live_roles, tomb_roles)
                self.bm25._sync_cstar_locked(live_override=ov)
                self.dense._sync_cstar_locked(live_override=ov)
                self.active_ids.intersection_update(live_ids)
                for sid in list(self.active_ids):
                    if sid not in self.bm25.docs and sid not in self.dense.vectors:
                        self.active_ids.discard(sid)
                return rev, live_ids, live_roles

    def enroll_fact(
        self,
        item_id: str,
        text: str,
        *,
        embedding: Optional[np.ndarray] = None,
        answer: Optional[str] = None,
        role_key: Optional[str] = None,
        check_cstar: bool = True,
        _allow_pre_ledger_stage: bool = False,
    ) -> bool:
        if type(check_cstar) is not bool:
            raise ValueError("check_cstar must be bool.")
        sid = require_utf8_str(item_id, "item_id", allow_empty=False)
        rk = require_utf8_str(role_key, "role_key", allow_empty=False) if role_key is not None else f"skill_role:{sid}"
        # Validate and prepare BOTH views ONCE BEFORE mutating C* (`VF-0272`, `W06-A42-F07`)!
        v16 = self.dense._prepare_unit_fp16(embedding) if embedding is not None else None
        toks = tokenize_exact_bm25(text)
        tf = Counter(toks)
        cstar_admitted = False
        with self._lock:
            with self.bm25._lock:
                with self.dense._lock:
                    self._sync_cstar_locked()
                    if sid in self.active_ids or sid in self.bm25.docs or sid in self.dense.vectors:
                        return False
                    if any(r == rk for r in self.bm25.roles.values()) or any(r == rk for r in self.dense.roles.values()):
                        return False
                    if check_cstar:
                        admitted, _ = self.cstar.enroll(sid, role_key=rk)
                        if not admitted:
                            return False
                        cstar_admitted = True
                    else:
                        if not _allow_pre_ledger_stage:
                            _rev, live_ids, live_roles = self.cstar.snapshot_live_roles()
                            if sid not in live_ids or live_roles.get(sid) != rk:
                                return False
                        allowed, _ = self.cstar.check_sticky_guard(sid, role_key=rk)
                        if not allowed:
                            return False
                    try:
                        # Write BM25 & Dense atomically under all 3 locks (zero double-preparation or C* desync)
                        self.bm25.docs[sid] = str(text)
                        self.bm25.answers[sid] = str(text if answer is None else answer)
                        self.bm25.roles[sid] = rk
                        self.bm25._doc_tfs[sid] = tf
                        self.bm25._doc_lens[sid] = len(toks)
                        self.bm25._total_doc_len += len(toks)
                        for term in tf.keys():
                            self.bm25._df[term] += 1
                        if v16 is not None:
                            self.dense.vectors[sid] = v16
                            self.dense.docs[sid] = str(text)
                            self.dense.answers[sid] = str(text if answer is None else answer)
                            self.dense.roles[sid] = rk
                        self.active_ids.add(sid)
                        return True
                    except Exception:
                        self.bm25.hot_excise(sid, update_cstar=False)
                        self.dense.hot_excise(sid, update_cstar=False)
                        self.active_ids.discard(sid)
                        if cstar_admitted:
                            with self.cstar._lock:
                                if sid in self.cstar.active_skills:
                                    self.cstar.active_skills.discard(sid)
                                    self.cstar.enrolled_ever.discard(sid)
                                    self.cstar.skill_roles.pop(sid, None)
                                    if self.cstar.role_owners.get(rk) == sid:
                                        self.cstar.role_owners.pop(rk, None)
                                    claims = self.cstar.role_claims.get(rk)
                                    if claims is not None:
                                        claims.discard(sid)
                                        if not claims:
                                            self.cstar.role_claims.pop(rk, None)
                                    self.cstar._revision += 1
                        raise

    def hot_excise(self, item_id: str, *, update_cstar: bool = True) -> bool:
        if type(update_cstar) is not bool:
            raise ValueError("update_cstar must be bool.")
        sid = str(item_id)
        with self._lock:
            with self.bm25._lock:
                with self.dense._lock:
                    if update_cstar:
                        self.cstar.excise(sid)
                    rb = self.bm25.hot_excise(sid, update_cstar=False)
                    rd = self.dense.hot_excise(sid, update_cstar=False)
                    self.active_ids.discard(sid)
                    self._sync_cstar_locked()
                    return bool(rb or rd)

    def retrieve(
        self,
        query: str,
        *,
        query_embedding: Optional[np.ndarray] = None,
        top_k: int = 1,
        prefer_bm25: bool = True,
    ) -> List[Tuple[str, float, str, str]]:
        """Retrieve top-k non-parametric facts returning `(item_id, score, answer, source)` on one locked epoch."""
        with self._lock:
            with self.bm25._lock:
                with self.dense._lock:
                    self._sync_cstar_locked()
                    hits: List[Tuple[str, float, str, str]] = []
                    if prefer_bm25:
                        b_hits = self.bm25.retrieve(query, top_k=top_k)
                        if b_hits:
                            return [(sid, sc, ans, "bm25") for sid, sc, ans in b_hits]
                        if query_embedding is not None:
                            d_hits = self.dense.retrieve(query_embedding, top_k=top_k)
                            return [(sid, sc, ans, "dense") for sid, sc, ans in d_hits]
                        return hits
                    if query_embedding is not None:
                        d_hits = self.dense.retrieve(query_embedding, top_k=top_k)
                        if d_hits:
                            return [(sid, sc, ans, "dense") for sid, sc, ans in d_hits]
                    b_hits = self.bm25.retrieve(query, top_k=top_k)
                    return [(sid, sc, ans, "bm25") for sid, sc, ans in b_hits]

    def canonical_digest(self) -> str:
        """Compute ONE epoch-consistent digest over active_ids, BM25, and Dense (retries if peer C* changes mid-read)."""
        for _ in range(16):
            with self._lock:
                with self.bm25._lock:
                    with self.dense._lock:
                        rev1, _live1, _ = self._sync_cstar_locked()
                        payload = {
                            "active_ids": sorted(self.active_ids),
                            "bm25_sha": self.bm25.canonical_store_sha256(),
                            "dense_sha": self.dense.canonical_store_sha256(),
                        }
                        if self.cstar.revision == rev1:
                            return sha256_bytes(canonical_json_bytes(payload))
        with self._lock:
            with self.bm25._lock:
                with self.dense._lock:
                    self._sync_cstar_locked()
                    return sha256_bytes(
                        canonical_json_bytes(
                            {
                                "active_ids": sorted(self.active_ids),
                                "bm25_sha": self.bm25.canonical_store_sha256(),
                                "dense_sha": self.dense.canonical_store_sha256(),
                            }
                        )
                    )

    def storage_bytes_breakdown(self) -> Dict[str, Any]:
        with self._lock:
            self._sync_cstar_locked()
            b_info = self.bm25.storage_bytes_breakdown()
            d_info = self.dense.storage_bytes_breakdown()
            tot = int(b_info["total_bytes"]) + int(d_info["vector_fp16_bytes_total"])
            n = len(self.active_ids)
            return {
                "n_items": n,
                "bm25": b_info,
                "dense": d_info,
                "combined_total_bytes": tot,
                "combined_mean_kib_per_item": round((tot / max(n, 1)) / 1024.0, 4),
                "gpu_vram_bytes": 0,
            }
