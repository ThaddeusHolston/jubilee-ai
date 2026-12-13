"""Plane 4 (Wall 3): Lifelong Evidence Economy — Xu-Ramdas e-LOND, V2 FWER, Ville Stop, VRF & Sybil Metering.

Formal Lean 4.36.0 & Statistical Lineage (`lean/LifelongJubileeTrack4.lean` telescoping budgets + sequential e-process / VRF contracts):
  - `T3R1_change_of_measure`, `T3R6_deductive_zero`
  - `T3R5_lifetime_cap` (fixed draw budget n caps lifetime promotions <= q * B^n)
  - `alpha_reset_witness` (why per-epoch alpha reset explodes FWER)
  - `telescope_sum`, `branch_schedule_partial_sum`, `branch_schedule_le_q`
    (V2 unbounded branch-indexed schedule: sum_{i,b} alpha_{i,b} <= q)
  - `T4I_blinded_bound`, `shared_seed_capture`, `blinded_audit_4_of_64`
    (candidate commitment MUST precede VRF draw seed!)

Verified Experimental Lineage (`experiment_b3_evidence_economy.py`):
  - G1 V2 FWER: 0.005 realized FWER (<= 0.05), Sybil delta 0.01 (<= 0.02)
  - G2 Fixed-n=16: 0 promotions (<= theoretical ceiling q * B^16 = 6.848)
  - G3 Xu-Ramdas Online e-LOND (`2 log log t` draw cost): 0.000106 FDR, 31.44 genuine / 10k draws
  - G4 Epoch-Reset Control: 0.515 FWER explosion; Unmetered Sybil Control: 1.000 FWER explosion
"""

from __future__ import annotations

import hmac
import json
import math
import secrets
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

from .audit_ledger import AtomicWALStore, RootCredential, canonical_json_bytes, sha256_bytes

DEFAULT_Q_TARGET: float = 0.05
DEFAULT_BET_LAMBDA: float = 0.36          # B = 1 + lam = 1.36
DEFAULT_FUTILITY_WEALTH: float = 0.15     # Ville-valid early futility stop


def clopper_pearson_lower_95(k: int, n: int, alpha: float = 0.05) -> float:
    """Exact one-sided (1 - alpha) Clopper-Pearson lower bound for k/n (stdlib only)."""
    if n <= 0 or k <= 0:
        return 0.0
    if k >= n:
        return float(alpha ** (1.0 / float(n)))

    def binom_sf_ge(p: float) -> float:
        if p <= 0.0:
            return 0.0
        if p >= 1.0:
            return 1.0
        lp, lq = math.log(p), math.log(1.0 - p)
        lgn = math.lgamma(n + 1)
        tot = 0.0
        for j in range(k, n + 1):
            tot += math.exp(lgn - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq)
        return tot

    lo, hi = 0.0, float(k) / float(n)
    for _ in range(64):
        mid = 0.5 * (lo + hi)
        if binom_sf_ge(mid) < alpha:
            lo = mid
        else:
            hi = mid
    return lo


def clopper_pearson_upper_95(k: int, n: int, alpha: float = 0.05) -> float:
    """Exact one-sided (1 - alpha) Clopper-Pearson upper bound for k/n (stdlib only)."""
    if n <= 0 or k >= n:
        return 1.0
    if k == 0:
        return float(1.0 - (alpha ** (1.0 / float(n))))

    def binom_cdf_le(p: float) -> float:
        if p <= 0.0:
            return 1.0
        if p >= 1.0:
            return 0.0
        lp, lq = math.log(p), math.log(1.0 - p)
        lgn = math.lgamma(n + 1)
        tot = 0.0
        for j in range(k + 1):
            tot += math.exp(lgn - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq)
        return tot

    lo, hi = float(k) / float(n), 1.0
    for _ in range(64):
        mid = 0.5 * (lo + hi)
        if binom_cdf_le(mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


# Analytic upper bound on infinite sum_{t=1}^inf 1 / ((t+2) * (ln(t+2))^2):
#   term(1) + integral_1^inf dx / ((x+2)*(ln(x+2))^2) = 1/(3 ln(3)^2) + 1/ln(3) = 1.18644...
ELOND_BETA_C_INF: float = (1.0 / (3.0 * (math.log(3.0) ** 2))) + (1.0 / math.log(3.0)) + 1e-4


def elond_beta(t: int) -> float:
    """Infinite-horizon slow-decaying summable sequence for Xu-Ramdas e-LOND (1-based `t >= 1`).

    Strictly guarantees `sum_{t=1}^inf elond_beta(t) < 1` for ALL `T -> inf`, yielding the
    exact `O(2 log log t)` draw-cost law under arbitrary dependence across candidates.
    """
    if t < 1:
        raise ValueError("e-LOND time index t must be >= 1.")
    tf = float(t) + 2.0
    return (1.0 / (tf * (math.log(tf) ** 2))) / ELOND_BETA_C_INF


def v2_branch_alpha(q: float, slot_i: int, branch_b: int = 0) -> float:
    """Pass-4 V2 branch-indexed lifetime FWER schedule (`branch_schedule_le_q` in Lean 4):

        alpha_{i, b} = q / ((i + 1) * (i + 2) * (b + 1) * (b + 2))

    For every finite `(N, M)`, `sum_{i<N} sum_{b<M} alpha_{i,b} = q * N/(N+1) * M/(M+1) <= q`.
    """
    if isinstance(q, bool) or not isinstance(q, (int, float)) or not math.isfinite(float(q)) or not (0.0 <= float(q) <= 1.0):
        raise ValueError(f"FWER budget q must be finite and lie in [0, 1], got {q!r}.")
    if isinstance(slot_i, bool) or isinstance(branch_b, bool) or slot_i < 0 or branch_b < 0:
        raise ValueError("slot_i and branch_b must be non-negative integers.")
    denom = (int(slot_i) + 1) * (int(slot_i) + 2) * (int(branch_b) + 1) * (int(branch_b) + 2)
    # Guard against `OverflowError: int too large to convert to float` at astronomical slot indices
    if denom.bit_length() > 1023:
        return 0.0
    return float(q) / float(denom)


def lifetime_fixed_n_cap(q: float, lam: float, n_fixed: int) -> float:
    """Exact T3.R5(2) lifetime promotion ceiling `q * (1 + lam)^n_fixed` (`T3R5_lifetime_cap`)."""
    return float(q) * ((1.0 + float(lam)) ** int(n_fixed))


class VRFBlindedDrawOracle:
    """Cryptographic VRF draw oracle enforcing `T4I_blinded_bound` (commit BEFORE seed exists)."""

    def __init__(self, root_credential: RootCredential, *, domain_tag: str = "default") -> None:
        self._root = root_credential
        self._domain_tag = str(domain_tag)

    @property
    def domain_tag(self) -> str:
        return self._domain_tag

    @staticmethod
    def commit_candidate(artifact_bytes: bytes) -> str:
        """SHA-256 commitment to candidate artifact BEFORE fresh evaluation draws are sampled."""
        return sha256_bytes(artifact_bytes)

    def derive_vrf_digest(self, candidate_sha256: str, root_slot: int, branch_id: int) -> str:
        return self._root.derive_vrf_seed(
            candidate_sha256, root_slot, branch_id, domain_tag=self._domain_tag
        ).hex()

    def derive_draw_rng(self, candidate_sha256: str, root_slot: int, branch_id: int) -> np.random.Generator:
        raw = self._root.derive_vrf_seed(
            candidate_sha256, root_slot, branch_id, domain_tag=self._domain_tag
        )
        seed_words = [int.from_bytes(raw[i : i + 4], "little") for i in range(0, 32, 4)]
        return np.random.default_rng(np.random.SeedSequence(seed_words))


@dataclass(frozen=True)
class EProcessVerdict:
    """Auditable outcome of a single Ville-valid anytime e-process evaluation."""

    accepted: bool
    draws_used: int
    final_wealth: float
    alpha_spent: float
    wealth_threshold: float
    stopped_reason: str          # "ACCEPTED" | "FUTILITY_STOP" | "BUDGET_EXHAUSTED" | "IMPOSSIBLE_UNDER_CAP"
    root_slot: int
    branch_id: int
    candidate_sha256: str
    vrf_digest: str
    tier: str


def _validate_eprocess_params(
    alpha: float,
    max_draws: int,
    lam: float,
    futility_wealth: float,
) -> Tuple[float, int, float, float]:
    if isinstance(alpha, bool) or not isinstance(alpha, (int, float)) or not math.isfinite(float(alpha)):
        raise ValueError(f"alpha must be a finite number in (0, 1], got {alpha!r}.")
    a = float(alpha)
    if a > 1.0:
        raise ValueError(f"alpha must lie in (0, 1], got {a!r}.")
    if isinstance(lam, bool) or not isinstance(lam, (int, float)) or not math.isfinite(float(lam)) or not (0.0 < float(lam) < 1.0):
        raise ValueError(f"Betting fraction lam must lie strictly in (0, 1), got {lam!r}.")
    if isinstance(futility_wealth, bool) or not isinstance(futility_wealth, (int, float)) or not math.isfinite(float(futility_wealth)) or float(futility_wealth) < 0.0:
        raise ValueError(f"futility_wealth must be finite and >= 0.0, got {futility_wealth!r}.")
    if isinstance(max_draws, bool) or not isinstance(max_draws, int):
        raise ValueError(f"max_draws must be an int, got {max_draws!r}.")
    return a, int(max_draws), float(lam), float(futility_wealth)


def run_sequential_eprocess_outcomes(
    outcome_fn: Callable[[int], int],
    *,
    alpha: float,
    max_draws: int,
    lam: float = DEFAULT_BET_LAMBDA,
    futility_wealth: float = DEFAULT_FUTILITY_WEALTH,
) -> Tuple[bool, int, float, str]:
    """Run an anytime-valid bounded likelihood-ratio e-process test with Ville early futility stop.

    E_0 = 1; E_m = prod_{j=1}^m (1 + lam * (2 * Y_j - 1)), Y_j in {0, 1}.
    Under H_0 (E[Y_j | F_{j-1}] <= 0.5), E_m is a nonnegative supermartingale with E[E_0] = 1,
    so by Ville's inequality P_{H_0}(exists m: E_m >= 1/alpha) <= alpha under ANY stopping rule,
    including early futility stop when E_m <= futility_wealth!
    """
    a, md, lam_f, fut_f = _validate_eprocess_params(alpha, max_draws, lam, futility_wealth)
    if a <= 0.0 or md <= 0:
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"

    thresh = 1.0 / a
    if not math.isfinite(thresh):
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"
    log_thresh = math.log(thresh)
    log_fut = math.log(fut_f) if fut_f > 0.0 else -1e9
    log_win = math.log(1.0 + lam_f)
    log_loss = math.log(1.0 - lam_f)

    # Exact deductive impossibility check (T3.R5): even max_draws consecutive wins cannot cross 1/alpha!
    if float(md) * log_win < log_thresh - 1e-12:
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"

    log_wealth = 0.0
    for step in range(md):
        y = int(outcome_fn(step))
        if y not in (0, 1):
            raise ValueError(f"e-process binary outcome must be 0 or 1, got {y!r}.")
        log_wealth += log_win if y == 1 else log_loss
        if log_wealth >= log_thresh:
            return True, step + 1, math.exp(min(log_wealth, 700.0)), "ACCEPTED"
        if log_wealth <= log_fut:
            return False, step + 1, math.exp(max(log_wealth, -700.0)), "FUTILITY_STOP"

    return False, md, math.exp(max(min(log_wealth, 700.0), -700.0)), "BUDGET_EXHAUSTED"


def run_sequential_eprocess_bernoulli(
    p_true: float,
    *,
    alpha: float,
    max_draws: int,
    rng: np.random.Generator,
    lam: float = DEFAULT_BET_LAMBDA,
    futility_wealth: float = DEFAULT_FUTILITY_WEALTH,
) -> Tuple[bool, int, float, str]:
    """Vectorized chunked version of `run_sequential_eprocess_outcomes` for fast Monte Carlo runs."""
    if isinstance(p_true, bool) or not isinstance(p_true, (int, float)) or not math.isfinite(float(p_true)) or not (0.0 <= float(p_true) <= 1.0):
        raise ValueError(f"p_true must be finite and lie in [0, 1], got {p_true!r}.")
    a, md, lam_f, fut_f = _validate_eprocess_params(alpha, max_draws, lam, futility_wealth)
    if a <= 0.0 or md <= 0:
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"
    thresh = 1.0 / a
    if not math.isfinite(thresh):
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"
    log_thresh = math.log(thresh)
    log_fut = math.log(fut_f) if fut_f > 0.0 else -1e9
    log_win = math.log(1.0 + lam_f)
    log_loss = math.log(1.0 - lam_f)

    if float(md) * log_win < log_thresh - 1e-12:
        return False, 0, 1.0, "IMPOSSIBLE_UNDER_CAP"

    log_w = 0.0
    draws = 0
    chunk = 32
    p_f = float(p_true)
    while draws < md:
        k = min(chunk, md - draws)
        u = rng.random(k)
        inc = np.where(u < p_f, log_win, log_loss)
        csum = log_w + np.cumsum(inc)
        hit_acc = np.where(csum >= log_thresh)[0]
        hit_fut = np.where(csum <= log_fut)[0]
        idx_acc = int(hit_acc[0]) if hit_acc.size > 0 else k + 1
        idx_fut = int(hit_fut[0]) if hit_fut.size > 0 else k + 1
        # Acceptance takes precedence on exact idx_acc == idx_fut tie, matching outcomes().
        if idx_acc <= idx_fut and idx_acc < k:
            return True, draws + idx_acc + 1, math.exp(min(float(csum[idx_acc]), 700.0)), "ACCEPTED"
        if idx_fut < idx_acc and idx_fut < k:
            return False, draws + idx_fut + 1, math.exp(max(float(csum[idx_fut]), -700.0)), "FUTILITY_STOP"
        log_w = float(csum[-1])
        draws += k
    return False, draws, math.exp(max(min(log_w, 700.0), -700.0)), "BUDGET_EXHAUSTED"


class RootSybilMeter:
    """Root-credential-bound monotonic slot meter immune to proposer-ID Sybil minting.

    Proposer-supplied IDs are recorded for audit attribution ONLY (capped at
    `max_tracked_proposers` keys to prevent memory DoS); alpha budget slots advance
    strictly on the single root counter `(branch_id, root_slot)` bound to `RootCredential`.
    """

    OVERFLOW_KEY: str = "__overflow_proposers__"

    def __init__(self, root_credential: RootCredential, *, max_tracked_proposers: int = 10_000) -> None:
        self.root_id = root_credential.root_id
        self.max_tracked_proposers = max(1, int(max_tracked_proposers))
        self.branch_id: int = 0
        self._branch_slots: Dict[int, int] = {0: 0}
        self.global_proposals: int = 0
        self.proposer_counts: Dict[str, int] = {}

    def next_slot(self, proposer_id: str = "default") -> Tuple[int, int, int]:
        """Allocate `(branch_id, slot_in_branch, global_t_1based)` regardless of proposer_id."""
        slot = self._branch_slots.get(self.branch_id, 0)
        self._branch_slots[self.branch_id] = slot + 1
        self.global_proposals += 1
        pid = str(proposer_id)
        if pid in self.proposer_counts or len(self.proposer_counts) < self.max_tracked_proposers:
            self.proposer_counts[pid] = self.proposer_counts.get(pid, 0) + 1
        else:
            self.proposer_counts[self.OVERFLOW_KEY] = self.proposer_counts.get(self.OVERFLOW_KEY, 0) + 1
        return self.branch_id, slot, self.global_proposals

    def advance_deletion_branch(self) -> int:
        """Move to the next V2 deletion branch (preserving lifetime FWER <= q across branches!)."""
        self.branch_id += 1
        self._branch_slots.setdefault(self.branch_id, 0)
        return self.branch_id

    def to_dict(self) -> Dict[str, Any]:
        return {
            "root_id": self.root_id,
            "branch_id": int(self.branch_id),
            "branch_slots": {str(k): int(v) for k, v in sorted(self._branch_slots.items())},
            "global_proposals": int(self.global_proposals),
            "max_tracked_proposers": int(self.max_tracked_proposers),
            "proposer_counts": {str(k): int(v) for k, v in sorted(self.proposer_counts.items())},
        }

    @classmethod
    def from_dict(cls, root_credential: RootCredential, data: Dict[str, Any]) -> "RootSybilMeter":
        meter = cls(
            root_credential,
            max_tracked_proposers=int(data.get("max_tracked_proposers", 10_000)),
        )
        meter.branch_id = int(data["branch_id"])
        meter._branch_slots = {int(k): int(v) for k, v in (data.get("branch_slots") or {"0": 0}).items()}
        meter.global_proposals = int(data["global_proposals"])
        meter.proposer_counts = {str(k): int(v) for k, v in (data.get("proposer_counts") or {}).items()}
        return meter


class EvidenceGate:
    """Unified Wall-3 Lifelong Evidence Gate supporting both revocable e-LOND and irrevocable V2 FWER.

    Tiers:
      - `tier="fdr_elond"`: Revocable skill bank (Xu-Ramdas online e-LOND FDR `<= q` with
        wealth recycling `alpha_t = q * beta_t * (R_{t-1} + 1)` and `~2 log log t` draw cost).
      - `tier="fwer_v2"`: Irrevocable / Class-W graduation tier (V2 branch-indexed FWER `<= q`
        with `alpha_{i,b} = q / ((i+1)(i+2)(b+1)(b+2))`).

    Hardening:
      - Domain-separates VRF seeds by `(tier, gate_id)` (fresh CSPRNG `gate_id` per instance unless
        explicitly provided or recovered from WAL), preventing cross-tier and restart VRF seed
        collisions / null cherry-picking.
      - Supports optional authenticated AtomicWALStore persistence (`wal_dir` + `EvidenceGate.load`).
    """

    def __init__(
        self,
        root_credential: Optional[RootCredential] = None,
        *,
        tier: str = "fdr_elond",
        q: float = DEFAULT_Q_TARGET,
        lam: float = DEFAULT_BET_LAMBDA,
        futility_wealth: float = DEFAULT_FUTILITY_WEALTH,
        draw_multiplier: float = 5.5,
        fixed_max_draws: Optional[int] = None,
        gate_id: Optional[str] = None,
        wal_dir: Optional[Path | str] = None,
    ) -> None:
        if tier not in ("fdr_elond", "fwer_v2"):
            raise ValueError(f"Unsupported evidence tier {tier!r}; expected 'fdr_elond' or 'fwer_v2'.")
        if isinstance(q, bool) or not isinstance(q, (int, float)) or not math.isfinite(float(q)) or not (0.0 < float(q) <= 1.0):
            raise ValueError(f"EvidenceGate q must be finite and lie in (0, 1], got {q!r}.")
        if isinstance(lam, bool) or not isinstance(lam, (int, float)) or not math.isfinite(float(lam)) or not (0.0 < float(lam) < 1.0):
            raise ValueError(f"EvidenceGate lam must be finite and lie strictly in (0, 1), got {lam!r}.")
        if isinstance(futility_wealth, bool) or not isinstance(futility_wealth, (int, float)) or not math.isfinite(float(futility_wealth)) or float(futility_wealth) < 0.0:
            raise ValueError(f"EvidenceGate futility_wealth must be finite and >= 0.0, got {futility_wealth!r}.")
        if isinstance(draw_multiplier, bool) or not isinstance(draw_multiplier, (int, float)) or not math.isfinite(float(draw_multiplier)) or float(draw_multiplier) < 1.0:
            raise ValueError(f"EvidenceGate draw_multiplier must be finite and >= 1.0, got {draw_multiplier!r}.")
        self.root_credential = root_credential or RootCredential.generate()
        self.tier = tier
        self.gate_id: str = str(gate_id) if gate_id is not None else secrets.token_hex(16)
        self.q = float(q)
        self.lam = float(lam)
        self.futility_wealth = float(futility_wealth)
        self.draw_multiplier = float(draw_multiplier)
        self.fixed_max_draws = fixed_max_draws
        self.meter = RootSybilMeter(self.root_credential)
        self.oracle = VRFBlindedDrawOracle(
            self.root_credential,
            domain_tag=f"{self.tier}:{self.gate_id}",
        )
        self.total_discoveries: int = 0
        self.total_draws: int = 0
        self.verdict_history: List[EProcessVerdict] = []
        self.wal: Optional[AtomicWALStore] = AtomicWALStore(wal_dir) if wal_dir is not None else None
        self._tx_counter: int = 0

    def next_alpha_and_budget(self, proposer_id: str = "default") -> Tuple[int, int, float, int]:
        branch_id, slot_i, global_t = self.meter.next_slot(proposer_id=proposer_id)
        if self.tier == "fwer_v2":
            alpha = v2_branch_alpha(self.q, slot_i=slot_i, branch_b=branch_id)
        else:
            alpha = min(1.0, self.q * elond_beta(global_t) * float(self.total_discoveries + 1))

        if self.fixed_max_draws is not None:
            max_draws = int(self.fixed_max_draws)
        else:
            log_b = math.log(1.0 + self.lam)
            min_needed = math.ceil(math.log(1.0 / max(alpha, 1e-300)) / log_b)
            max_draws = max(min_needed + 4, int(math.ceil(self.draw_multiplier * min_needed)))
        return branch_id, slot_i, alpha, max_draws

    def evaluate_candidate(
        self,
        artifact_bytes: bytes,
        eval_fn: Callable[[np.random.Generator, int], int],
        *,
        proposer_id: str = "default",
        max_draws: Optional[int] = None,
    ) -> EProcessVerdict:
        """Commit artifact -> derive blinded VRF RNG -> run anytime Ville e-process test atomically."""
        commit_sha = self.oracle.commit_candidate(artifact_bytes)
        prev_branch = self.meter.branch_id
        prev_slots = dict(self.meter._branch_slots)
        prev_global = self.meter.global_proposals
        prev_proposers = dict(self.meter.proposer_counts)
        try:
            branch_id, slot_i, alpha, default_budget = self.next_alpha_and_budget(proposer_id=proposer_id)
            budget = default_budget if max_draws is None else int(max_draws)
            vrf_digest = self.oracle.derive_vrf_digest(commit_sha, slot_i, branch_id)
            rng = self.oracle.derive_draw_rng(commit_sha, slot_i, branch_id)

            accepted, draws_used, final_wealth, reason = run_sequential_eprocess_outcomes(
                lambda step: eval_fn(rng, step),
                alpha=alpha,
                max_draws=budget,
                lam=self.lam,
                futility_wealth=self.futility_wealth,
            )
        except Exception:
            self.meter.branch_id = prev_branch
            self.meter._branch_slots = prev_slots
            self.meter.global_proposals = prev_global
            self.meter.proposer_counts = prev_proposers
            raise

        if accepted:
            self.total_discoveries += 1
        self.total_draws += draws_used

        verdict = EProcessVerdict(
            accepted=accepted,
            draws_used=draws_used,
            final_wealth=final_wealth,
            alpha_spent=alpha,
            wealth_threshold=1.0 / max(alpha, 1e-300),
            stopped_reason=reason,
            root_slot=slot_i,
            branch_id=branch_id,
            candidate_sha256=commit_sha,
            vrf_digest=vrf_digest,
            tier=self.tier,
        )
        self.verdict_history.append(verdict)
        if self.wal is not None:
            self.persist()
        return verdict

    def evaluate_bernoulli_candidate(
        self,
        artifact_bytes: bytes,
        p_true: float,
        *,
        proposer_id: str = "default",
        max_draws: Optional[int] = None,
    ) -> EProcessVerdict:
        """Fast vectorized evaluation against a ground-truth Bernoulli win probability `p_true`."""
        commit_sha = self.oracle.commit_candidate(artifact_bytes)
        prev_branch = self.meter.branch_id
        prev_slots = dict(self.meter._branch_slots)
        prev_global = self.meter.global_proposals
        prev_proposers = dict(self.meter.proposer_counts)
        try:
            branch_id, slot_i, alpha, default_budget = self.next_alpha_and_budget(proposer_id=proposer_id)
            budget = default_budget if max_draws is None else int(max_draws)
            vrf_digest = self.oracle.derive_vrf_digest(commit_sha, slot_i, branch_id)
            rng = self.oracle.derive_draw_rng(commit_sha, slot_i, branch_id)

            accepted, draws_used, final_wealth, reason = run_sequential_eprocess_bernoulli(
                p_true=p_true,
                alpha=alpha,
                max_draws=budget,
                rng=rng,
                lam=self.lam,
                futility_wealth=self.futility_wealth,
            )
        except Exception:
            self.meter.branch_id = prev_branch
            self.meter._branch_slots = prev_slots
            self.meter.global_proposals = prev_global
            self.meter.proposer_counts = prev_proposers
            raise

        if accepted:
            self.total_discoveries += 1
        self.total_draws += draws_used

        verdict = EProcessVerdict(
            accepted=accepted,
            draws_used=draws_used,
            final_wealth=final_wealth,
            alpha_spent=alpha,
            wealth_threshold=1.0 / max(alpha, 1e-300),
            stopped_reason=reason,
            root_slot=slot_i,
            branch_id=branch_id,
            candidate_sha256=commit_sha,
            vrf_digest=vrf_digest,
            tier=self.tier,
        )
        self.verdict_history.append(verdict)
        if self.wal is not None:
            self.persist()
        return verdict

    def advance_deletion_branch(self) -> int:
        b = self.meter.advance_deletion_branch()
        if self.wal is not None:
            self.persist()
        return b

    def serialize_state(self) -> bytes:
        unsigned = {
            "root_id": self.root_credential.root_id,
            "root_fingerprint": self.root_credential.public_key_fingerprint(),
            "gate_id": self.gate_id,
            "tier": self.tier,
            "q": self.q,
            "lam": self.lam,
            "futility_wealth": self.futility_wealth,
            "draw_multiplier": self.draw_multiplier,
            "fixed_max_draws": self.fixed_max_draws,
            "meter": self.meter.to_dict(),
            "total_discoveries": int(self.total_discoveries),
            "total_draws": int(self.total_draws),
            "tx_counter": int(self._tx_counter),
        }
        unsigned_bytes = canonical_json_bytes(unsigned)
        payload = dict(unsigned)
        payload["state_mac"] = self.root_credential.sign_ledger_state(unsigned_bytes)
        return canonical_json_bytes(payload)

    def persist(self, wal_dir: Optional[Path | str] = None) -> str:
        store = AtomicWALStore(wal_dir) if wal_dir is not None else self.wal
        if store is None:
            raise ValueError("No wal_dir configured on EvidenceGate.")
        self._tx_counter += 1
        img = AtomicWALStore.encode_image(epoch=self._tx_counter, payload=self.serialize_state())
        return store.commit_image(tx_id=self._tx_counter, image_bytes=img)

    @classmethod
    def load(
        cls,
        wal_dir: Path | str,
        root_credential: RootCredential,
    ) -> "EvidenceGate":
        """Recover a persisted, root-HMAC-authenticated `EvidenceGate` without resetting alpha budgets."""
        if root_credential is None:
            raise ValueError("EvidenceGate.load requires the matching RootCredential.")
        store = AtomicWALStore(wal_dir)
        img = store.recover()
        if img is None:
            if store.has_corrupt_state():
                raise ValueError("CORRUPTED_EVIDENCE_GATE_STATE: state.bin failed integrity verification.")
            return cls(root_credential=root_credential, wal_dir=wal_dir)
        decoded = AtomicWALStore.decode_image(img)
        if decoded is None:
            raise ValueError("Corrupted EvidenceGate WAL image detected.")
        epoch, payload_bytes = decoded
        data = json.loads(payload_bytes.decode("ascii"))
        if (
            data.get("root_id") != root_credential.root_id
            or not isinstance(data.get("root_fingerprint"), str)
            or not hmac.compare_digest(data["root_fingerprint"], root_credential.public_key_fingerprint())
        ):
            raise ValueError("ROOT_CREDENTIAL_MISMATCH on EvidenceGate WAL recovery.")
        state_mac = data.get("state_mac")
        unsigned_data = {k: v for k, v in data.items() if k != "state_mac"}
        if not root_credential.verify_ledger_state(canonical_json_bytes(unsigned_data), state_mac):
            raise ValueError("EVIDENCE_GATE_STATE_MAC_INVALID: persisted EvidenceGate failed HMAC verification.")
        gate = cls(
            root_credential=root_credential,
            tier=str(data["tier"]),
            q=float(data["q"]),
            lam=float(data["lam"]),
            futility_wealth=float(data["futility_wealth"]),
            draw_multiplier=float(data["draw_multiplier"]),
            fixed_max_draws=data.get("fixed_max_draws"),
            gate_id=str(data["gate_id"]),
            wal_dir=wal_dir,
        )
        gate.meter = RootSybilMeter.from_dict(root_credential, data["meter"])
        gate.total_discoveries = int(data["total_discoveries"])
        gate.total_draws = int(data["total_draws"])
        gate._tx_counter = max(int(data.get("tx_counter", epoch)), epoch)
        return gate
