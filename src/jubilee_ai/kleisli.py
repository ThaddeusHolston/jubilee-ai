"""Compositional Multi-Hop Kleisli Engine: Ancestor-Tracked Selective Suffix Replay + Query-Local Cycle Guard.

Formal Lean 4.36.0 Lineage (`lean/OursGDeepGenerativeVerified.lean`, `lean/Track3NonOrthogonalComposition.lean`):
  - `hopStep_perm`: canonical `(score, -id)` order-independent single-hop routing
  - `hopStep_hotExcise_of_none`, `hopStep_hotExcise_of_ne`: Independence of Irrelevant Alternatives (IIA)
  - `kleisli_cycle_guard_terminates_no_repeat`: query-local `visited` set guarantees termination
    within `<= fuel` hops, no repeated expanded states, and clean 2-cycle termination witness
  - `kleisli_perm_invariant`, `kleisli_hot_excise_eq_cold`: 100% enrollment-order invariance & Hot == Cold
  - `kleisli_zero_blast_absent_ancestor`: 0-hop replay when excised skill is absent from `ancestors`
  - `kleisli_prefix_reuse_exact`: exact prefix reuse up to first affected hop `k` (`d not in Anc(k)`),
    followed by selective suffix replay from `(cachedVisitedAt(k), cachedStateAt(k), fuel - k)`
    matching cold replay from hop 0 identically (0 stale leaks!).
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, Generic, Hashable, List, Optional, Sequence, Tuple, TypeVar, Union

from .audit_ledger import CStarTwoPhaseSemilattice, canonical_json_bytes, sha256_bytes

S = TypeVar("S", bound=Hashable)

_ATOMIC_IMMUTABLE_TYPES = (int, float, str, bytes, bool, type(None))


def _is_deeply_immutable(val: Any) -> bool:
    if type(val) in _ATOMIC_IMMUTABLE_TYPES:
        return True
    if type(val) is tuple or type(val) is frozenset:
        return all(_is_deeply_immutable(x) for x in val)
    return False


def _snapshot_state(val: S) -> S:
    """Return an isolated copy of mutable hashable workspace states; O(1) pass-through for built-in immutables."""
    if _is_deeply_immutable(val):
        return val
    return copy.deepcopy(val)


def _type_tag(val: Any) -> Any:
    """Type-tagged hashable cache key preventing Python cross-type equality collisions (`1 == True == 1.0`)."""
    t = type(val)
    if t is tuple:
        return (tuple, tuple(_type_tag(x) for x in val))
    if t is frozenset:
        return (frozenset, frozenset(_type_tag(x) for x in val))
    return (t, val)


def _canonical_state_token(val: Any) -> List[str]:
    return [f"{type(val).__module__}.{type(val).__qualname__}", repr(val)]


@dataclass(frozen=True)
class HopSkill(Generic[S]):
    """Deterministic sequential-hop skill operating on hashable workspace state `S`."""

    skill_id: str
    numeric_id: int
    gate: Callable[[S], bool]
    score: Callable[[S], Union[int, float]]
    step: Callable[[S], S]
    role_key: Optional[str] = None

    def __post_init__(self) -> None:
        if isinstance(self.numeric_id, bool) or not isinstance(self.numeric_id, int):
            raise TypeError(
                f"HopSkill.numeric_id must be a strict int (got {type(self.numeric_id).__name__}: {self.numeric_id!r})."
            )


@dataclass(frozen=True)
class ChainTrace(Generic[S]):
    """Complete auditable trace of a cycle-guarded multi-hop Kleisli chain execution."""

    initial_state: S
    fuel: int
    hops: Tuple[Tuple[str, int, S], ...]      # ((skill_id, numeric_id, next_state), ...)
    expanded: Tuple[S, ...]                    # states expanded at each hop (length == len(hops))
    ancestors: FrozenSet[str]                  # exact set of skill_ids used in `hops`
    final_state: S
    final_visited: FrozenSet[S]
    stopped_reason: str                        # "BASE" | "CYCLE_GUARD" | "FUEL_EXHAUSTED"

    def prefix_ancestors(self, k: int) -> FrozenSet[str]:
        return frozenset(h[0] for h in self.hops[:k])

    def cached_state_at(self, k: int) -> S:
        if k <= 0:
            return _snapshot_state(self.initial_state)
        return _snapshot_state(self.hops[k - 1][2])

    def cached_visited_at(self, k: int) -> FrozenSet[S]:
        return frozenset(_snapshot_state(x) for x in self.expanded[:k])

    def canonical_payload(self) -> Dict[str, Any]:
        return {
            "initial_state": _canonical_state_token(self.initial_state),
            "fuel": self.fuel,
            "hops": [[h[0], h[1], _canonical_state_token(h[2])] for h in self.hops],
            "expanded": [_canonical_state_token(x) for x in self.expanded],
            "ancestors": sorted(self.ancestors),
            "final_state": _canonical_state_token(self.final_state),
            "final_visited": sorted(_canonical_state_token(x) for x in self.final_visited),
            "stopped_reason": self.stopped_reason,
        }

    def trace_sha256(self) -> str:
        return sha256_bytes(canonical_json_bytes(self.canonical_payload()))


class KleisliMultiHopEngine(Generic[S]):
    """Sequential Multi-Hop Kleisli Engine with Canonical `(score, -numeric_id)` Routing,
    Query-Local Cycle Guard, C* Sticky Tombstones, and Ancestor-Tracked Selective Suffix Replay.
    """

    def __init__(self, cstar: Optional[CStarTwoPhaseSemilattice] = None) -> None:
        self.cstar = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        self.active_skills: Dict[str, HopSkill[S]] = {}
        self.trace_cache: Dict[Tuple[Any, int], ChainTrace[S]] = {}
        self._seen_dead_skills: FrozenSet[str] = frozenset(
            self.cstar.tombstoned_skills | self.cstar.sticky_refused_skills | self.cstar.graduated_skills
        )

    def _sync_cstar_tombstones(self) -> None:
        """Synchronize against external excisions/tombstones/graduations on a shared C* semilattice."""
        dead = self.cstar.tombstoned_skills | self.cstar.sticky_refused_skills | self.cstar.graduated_skills
        stale_active = [sid for sid in self.active_skills if sid in dead]
        newly_dead = dead - self._seen_dead_skills
        if not stale_active and not newly_dead:
            return
        self._seen_dead_skills = frozenset(dead)
        for sid in stale_active:
            self.active_skills.pop(sid, None)
        # Reconcile cached traces referencing ANY newly dead or removed skill
        affected = dead
        if self.trace_cache:
            self._reconcile_cache_for_excised(affected)

    def enroll(self, skill: HopSkill[S], *, check_cstar: bool = True) -> bool:
        """Enroll a hop skill with unique strict-int `numeric_id` (enforcing Lean Part V `Nodup`)."""
        self._sync_cstar_tombstones()
        if isinstance(skill.numeric_id, bool) or not isinstance(skill.numeric_id, int):
            raise TypeError(
                f"HopSkill.numeric_id must be a strict int (got {type(skill.numeric_id).__name__}: {skill.numeric_id!r})."
            )
        if any(
            int(s.numeric_id) == int(skill.numeric_id) and s.skill_id != skill.skill_id
            for s in self.active_skills.values()
        ):
            raise ValueError(f"Duplicate numeric_id {skill.numeric_id} violates canonical tie-break uniqueness.")
        if check_cstar:
            admitted, _ = self.cstar.enroll(skill.skill_id, role_key=skill.role_key)
            if not admitted:
                return False
        else:
            allowed, _ = self.cstar.check_sticky_guard(skill.skill_id, role_key=skill.role_key)
            if not allowed:
                return False
        self.active_skills[skill.skill_id] = skill
        # New skill could beat an existing hop -> invalidate cached traces conservatively on enroll
        self.trace_cache.clear()
        return True

    def hop_step(self, state: S) -> Optional[HopSkill[S]]:
        """Canonical `(score(state), -numeric_id, skill_id)` winner selection (100% order-independent!)."""
        self._sync_cstar_tombstones()
        best: Optional[HopSkill[S]] = None
        best_key: Optional[Tuple[Union[int, float], int, str]] = None
        dead = self.cstar.tombstoned_skills | self.cstar.sticky_refused_skills | self.cstar.graduated_skills
        for sk in self.active_skills.values():
            if sk.skill_id in dead:
                continue
            probe_state = _snapshot_state(state)
            if not sk.gate(probe_state):
                continue
            raw_score = sk.score(_snapshot_state(state))
            if isinstance(raw_score, bool) or not isinstance(raw_score, (int, float)):
                raise TypeError(
                    f"Skill {sk.skill_id!r} score must return int or float, got {type(raw_score).__name__}."
                )
            if isinstance(raw_score, float) and math.isnan(raw_score):
                raise ValueError(f"Skill {sk.skill_id!r} returned NaN score.")
            score_val: Union[int, float] = raw_score if isinstance(raw_score, int) else float(raw_score)
            key = (score_val, -int(sk.numeric_id), str(sk.skill_id))
            if best_key is None or key > best_key:
                best_key = key
                best = sk
        return best

    def _run_from(
        self,
        state: S,
        visited: FrozenSet[S],
        fuel: int,
    ) -> Tuple[List[Tuple[str, int, S]], List[S], S, FrozenSet[S], str]:
        if isinstance(fuel, bool) or int(fuel) < 0:
            raise ValueError(f"fuel must be a non-negative int, got {fuel!r}.")
        hops: List[Tuple[str, int, S]] = []
        expanded: List[S] = []
        cur_state = _snapshot_state(state)
        cur_visited = set(_snapshot_state(v) for v in visited)
        rem_fuel = int(fuel)

        while rem_fuel > 0:
            if cur_state in cur_visited:
                return hops, expanded, _snapshot_state(cur_state), frozenset(cur_visited), "CYCLE_GUARD"
            cur_snap = _snapshot_state(cur_state)
            cur_visited.add(cur_snap)
            winner = self.hop_step(cur_snap)
            if winner is None:
                return hops, expanded, cur_snap, frozenset(cur_visited), "BASE"
            next_state = _snapshot_state(winner.step(_snapshot_state(cur_snap)))
            hops.append((winner.skill_id, winner.numeric_id, next_state))
            expanded.append(cur_snap)
            cur_state = next_state
            rem_fuel -= 1

        return hops, expanded, _snapshot_state(cur_state), frozenset(cur_visited), "FUEL_EXHAUSTED"

    def run_chain(
        self,
        initial_state: S,
        *,
        fuel: int = 16,
        use_cache: bool = True,
    ) -> ChainTrace[S]:
        """Execute cycle-guarded multi-hop Kleisli chain from `initial_state` with budget `fuel`."""
        if isinstance(fuel, bool) or not isinstance(fuel, int) or int(fuel) < 0:
            raise ValueError(f"fuel must be a non-negative int, got {fuel!r}.")
        self._sync_cstar_tombstones()
        fuel_int = int(fuel)
        init_snap = _snapshot_state(initial_state)
        cache_key = (_type_tag(init_snap), fuel_int)
        if use_cache and cache_key in self.trace_cache:
            return _snapshot_state(self.trace_cache[cache_key])

        hops, expanded, final_state, final_visited, reason = self._run_from(
            state=init_snap,
            visited=frozenset(),
            fuel=fuel_int,
        )
        trace = ChainTrace(
            initial_state=init_snap,
            fuel=fuel_int,
            hops=tuple(hops),
            expanded=tuple(expanded),
            ancestors=frozenset(h[0] for h in hops),
            final_state=final_state,
            final_visited=final_visited,
            stopped_reason=reason,
        )
        if use_cache:
            self.trace_cache[cache_key] = trace
        return _snapshot_state(trace)

    def _reconcile_cache_for_excised(self, excised_ids: FrozenSet[str]) -> Dict[str, int]:
        traces_untouched = 0
        traces_suffix_replayed = 0
        hops_reused = 0
        hops_recomputed = 0

        new_cache: Dict[Tuple[Any, int], ChainTrace[S]] = {}
        for cache_key, old_trace in self.trace_cache.items():
            if not (old_trace.ancestors & excised_ids):
                new_cache[cache_key] = old_trace
                traces_untouched += 1
                hops_reused += len(old_trace.hops)
                continue

            # Earliest hop k where any excised skill appeared -> excised_ids disjoint from Anc(k)!
            k = next(idx for idx, h in enumerate(old_trace.hops) if h[0] in excised_ids)
            prefix_hops = list(old_trace.hops[:k])
            prefix_expanded = list(old_trace.expanded[:k])
            start_state = old_trace.cached_state_at(k)
            start_visited = old_trace.cached_visited_at(k)
            rem_fuel = old_trace.fuel - k

            suf_hops, suf_expanded, final_state, final_visited, reason = self._run_from(
                state=start_state,
                visited=start_visited,
                fuel=rem_fuel,
            )
            full_hops = tuple(prefix_hops + suf_hops)
            full_expanded = tuple(prefix_expanded + suf_expanded)
            new_cache[cache_key] = ChainTrace(
                initial_state=old_trace.initial_state,
                fuel=old_trace.fuel,
                hops=full_hops,
                expanded=full_expanded,
                ancestors=frozenset(h[0] for h in full_hops),
                final_state=final_state,
                final_visited=final_visited,
                stopped_reason=reason,
            )
            traces_suffix_replayed += 1
            hops_reused += k
            hops_recomputed += len(suf_hops)

        self.trace_cache = new_cache
        return {
            "traces_untouched": traces_untouched,
            "traces_suffix_replayed": traces_suffix_replayed,
            "hops_reused": hops_reused,
            "hops_recomputed": hops_recomputed,
        }

    def hot_excise(self, skill_id: str, *, update_cstar: bool = True) -> Dict[str, int]:
        """Excise `skill_id` and perform exact Ancestor-Tracked Selective Suffix Replay on cache.

        Guarantees (`kleisli_zero_blast_absent_ancestor` & `kleisli_prefix_reuse_exact`):
          - Cached traces with `skill_id not in trace.ancestors`: 0 hops recomputed (exact reuse!).
          - Cached traces containing `skill_id` at earliest hop `k`: exact reuse of prefix `0..k-1`,
            selective suffix replay from `(cachedVisitedAt(k), cachedStateAt(k), fuel - k)`.
          - Resulting cached traces are bit-for-bit identical to cold replay from hop 0 (0 stale leaks!).
        """
        if update_cstar:
            self.cstar.excise(skill_id)
        self.active_skills.pop(skill_id, None)
        dead = self.cstar.tombstoned_skills | self.cstar.sticky_refused_skills | self.cstar.graduated_skills
        for sid in [s for s in self.active_skills if s in dead]:
            self.active_skills.pop(sid, None)
        self._seen_dead_skills = frozenset(dead)
        return self._reconcile_cache_for_excised(frozenset({skill_id}) | dead)

    def canonical_bank_sha256(self) -> str:
        self._sync_cstar_tombstones()
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "active_skills": sorted(
                        [(s.skill_id, s.numeric_id) for s in self.active_skills.values()]
                    )
                }
            )
        )

    def __getstate__(self) -> Dict[str, Any]:
        """D_serve serialization: strip D_audit tombstones and sort active skills canonically."""
        self._sync_cstar_tombstones()
        st = dict(self.__dict__)
        st["cstar"] = self.cstar.project_serve_clone()
        st["active_skills"] = {sid: self.active_skills[sid] for sid in sorted(self.active_skills)}
        st["_seen_dead_skills"] = frozenset()
        return st
