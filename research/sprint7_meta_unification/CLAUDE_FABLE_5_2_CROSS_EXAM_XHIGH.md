# Sprint‑7 Adversarial Gate: Cross‑Examination Report

**Verdict: NO‑GO** for promoting `JubileeGrandMetaUnification.lean` as a "Grand Meta‑Unification", and NO‑GO for all five conjectures as whitepaper facts.

- No theorem in the Sprint‑7 file is false. The file is rejected because it is mostly tautology, duplicates existing theorems, and its docstrings and report claim things the statements do not say.
- Two pieces of it are worth keeping: the scalar excision iff and the polymorphic fold lemma.
- Astra's Lean kernel survives statement‑level attack; I found no false theorem. Its `[PROVED]` labelling does not survive.
- Three of five conjectures are refuted in part. Zero of five were tested by Wave 4.

**Limits of this audit.** I did not compile either Lean file or run the Python, and I have no repository access. Everything below is a hand check of statements and arithmetic against the bundle. Engine behaviours Astra reports are testimony, not evidence.

---

## Attack 1 — Vacuous hypotheses and degenerate models

### 1a. `JubileeGrandMetaUnification.lean`

| Theorem(s) | What the kernel actually certifies | Defect |
|---|---|---|
| `AbelianBank`, `foldBank_perm/partition`, `foldBank_hot_excise_eq_cold` | `(a+b)−a=b` plus permutation invariance in an Abelian group. `read` is `congrArg` decoration. | Sound, but only `Int` and `×` are instantiated; none of the eight named banks is. Generalises `SevenPillars.rebuild_any` from `Int` to any group. |
| `safety_zero_absorbs_all_updates` | `if True then none else _ = none` | Tautology, and a duplicate of `SevenPillars.veto_priority`. `vetoCount` is a fixed parameter outside `M`. A group with an absorbing element is trivial, so "Abelian group + absorbing zero" is not one structure. |
| `exact_excision_closed_iff_split_pos_neg` | Max subset sum in one dimension is `max(P,N)` | True and sharp. It is the textbook 1‑D fact, not a "genuinely new" theorem. The "O(1) incremental" claim is not formalised: there is no erase lemma and no double‑debit protection. |
| `splitBudget_pointwise_minimal` | The → direction of the iff with `B := g xs` | `g` is evaluated at one point. This is a restatement, not an optimality theorem over budget functions. |
| `monotone_interval_soundness` | Two instances of `hMono`, plus antisymmetry | Enclosure and monotonicity, which are the entire floating‑point content, are hypotheses. It implies none of the "~22 lemmas" and is weaker than the existing `interval_iff`. It has no necessity direction, so "every sound gate MUST round outward" is unproved, and false (round‑to‑nearest is monotone). |
| `conservative_rounding_preserves_supermartingale` | `a'≤a, b'≤b, a+b≤cap ⊢ a'+b'≤cap` | One fork against an exact cap. "Strictly" and "zero Type‑I inflation" are not in the statement. |
| `exact_decoder_iff_fiber_constant` | Factorisation through a surjection with a section | Duplicate of `SevenPillars.survivor_factorization`, which also proves uniqueness. |
| `fiber_collision_impossibility` | — | Verbatim `SevenPillars.ring_no_inverse` up to renaming. |
| `discrete_tv_acceptance_floor(_sharp)` | Termwise `[acc]·p1 ≤ [acc]·p2 + (p1 ∸ p2)` | True. Duplicates `variation_floor` and `orphan_floor`; `_sharp` is weaker than the existing `finite_np`. |
| `zero_cue_rag_indistinguishable` | Equal functions have equal sums | Congruence. It applies equally to a parametric router, so it cannot support "RAG fails, parametric wins". |
| `jubilee_grand_meta_unification_theorem` | `A ∧ B ∧ C ∧ D` over disjoint variables | No interaction between conjuncts. The "non‑vacuity witness" exercises 2 of 4 laws. |

The "compression" adds 31 theorems and derives zero existing lemmas as corollaries. Three of the four "master laws" already exist in Tier 1/2 at equal or greater strength.

**What `AbelianBank` hides:**

- **Wrapped int64 is an Abelian group.** The theorem holds verbatim mod 2⁶⁴, so hot and cold agree bit‑for‑bit after overflow. `DelSHA = 0` receipts therefore cannot detect overflow.
- **Floats are not a group.** In FP32, `(2²⁴+1)−2²⁴ = 0`. In BF16, `(256+1)−256 = 0`. Both violate `add_sub_cancel_left`.
- **The failing layers are not groups at all.** Arg‑max routing, G‑Set tombstone joins and first‑writer‑wins `project` are semilattices or canonical sorts with no inverses. These are the layers that failed Wave 1.
- **`f : I → M` is assumed context‑free.** The bundle contradicts this at system level: the report itself attributes Wave 1's BWT of −0.0714 pp to "routing drift on newly added sibling skills", and Wave 3 shows 56 route flips under compression.

### 1b. The section hypothesis `hSec`

- The impossibility direction never uses `sec`, so Walls F2 and F3 lose nothing.
- The existence direction cannot be instantiated for any realistic channel. `hSec` forces `obs` to be surjective, and snapshot bytes, digests and KV tensors never cover their codomain.
- Classically the iff still holds without a section, except when `S` and `Y` are empty and `O` is not.
- What is really hidden is computational: the decoder is `target ∘ sec`, i.e. "replay a representative history". That is existence, not a hot path.
- Astra's `fiber_on_image` is the correct replacement.
- F2 and F3 are tagged `[PROVED]`, but the file proves only a conditional. No KV or disk model discharges `hSame`/`hDiff`. Astra's last‑token example shows eviction alone does not create a collision.

### 1c. Duplicates and unnormalised weights

The inequality survives everything because it is termwise. `tvPosMass` equals total variation only if `xs` is duplicate‑free, covers the support, and `Σp1 = Σp2`.

- **Duplicates:** `xs = [ω, ω]` doubles every mass.
- **Unequal totals:** take `p1 = (200,100)` and `p2 = (80,40)`, the 300‑ and 120‑sample sizes of Wave 1. The normalised laws are identical (TV = 0), yet `tvPosMass p1 p2 = 180`, an apparent "TV" of 0.6. In the other order it is 0.
- **"Sharp" is sharp only at slope 1.** For P=(1,0), Q=(½,½) and recall 0.98, the minimum bleed is 0.49, while the TV line gives 0.48. Wall F1's "sharp floor" is not the frontier at the operating point.

### 1d. Astra's Lean

No contradictory hypotheses found. The defects are:

- No `Action` or `Gauge` instance is constructed, so by the repository's own convention non‑vacuity is unwitnessed.
- `span` and `two_lifts` require the erased block to commute with every `b` on every state. If any item may be deleted, that forces a commutative bank, so "no global commutativity" is cosmetic.
- Eight of 32 theorems are closed arithmetic: `interaction`, `packet`, `entrywise_not_spectral`, `rounded_parent`, `prefix_mixture`, `cancellation_path`, `crossover`, `deletion_breaks_block`. The scenarios they are named after are not formalised.

---

## Attack 2 — Finite precision, overflow, BF16

### 2a. `splitBudget` in GESB‑Z / `ExactCompositionalBank`

The report's §2.2 claim of "100% hereditary safety" after swapping symL1 for `splitBudget` is refuted.

- **Euclidean block norm.** Take a = 2²⁸ and cap 2⁶²−1, with six rows `(a,a)` and two rows `(−a,−a)`.
  - Per column, `splitBudget = 6a ≤ 2³¹−1`, so the bank is admitted. symL1 = 8a = 2³¹ would have rejected it.
  - The current ‖Z‖² is 32a², which passes.
  - Delete the two negative rows and ‖Z‖² becomes 72a² ≈ 5.19e18, above the cap of 4.61e18.
  - So the swap admits a bank that breaks on deletion. Small analogue: rows (1,1),(1,1),(−1,−1) with column cap 2 and norm² cap 7.
- **Spectral norm.** The d×d all‑ones matrix built from unit entries has entrywise budget 1 and operator norm d (3584 at d_model).
- **Sign totals do not determine the radius.** {±(1,1), ±(1,−1)} and {(2,2),(−2,−2)} both have P=N=(2,2). Their worst subset norms are 2 and 2√2.
- **Asymmetric int64 with a base offset.** With b = 7·2⁶⁰ and deltas ±2⁶¹, the full sum fits. `splitBudget = 2⁶¹` admits, where symL1 = 2⁶² rejects. Deleting the negative gives 9·2⁶⁰ > 2⁶³−1.
- **`abs(INT64_MIN)`.** `np.abs(np.int64(-2**63))` is still −2⁶³, and `max(-x, 0)` gives 0, so the coordinate vanishes from `negSum`. The Lean model uses `Nat` and cannot see this.
- **Scale drift.** The Lean model has no lattice units. A change of `quantum_bits`, `L` or `q` between enrol and debit makes the receipts wrong by powers of two. Stored P/N would then go negative, which `Nat` cannot represent.
- **Query dependence.** GESB coordinates depend on the query and hidden state, so "two stored accumulators per coordinate" is not enrolment‑time state at all. The same objection applies to Astra's v4 rule.

### 2b. Lemma C++ `lock` in FP32 / BF16

All inputs below are exactly representable in BF16 and lie in [−100, 100].

Setup: |S| = 2 with z_S = (90, 90) and d = (1, 0); the 152,050 outside logits are 0, so the support carries essentially all the mass.

- **Ideal.** c = ln 2 − ln(1+e) = −0.62011, giving locked logits (90.37989, 89.37989).
- **c in FP64, logits stored in BF16** (grid 0.5 on [64,128)): result (90.5, 89.5). Log Z rises by 0.1201 nats, so every outside token's CE drifts by **+0.120 nats**.
- **All BF16.** The two log‑sum‑exps round to 90.5 and 91.5, so c = −1.0 and the result is (90, 89). Outside CE drifts by **−0.380 nats**.
- **Arg‑max.** An outside token at 90.0 should lose to the support by 0.38 nats. It now ties at 90.0, and `torch.argmax` returns the lower index. I could not construct a strict flip in range; ties are the worst case here.
- **FP32.** ulp(100) = 7.6e‑6, so drift is about 1e‑5 nats, not 1e‑15.
- **Naive `exp`.** exp(90) overflows FP32/BF16 (ln FLT_MAX = 88.72), giving `inf − inf = NaN`. exp(−100) is subnormal with about 5 bits, or 0 under flush‑to‑zero.

Two findings about the receipt itself:

- The reported `7.105427357601002e-15` is exactly 2⁻⁴⁷, one FP64 ulp in [32,64). The "silicon" lock check was evaluated in float64. It says nothing about the BF16/FP32 serving path.
- The report's conjectured bound `16·u₆₄·log|S|` is 4.7e‑15 (natural log) or 6.8e‑15 (log₂) with u = 2⁻⁵³. Both are below the receipt's own 7.1e‑15. Under the standard unit roundoff the bound is violated by the data it is meant to explain.

### 2c. MW‑E5 early exit (C‑S4)

- **Their own Lean certifies the failure mode.** `midpoint_obstruction` exhibits inputs `[2⁹⁴, 2⁷⁰, ±1]` on which the window certificate cannot decide.
- **Blocks are 256 elements** (5648 × 256 = 1,445,888; 2113 = 256·8 + 65). One undecidable element replays its whole block.
- **Poison recipe** (assuming the window semantics in the Lean signatures): in one element per block, set the leaves to `(2²⁴, 1, ±2⁻⁸⁰, 0…)`. The exact sum 16,777,217 ± 2⁻⁸⁰ straddles a round‑to‑even tie, and 2⁻⁸⁰ is below a 94‑bit window. Poisoning 5,648 elements (0.39%) gives 100% replay.
- **Worst‑case compression is about 1.24×, not 4.84×.** The Wave 3 figure 8.2624 B/el reproduces only if a replayed block costs 24 B/el extra (inferred). Full replay is then about 32.25 B/el against 40, plus a second round trip.
- **Wave 4 did not probe this.** Its 8.253906 B/el is exactly 2113/256 with std 0.0 across seeds, i.e. zero replays on all three.
- **Heavy tails.** Dirtiness needs in‑block dynamic range beyond the window. The receipt gives no per‑regime replay histogram, so 99.9646% describes the layout of one synthetic tensor.
- **Side channel.** Data‑dependent replay makes latency and wire size functions of tensor contents. That is a timing channel the CRUCIBLE‑08 figure does not cover.
- **No real wire.** Scope is `SINGLE_GPU_SIMULATED_TP8_NO_NCCL`.

---

## Attack 3 — Empirical honesty

Everything not listed below matched the bundle: module counts and sums (434/496, 487/549, 518/580, 12,652 lines), all S1 raw figures, 22.70/67.27/0.2667/−0.519, 40.8144, 79.5833, 76.867/78.68, 30/120, 0.3235, 266/300, 13.04, 0.4034, all S4 timings and ratios, and the NVML figures. All of Astra's cited numbers matched.

### 3a. Flagged numbers

| Claim | Problem |
|---|---|
| "+0.2667 cancelling −0.3333 = 0.0000" | They do not cancel. The residual is 0.0667 pp, which is one test example of interaction. |
| "A100‑80GB" for Wave 3 stage 4 | The receipt says `A100-SXM4-40GB`. |
| Tightness "1.39×–1.87×" | 1.39 is not in the bundle. |
| "10.2–67.3 nats", "20×–135×" | 10.2 is not in the bundle, and is contradicted by `skills_lt_0_50_nats_fraction = 0.2667`. |
| "0 violations across 86,550 + 5,977 checks" | Only 10,870 natural checks were admitted. `K_V1_passed` and `K_V2` are both false, and that is omitted. |
| "5.7×10¹⁵× reduction" | A ratio to one FP64 ulp. |
| BnB "0.233 ms" | The only receipt says 0.4034 ms. |
| "ToolRet 52%" | Not in the bundle. Labelled bleed in Q1 and orphan‑to‑base in S3/F1. The 33.33% R@1 has no n. |
| "TV_BGE‑M3 < 0.85", "384 pairs", "0.25/0.10 pp bars", "8/8 NEG", "<0.15 ms fused overhead" | None is in the bundle. |
| Cortex "65% vs 100% BM25", Track 1 "30% vs 100%" | 65 and 30 are routing accuracies; answer accuracies are 58.33% and 20.0%. No BM25 arm exists in any receipt. |
| Track 1 `margin_over_seqlora_pp: 20.0` | Measured against the collapse control. Against the tuned baseline (also 20.0%) the margin is 0.0 pp. |
| CL‑Bench gain 16.667 pp | 2/12 queries on a synthetic replication. The tuned baseline had 0% immediate accuracy, so it never learned. |
| "57.5× KV / 31,654× FLOPs" | Implies cost ∝ length^2.56. No single transformer cost model gives that. |
| "MW‑E5 1.89× faster than MW‑E4" | Only against the slower Layout‑B (32.26 ms). Against the best E4 (16.71/17.01 ms), E5 at 17.05 ms is at parity. E5 itself was 29.03 ms in Wave 3. |
| CRUCIBLE‑08 "Layout‑B Triton kernel" | F6 says that kernel still has to be written. |
| Wave 1 wrapper guard | Guarded 30/120, guard disabled 30/120. The guard had no measured effect, yet the control "passed". |
| NeuroGenesis "50%→100%" | From the synthetic "alien" model. Live Qwen shows only a 0.328‑nat logit shift. |
| Wave 4 "3‑seed, 2‑backbone" | The NVML arithmetic implies about 59 s at about 9 W above idle and 60 queries in total. Most "±" values are 0.0 because they are deterministic invariants. Zero failures in 3 seeds bounds per‑seed failure probability only below 63%. |
| Predictions "awaiting Wave 4" | C‑S1, C‑S4 and C‑S5 point at Wave 4 stages that measured something else. |
| "CRUCIBLE‑06: 0/0 divergences" | No trial counts, so no bound. No fuzzer covers `splitBudget`. |
| "178/178 under `python -O`" | `-O` strips bare `assert`. Confirm the tests do not rely on it, or the pass is vacuous. |
| Executive summary | Omits that Waves 1 and 2 are `REJECT_ABSTAIN` by the project's own auditor. |

### 3b. S1 is noise

Macro accuracy over 14 tasks of 100 and one of 56 moves in steps of 0.0667 pp. The most parsimonious reading of the receipt is:

- head‑only: net +4 examples;
- router‑only: net −5 examples;
- joint: net 0.

Only net flips are reported, so exact McNemar can only be bounded:

| Arm | Best case for the claim | Two‑sided p |
|---|---|---|
| Head‑only | 4 discordant, all one way | 0.125 |
| Router‑only | 5 discordant, all one way | 0.0625 |
| Router‑only, plausible split (up to 56 discordant) | e.g. 9 vs 14 | ≈ 0.4 |
| Joint | net 0 | 1.0 |

No configuration consistent with the receipt reaches 0.05.

- **Power.** The paired minimum detectable effect at 80% power is about 0.7–1.4 pp. Power for the observed effects is about 10–18%. Significance needs roughly 11k–27k paired evaluations.
- **Seeds do not help.** Three seeds on the same 1,456 items add no item‑level power.
- **Baseline drift.** The raw baseline moved 0.28 pp between Wave 2 (77.557) and Wave 3 (77.838), the same size as the "effect".
- **Feasibility.** Per Astra's packet reading, head‑only bit reduction frees at most 1,792 B. The proposed "2–4 KiB reallocation" is infeasible in the current format.

C‑S1 is statistically indistinguishable from noise.

### 3c. S5 against a prefix‑cached hybrid

Assumptions (mine, from the public Qwen2.5‑7B config): d=3584, d_ff=18944, 4 KV heads; a 2,000‑token rule prefix and a 35‑token query.

- Dense cost is about 2.3e8 MAC per token per layer. Attention costs about 7.2e3 per key. Attention matches dense only at about 32k tokens of context.
- **Cached prefix:** online overhead is about m/32.5k, i.e. **+6%** for m = 2,000.
- **Uncached, honestly counted:** about **59×** prefill.
- Neither is 31,654×.

Parametric composition still wins S3 only if at least one of these holds, and only once K=50 composed‑adapter quality is measured (it is `[UNMEASURED - ABSTAIN]`):

1. The active rule subset changes faster than the cache is reused (fewer than about 57 reuses per prefix).
2. The prefix is of order 10⁴ tokens or more, or exceeds the context window.
3. About 200 or more distinct rule sets must be resident per 40 GB GPU (KV ≈ 56 KiB/token, so ≈ 112 MiB per prefix, versus ≈ 1.6 MiB for 50 packets).
4. Deletions are frequent; each one re‑prefills about m/2 tokens, versus 0.14 ms hot excision.
5. Non‑bypassable enforcement is required and gate recall has been demonstrated. It has not: 30/120 hijacks.

With a static shared rule set, m of a few thousand tokens and rare deletions, the hybrid ties on cost. On current evidence it wins on quality.

---

## Attack 4 — Verdicts on Astra's claims

| Claim | Attack and result | Verdict |
|---|---|---|
| `Action.debit_iff`, `fold_append`, `tree_lift` | Re‑derived both directions; two‑state maps (not, const) give no counterexample. | SURVIVED |
| `two_lifts`, `span` | Correct. Requires centrality of the erased block; no instance. | SURVIVED_WITH_CAVEAT |
| `fiber_on_image` | Correct; strictly more usable than the Sprint‑7 version. | SURVIVED |
| `Gauge.*` | Algebra checks. No instance; floats have no exact inverses; the softmax/RMSNorm link is prose. | SURVIVED_WITH_CAVEAT |
| `enclosed`, `box_sound`, `energy_sub`, `grid_iff`, `safe_block` | Checked, including n=0 and duplicated coordinates. | SURVIVED |
| `box_minimal`, `box_exact`, `realize`, `attain` | Least only against unconstrained rows; per‑skill caps make the corner row infeasible. Loose by up to √d for a fixed bank. | SURVIVED_WITH_CAVEAT |
| `deletion_breaks_block` | Arithmetic rechecked (14a², 50a² ≤ 2⁶²−1 < 72a²). Engine attribution unverified. | SURVIVED_WITH_CAVEAT |
| `split_weight`, `outside`, `trajectory_iff` | Correct, including zero weights. | SURVIVED |
| `prefix_mixture`, `cancellation_path` | I re‑derived the chain by hand (16/32 vs 18/32). Lean checks only `16 ≠ 18`. | SURVIVED_WITH_CAVEAT |
| `roc_line`, `roc_attained` | Correct at u=0 and v=0; subsumes the Sprint‑7 TV floor. Same normalisation caveat. | SURVIVED |
| `rounded_parent` | True. Bites only if a stored parent is rounded after its children were derived from the exact one. | SURVIVED_WITH_CAVEAT |
| `crossover`, `entrywise_not_spectral` | True and trivial; `crossover` duplicates `admission_crossover`. | SURVIVED |
| `interaction`, `packet` | True arithmetic on receipt constants. `packet`'s field layout is unverified. | SURVIVED_WITH_CAVEAT |
| Subset‑radius formula, Max‑Cut hardness, PSD split and star example, U₂ hereditary bound | Hand‑checked: incidence identity, (k+1)/2 vs √k, Cauchy–Schwarz step. | SURVIVED |
| π/2 SDP sharpness transfer; Hadamard tightness; "no sharpest O(1) summary unless P=NP" | Upper bounds are fine. Sharpness and the machine model are informal. I could not verify citation [2]'s manuscript number. | SURVIVED_WITH_CAVEAT |
| v4 P/N/E admission rule | Sound and hereditary. Query‑dependent, unimplemented, capacity cost unmeasured. | SURVIVED_WITH_CAVEAT |
| Autoregressive path formula, KL identity, sharp range bound | Re‑derived the optimum t* and the w²/8 limit. | SURVIVED |
| FP64 2⁶⁰ lock witness | Correct but out of regime; the BF16 witness in 2b is in regime. | SURVIVED_WITH_CAVEAT |
| C‑S1 allocation optimum (13101 / 3703) | Arithmetic correct; the distortion model is stipulated. | SURVIVED_WITH_CAVEAT |
| β(r) frontier and the .49/.48 examples | Rechecked. | SURVIVED |
| C‑S5 break‑even length | Algebra correct. Ignores dense‑cost dominance and caching. | SURVIVED_WITH_CAVEAT |
| `[PROVED]` tags on derivations, test outcomes and bibliography | The repository defines `[PROVED]` as kernel‑checked. The test script prints "[PROVED]" over assertions such as `bool(1)==bool(2)` and `.5 != 1/3`. | **REFUTED** (labelling) |
| Hash match, 178 tests, engine reproduction | Testimony. Astra did not rebuild the seven Mathlib modules. | Unverifiable |

Conjectures refuted along the way, by counterexamples I re‑checked:

- **C‑S2 floor ∝ g_inf·‖Δz‖∞:** refuted by letting support mass go to 0.
- **C‑S2 "unconditional per‑step zero drift":** refuted by `prefix_mixture`.
- **C‑S2 FP bound:** refuted in 2b.
- **C‑S3 "classifier AUC upper‑bounds TV":** backwards. A classifier gives a lower bound.
- **C‑S5 mutual information as order parameter:** refuted by the swapped‑lexicon example.

---

## Attack 5 — Top five Python‑to‑Lean gaps

1. **`data_plane.py`: contributions and integer semantics.**
   - Lean uses a fixed `f : I → ℤ` with exact receipts. The runtime uses query‑ and route‑dependent float features quantised by `round(x·2^q)`.
   - A debit recomputed on a different device or reduction order can differ by one LSB.
   - int64 is asymmetric, wraps silently in NumPy, and the block‑norm guard is not hereditary.
   - Stale and double debits are not modelled.
2. **`lemma_cpp.py` and `hf_wrapper.py`: precision of the lock.**
   - Lean works in ℝ. The lock is validated offline in FP64; logits are served in BF16/FP32.
   - Missing from the model: `logsumexp` stabilisation, the dtype cast at the hook, downstream top‑k/temperature processors, and KV‑cache changes to the "matching prefix".
3. **`router.py`: scores and assumptions.**
   - Lean uses ℤ/ℕ scores and an `Exchangeable` hypothesis. The runtime uses float BGE‑M3 scores and adversarial inputs.
   - Branch‑and‑bound bounds computed in floats can false‑prune by an ulp. Zero disagreements in 200 queries bounds the rate only below 1.5%.
   - The veto lemma assumes `vetoCount > 0`, which is exactly what a hijack defeats.
4. **`silicon.py`: limbs and transport.**
   - Lean uses unbounded `Int` trees and an abstract `rneBits`. The runtime uses int64 CUDA tensors, FP32/BF16‑to‑limb decomposition (subnormals, −0, Inf/NaN), and shared block exponents.
   - Replay is data‑dependent, and no NCCL path was ever exercised.
5. **`audit_ledger.py`: crash and trust model.**
   - Lean has enumerated crash phases, a `validDigest : Bool` oracle and a collision‑free `hash` hypothesis.
   - The runtime has real fsync/rename ordering, arbitrary torn offsets, and an HMAC key on the same disk as the data.
   - `Nat` veto counters saturate on double decrement, and Python concurrency is modelled as sequential.

---

## Attack 6 — Promotion table

Every PROMOTE is conditional on a local Stage‑C compile with captured `#print axioms` output.

| Item | Verdict | Required action |
|---|---|---|
| `AbelianBank` core, `foldBank_*`, instances | FIX_AND_REVERIFY | Add `I → M` and `BitVec 64` instances. Derive at least 3 existing lemmas as corollaries. Delete the TTT/NeuroGenesis/BnB/C* claims. State the mod‑2⁶⁴ and context‑free caveats. |
| `safety_zero_absorbs_all_updates` | REJECT_DROP | Tautology and duplicate. |
| `exact_excision_closed_iff_split_pos_neg`, helper lemmas, `splitBudget_le_symL1…` | PROMOTE_TO_LEAN_CORE | Relabel "1‑D scalar". Remove "genuinely new" and "O(1)", or add an erase lemma. |
| `splitBudget_pointwise_minimal` | REJECT_DROP | Restatement. |
| §2.2 swap of symL1 for `splitBudget` in GESB‑Z | REJECT_DROP | Refuted by the 8‑row bank. |
| `monotone_interval_soundness` | FIX_AND_REVERIFY | Derive `interval_iff` and the E5 window certificate from it, or relabel as a helper. Delete "MUST round outward". |
| `conservative_rounding_preserves_supermartingale` | FIX_AND_REVERIFY | Replace with a Ville theorem for a rounded tree against stored parents. |
| `exact_decoder_iff_fiber_constant` | FIX_AND_REVERIFY | Replace with `fiber_on_image`. Cite `survivor_factorization`. |
| `fiber_collision_impossibility` | REJECT_DROP | Use the existing `ring_no_inverse`. |
| `discrete_tv_acceptance_floor(_sharp)` | FIX_AND_REVERIFY | Rename to positive excess. Add the Nodup and equal‑total lemma linking it to TV. Fold under `roc_line`. |
| `tvPosMass_zero_of_eq`, `zero_cue_rag_indistinguishable` | REJECT_DROP | Congruence, mislabelled. |
| Grand theorem and witness | REJECT_DROP | Independent conjunction; partial witness. |
| Astra `Action.*`, `fiber_on_image` | PROMOTE_TO_LEAN_CORE | Add a `ContinualTTT.transitions` instance. |
| Astra box family, `grid_iff`, `safe_block`, `roc_line`, `roc_attained` | PROMOTE_TO_LEAN_CORE | State the unconstrained‑row and normalisation caveats. |
| Astra `Gauge.*` | FIX_AND_REVERIFY | Add a concrete instance. |
| Astra `Edge` family, `prefix_mixture`, `cancellation_path` | FIX_AND_REVERIFY | Formalise the two‑step chain itself, not its arithmetic. |
| Astra `deletion_breaks_block` | FIX_AND_REVERIFY | Bind to engine constants and attach an engine receipt. |
| Astra `interaction`, `packet`, `crossover`, `rounded_parent`, `entrywise_not_spectral` | REJECT_DROP | Keep as test vectors, not counted theorems. |
| Astra v4 P/N/E rule | FIX_AND_REVERIFY | Resolve query dependence, implement, and measure admit rate on the 15‑task bank. |
| Astra prose derivations | FIX_AND_REVERIFY | Retag as derived, not `[PROVED]`. Formalise before citing as proved. |
| S1 as a "surprise" | REJECT_DROP | Four‑ and five‑example net flips. |
| C‑S1 | HOLD_FOR_WAVE4_SILICON | Needs about 11k+ paired items and a feasible packet format. |
| C‑S2 (floor, FP bound, unconditional invariance) | REJECT_DROP | All three refuted. |
| C‑S2 salvage (same‑prefix invariance and KL identity) | FIX_AND_REVERIFY | Lean chain proof, plus a BF16/FP32 measurement on the serving path. |
| C‑S3 | FIX_AND_REVERIFY, then HOLD | Use β(r). A ±3 pp tolerance is tighter than the ±3.6 pp sampling interval on 34/300. |
| C‑S4 | HOLD_FOR_WAVE4_SILICON | Needs a fused kernel, real NCCL and an adversarial replay distribution. Drop the 300 GB/s figure. |
| C‑S5 | REJECT_DROP as stated | A matched S3 experiment with a prefix‑cached baseline and measured K=50 quality may be held. |
| Walls F1, F2 | FIX_AND_REVERIFY | F1: use the frontier, not the slope‑1 line. F2: exhibit a concrete KV collision. |
| Walls F3–F6 | Keep as `[OBSTRUCTION]` | Not `[PROVED]` by this module. F6 is an evidence gap, not an impossibility. |

The "HOLD_FOR_WAVE4" rows in practice need a new wave: the Wave 4 receipts in the bundle contain none of the required experiments.