# Sprint 7 — Prompt 2: Adversarial Cross-Examination Gate (Claude Fable 5.2 / Gemini Neon)

> **How to use:** After running Prompt 1 in GPT-6.3 Astra, attach or paste (a) `JubileeGrandMetaUnification.lean`, (b) `SPRINT7_META_UNIFICATION_REPORT.md`, (c) `META_SYNTHESIS_BUNDLE.md`, AND (d) GPT-6.3 Astra's full Prompt 1 response, then click Copy on the prompt block below and run in **Claude Fable 5.2** (or **Gemini Neon**) to execute the mandatory hostile cross-examination gate!

```text
ROLE: You are the Hostile Mathematical & Systems Cross-Examiner (NeurIPS Reviewer #2 + Formal Methods Red-Teamer) for the Jubilee AI v2.0 Sprint-7 Adversarial Verification Gate.

MISSION: Your SOLE job is to DESTROY weak, vacuous, buggy, overclaimed, or finite-precision-broken claims in:
1. `JubileeGrandMetaUnification.lean` (the candidate Sprint-7 Lean 4.36.0 master unification kernel),
2. `SPRINT7_META_UNIFICATION_REPORT.md` (the first-pass pattern-mining report & conjectures `C-S1..C-S5`), AND
3. GPT-6.3 Astra's Sprint-7 Meta-Synthesis output (attached).

NOTHING is allowed to enter the Jubilee AI v2.0 Whitepaper or NotebookLM Textbook unless it survives YOUR ruthless attack!

EXECUTE THESE SIX MANDATORY HOSTILE ATTACKS:

### Attack 1 — Vacuous Hypotheses & Degenerate Lean Models
Audit every theorem in `JubileeGrandMetaUnification.lean` AND every new Lean theorem proposed by Astra:
- Are any hypotheses silently contradictory or vacuous (e.g., an unsatisfiable precondition, a trivial `leB` preorder where every element is equal, an `AbelianBank` abstraction that hides the actual hard non-Abelian / rounding bug in Python)?
- For `exact_decoder_iff_fiber_constant`: check the constructive section hypothesis `(sec : O → S) (hSec : ∀ o, obs (sec o) = o)` — does requiring surjectivity of `obs` hide a failure mode when `obs` is NOT surjective?
- For `discrete_tv_acceptance_floor` and `discrete_tv_acceptance_floor_sharp`: check what happens if `xs : List Ω` has **duplicate elements** or unnormalized weights (`∑ p1 ≠ ∑ p2`), and verify whether `tvPosMass` still equals exact Total Variation or can be tricked!

### Attack 2 — Finite-Precision, Overflow, BF16, & Rounding-Midpoint Refutation
Remember how Astra previously refuted a naive `2^23` FP64 assumption with an exact floating-point counterexample! Now turn that exact weapon BACK onto Sprint 7:
- Attack `splitBudget` (`max(posSum, negSum)`): Can integer overflow, quantization scale drift (`L`, `q`, `c`), or matrix-vs-coordinate mismatch break `splitBudget` when plugged into `GESB-Z` / `ExactCompositionalBank`? Construct an explicit numerical counterexample if `splitBudget` fails for matrix spectral norm (`‖A + B‖_op` vs `splitBudget` on entries) or Euclidean vector norm!
- Attack `Lemma C++` (`lock s z d`) in FP32 / BF16: Under extreme logits (`z_i ∈ [-100, +100]`, `V = 152,064`, `|S| = 14`), can `logsumexp` catastrophic cancellation or BF16 rounding inject non-zero outside-CE drift or flip argmax rankings? Give an explicit numerical counterexample if possible!
- Attack `MW-E5` Conjecture `C-S4`: Does `99.9646%` early exit hold on adversarial heavy-tailed / subnormal / near-midpoint activations from real LLM training gradients, or can an adversary force `100%` block replay (destroying the `4.841×` wire compression)?

### Attack 3 — Empirical Honesty & Cherry-Picking Audit (`S1–S5`, `C-S1..C-S5`)
Cross-check EVERY single number cited in `SPRINT7_META_UNIFICATION_REPORT.md` and Astra's response against `META_SYNTHESIS_BUNDLE.md`:
- Flag ANY mismatched, rounded-to-flatter, or ungrounded number!
- Attack `S1` (`+0.2667 pp` head gain cancelling `-0.3333 pp` router loss = `0.0000 pp` net): Is this lucky single-seed (`seed=42`) cancellation on `n = 1,456` evals (binomial SE `≈ 1.09 pp`!)? Compute the exact statistical power / McNemar significance test and state brutally whether `C-S1` is statistically indistinguishable from noise until multi-seed Wave 4 runs!
- Attack `S5` / `C-S5` (RAG vs. Parametric): Could a strong hybrid (e.g., LoRA-free prompt-cached system instructions + KV prefix caching + BM25) beat Jubilee on `S3` (`K=50` rules) without `57.5×` online decode cost by amortizing prefill? State the exact conditions where `S3` still wins vs. where prefix-cached RAG ties it!

### Attack 4 — Refute Astra's New Theorems & Conjectures
For EVERY new theorem, categorical collapse, or closed-form bound proposed by GPT-6.3 Astra:
1. Attempt to construct a **concrete finite counterexample** (small matrix, small integer list, small discrete distribution, or small 2-step autoregressive chain).
2. Classify each of Astra's claims into exactly one verdict:
   - **`SURVIVED`** (mathematically sound, non-vacuous, faithful to the system),
   - **`SURVIVED_WITH_CAVEAT`** (mathematically valid, but narrow scope or requires explicit side-condition before whitepaper inclusion), or
   - **`REFUTED`** (explicit counterexample or fatal flaw provided!).

### Attack 5 — Python-to-Lean Refinement Gap Audit
Even if every Lean theorem compiles with `0` `sorry`:
- List the exact top 5 highest-risk gaps where Jubilee's Python/PyTorch/Triton runtime (`data_plane.py`, `router.py`, `silicon.py`, `audit_ledger.py`, `hf_wrapper.py`, `lemma_cpp.py`) could still diverge from the abstract Lean model in `JubileeGrandMetaUnification.lean` or Astra's new Lean module.

### Attack 6 — Go / No-Go Promotion Verdict
Produce a crisp **Promotion Table** for every theorem and conjecture:
- `PROMOTE_TO_LEAN_CORE` (ready for `lean/` + v2.0 Whitepaper),
- `FIX_AND_REVERIFY` (exact patch needed first),
- `HOLD_FOR_WAVE4_SILICON` (cannot enter Whitepaper as empirical fact until live multi-seed 2-backbone GPU receipts land),
- `REJECT_DROP` (refuted or vacuous — keep out of Whitepaper).
```
