I'm starting a hostile audit of the materials, beginning with the Lean file JubileeGrandMetaUnification.lean. I want to check each theorem for vacuous hypotheses or degenerate models, starting with the `AbelianBank` class and its axioms: zero, add, neg, and the group laws.

I'm checking that the `Int` instance satisfies the abelian group axioms, and that the `Int.add_right_neg` lemma name still exists in this Lean version. I can't compile it here, so I'll flag that as unverified. The docstring claims the class covers many different structures, but the only instances I see are `Int` and products, with no function-space or vector instance.

I'm noting that int64 with wrapping arithmetic is also an abelian group, namely Z/2^64, so the `AbelianBank` axioms hold there too. That means Hot==Cold agreement would survive overflow, since both sides wrap identically and the receipts would show zero mismatches even when both are wrong. I'm flagging that as a real gap: the certification can't detect wrap errors.

Next I'm going through the remaining candidates in the audit: the Continual-TTT model has a non-Abelian tree and coupled transitions, so it can't be an abelian group sum, and the NeuroGenesis LiveBank is a keyed list with filtering rather than a group sum, so claiming it fits `AbelianBank` is a stretch. The BM25 counters are integers and fit the abelian structure, but its `read` step involves a log, which sits outside the group laws.

I'm checking the hot-excise theorem next: the hot path subtracts the fold over exactly the items that `del` selects, so the receipt only matches if the same contribution function `f` is used on both sides. I'm also wondering whether duplicate items or an item not actually in `xs` could be debited, which would break the match without any error showing.

I'm checking the safety-zero theorem now: when the veto count is positive, serving returns nothing, so any update leaves the served result unchanged. The remaining question is whether the `read` parameter does any real work in these theorems or is just decoration.

The safety-zero claim looks tautological: the veto count is a separate Nat held fixed, so the theorem only says a constant branch stays constant. Worse, an absorbing element inside a group would force triviality, so the veto can't sit inside AbelianBank as the report describes.

I'm noting that a group with an absorbing zero is forced to be trivial, so a veto can't live inside the group as an absorbing element. What I'm really looking at is a product of a counter and a readout, and the counter is a Nat, which has no negation.

Since the counter uses truncated subtraction, a double excision of the same veto could saturate at zero and silently remove two vetoes. I'll need idempotent receipts to rule that out.

I'm checking the exact-excision theorem now: the claim that all sublists stay within budget B is equivalent to the sum of positive parts being at most B, since the extreme absolute sums are exactly the positive and negative totals. I'm treating that equivalence as a known fact, though I'm marking it as possibly significant rather than routine.

Next I'm checking whether omega can handle the `natAbs` casts in the forward direction of the split-budget equivalence, since the proof depends on that.

I'm looking at `splitBudget_pointwise_minimal`, where the budget function `g` only ever gets applied to `xs`, so `g xs` is effectively just a number. That makes the theorem a restatement of the forward direction of the iff, with the function argument adding nothing.

I'm checking whether the `splitBudget_pointwise_minimal` hypothesis actually says anything beyond the definition of the maximum. If it does not, the theorem is exact but trivial, since any bound that covers all sublists must already be at least the true max.

I'm checking whether the int64 budget guard really covers what the system needs: the asymmetric range and the base offset matter, not just a symmetric bound on the sum. I'm also noting that the per-coordinate guard doesn't control the block's squared sum, which is what Astra's deletion example is probing.

I'm checking the per-coordinate numbers against the int64 cap: seven rows of energy come to about 1.0e18 and the full-sum norm to about 3.6e18, both under 2^62.

I'm checking the block-energy numbers against the cap: six rows give 12a², which is under the cap, yet the runtime still reports a "block energy" error. So the check must be on the full block norm N = ‖Z‖² rather than on the per-row energy, and I'm working out whether that matches the Lean inequalities.

I'm checking the block guard against the 7-row example: splitBudget admits the six-positive-one-negative case that symL1 would also admit, but two negative copies push symL1 over the cap while splitBudget still passes. So neither bound makes the block check hereditary under deletion.

Next I'm checking whether `monotone_interval_soundness` holds for arbitrary relations: `leA` and `leB` aren't required to be preorders, and I'm noting that `leB` is antisymmetric. With `f` monotone and `lo ≤ exact ≤ hi`, `lo ≤ mid ≤ hi`, I want to confirm the conclusion about `f exact` being pinned down when `f lo = f hi`.

I'm checking the proof step by step: rewriting `f hi` to `f lo` in both `h2` and `h4` using the pinch equality, then applying antisymmetry to get `f exact = f lo`. I'm now working on the matching step for `f mid`.

I'm checking the remaining rewrite step, where `rw [← hPinch] at h2 h4` swaps `f hi` for `f lo`, and I don't expect the motive to break. I also want to note that `leA` is an arbitrary relation, so the theorem needs no reflexivity or transitivity, and I'm testing whether the degenerate case where `leB` is always true still forces a meaningful result.

The key issue with the monotone-enclosure claim is that the theorem assumes the enclosure `lo ≤ exact ≤ hi` and monotonicity of `f` as hypotheses, which is where the real difficulty lies in practice. Whether the computed bounds actually enclose the exact value depends on floating-point error analysis the theorem never touches. Round-to-nearest is itself monotone, so the report's claim that it violates monotone enclosure doesn't follow from this lemma.

I'm noting that the theorem carries no necessity direction, so it can't back the report's claim that conservative outward rounding is mandatory; rounding 1.25 to nearest still decides the comparison with 3 correctly. The stated generality over "any antisymmetric preorder" is also off, since the proof never uses a preorder. Next I'm checking whether this lemma could bear the load of the upward-slack bound in `directed_upward_cert_sound`, which is a quantitative claim about relative error that `monotone_interval_soundness` doesn't touch.

I'm noting that `interval_iff` in the Maxwell module is a full biconditional over the whole interval, while the new theorem only yields one direction at a single midpoint, so it's weaker rather than a stronger replacement. The "collapsing ~22 lemmas" claim doesn't hold, since those lemmas carry the real arithmetic content that this result never touches. I'm also checking `conservative_rounding_preserves_sup` next.

I'm checking whether `conservative_rounding_preserves_supermartingale` holds when the parent is itself rounded, since the fairness of the children then depends on which parent value is used. I'm also looking at what `cap` means in `SevenPillars.ville_tree`.

I'm checking whether the supermartingale lemma composes across levels: if each child is computed from the rounded parent and rounded down, the fairness bound against that parent still holds, so the multi-step claim only needs each step to use the implemented parent.

I'm checking whether the supermartingale claim holds across levels, and noting that the docstring's "strictly" overstates a conclusion that is only `≤`. I also want to flag that "zero Type-I inflation" isn't proven by this lemma; it would need Ville's inequality and the commit-before-reveal assumptions. On the float side, the log-wealth accumulation depends on how `log1p` behaves near -1, which I still need to check.

I'm checking whether the libm error bound actually supports the one-ulp downward step: if the computed log1p is within one ulp of the true value, stepping down by one ulp stays below it, but only if the library guarantees that bound. I also want to confirm the direction of rounding for negative log increments, since rounding toward zero would inflate wealth.

I'm now looking at the surjectivity question in `exact_decoder_iff_fiber_constant`: the forward direction holds without any section, while the reverse direction needs one to construct the decoder. If `obs` isn't surjective, I still need a default output for unrealized observations, so the equivalence depends on whether `Y` is inhabited.

I'm checking the claim that the iff breaks only when S and Y are both empty while O is nonempty: with no target values, no decoder can exist, so that's the one failure case. The impossibility direction doesn't need the section, so it stands. What the section really supplies is a constructive way to build the decoder, which is the part that would matter computationally.

I'm noting that the enclosing theorem only matters for realistic channels if the observation map is surjective, which hashes and quantized snapshots never are. Restricting the codomain to the image, as with a `fiber_on_image` choice, would make the equivalence applicable, though the existence direction then needs a constructive representative for each observation.

I'm confirming that `fiber_on_image` typechecks: the left-to-right direction builds the decoder from the chosen representative, and the right-to-left direction uses the hypothesis on that representative to match the goal function. The remaining question is whether the unified theorem actually carries the weight of the several walls it's supposed to cover.

I'm seeing that the new master theorems largely duplicate results already in the corpus, namely `ring_no_inverse`, which is the same fiber-collision impossibility, along with `survivor_factorization` and the collision obstruction lemmas.

I'm checking whether the `ring_no_inverse` lemma is the same statement as `fiber_collision_impossibility`, and it appears to be. I'm also noting that `all_subsets_safe` already covers the sublist-budget claim, so the Sprint-7 deterministic part is largely re-proving existing Tier 2 results rather than compressing them.

I'm comparing the remaining candidate duplicates against existing corpus theorems: the foldBank excision rebuild, the conservative supermartingale and betting lemmas, and the orphan and variation floor results. The veto priority statement is where I've stopped reading, so I'll treat it as unchecked for now.

I'm checking whether the compression claim holds up: the Sprint-7 module adds 31 theorems and removes none, so the count goes up rather than down. I also notice the report says about 55 lemmas were compressed, but nothing in Lean actually re-derives an existing lemma as a corollary of the new master theorems. I'm now looking at `p1_hot_eq_cold` in V1Capstone, which talks about a projection over a cold log plus an excision, and it doesn't look like an instance of the unified statement.

I'm checking whether the keyed first-enrollment lookup with tombstones behaves like an Abelian fold, and it doesn't: first-writer-wins lookup isn't commutative and needs Nodup for permutation invariance. The sorted-insert and canonical-table permutation lemmas are canonical-form arguments rather than group arguments. `brute_perm` relies on max with a tie-break, which is commutative and idempotent but has no inverses, so it can't be cancellative.

I'm checking whether the routing argmax and the C* tombstone G-Set joins fit the AbelianBank framework at all. Max and idempotent joins have no inverses, so they can't be cancellative, which means the claimed unification misses the audit and routing layers, the same ones where Wave 1 failed.

I'm checking the discrete TV acceptance floor: the claim is that the acceptance mass under one distribution is bounded by its mass under the other plus a truncated-subtraction total variation term, which holds termwise even with duplicates in the list. I'm still weighing whether the multiplicity weighting means the masses aren't true distribution masses over the outcome space.

I'm noting that the discrete TV floor holds termwise even with duplicates, but the quantity it bounds is no longer a true total variation: duplicates multiply the masses, and if the list misses part of the support both sides are only partial sums.

I'm checking the discrete TV floor with unequal sample counts: when the two distributions have different totals, the positive-excess term stops measuring total variation. For identical distributions scaled by 2, the bound still certifies a positive TV of 1/2, so it is true but loose.

I'm working through the discrete TV bound with unequal sample counts. If the first distribution has more samples, the positive-excess term can make the bound look like a real separation even when the two underlying distributions are identical, so the rates don't actually get tighter. With fewer samples on the first side, the term drops to zero and the inequality can look stronger than the underlying masses justify.

I'm checking whether `zero_cue_rag_indistinguishable` says anything beyond congruence: it assumes the two distributions agree pointwise, so the equal sums follow directly, and the "Zero-Cue RAG Impossibility" label just restates that.

I'm now checking whether the discrete TV statement is engine-agnostic. If the query carries no information about the ID, no decision rule reading only the query can separate the two cases, whether that rule is parametric or RAG. So the theorem can't support a claim that RAG fails while parametric dominates in S1; where the parametric side wins is only when the behavior applies unconditionally, and RAG with an always-included prompt wins there too.

I'm checking the discrete TV sharp bound, which is equality at the threshold where the acceptance set is the points where p2 falls below p1. The termwise check works in both branches, but calling it Neyman–Pearson is misleading, since it only hits the slope-1 point where the gap equals total variation and not the full frontier at a given recall. The report's floor claim leans on this sharp version, and I'm noting that it needs that qualification.

I'm checking the two-point counterexample to see whether the floor is sharp at a fixed recall. With P=(1,0) and Q=(½,½), a recall of 0.98 forces a bleed of 0.49, while the total-variation line only gives 0.48, so the floor isn't attained there. The second example with P=(½,½,0) and Q=(0,½,½) is where I was cut off, so I'm still checking it.

I'm checking the C-S3 claim that TV is below 0.85, which is an ungrounded number not in the bundle. The arithmetic says 98% recall with at most 2% bleed needs TV of at least 0.96, so any TV under 0.96 already rules that out. I also note that a held-out classifier's AUC gives only a lower bound on TV, not an upper one.

I'm checking the orphan-bleed floor against the report's F1 claim, which relies on the sibling-wise TV bound, and noticing that the measured 34/300 comes from a union over all surviving siblings, so a pairwise two-distribution theorem doesn't predict it directly.

I'm checking the orphan-to-base count, 266 of 300, which leaves 34 non-base cases, about 11.3%. Next I'm looking at the unification theorem, which is just four independent lemmas conjoined, with no shared variables, so it doesn't actually unify anything. The monotone interval and deterministic fiber results aren't in it at all, and Law 3 only appears through a trivial Nat lemma.

I'm checking the witness's last conjunct by hand: the acceptance mass is 98 under one side and 40 under the other, and the truncated-subtraction term gives 58, so the bound is tight at 98. Both totals are 100. Next I want to see whether `by decide` can evaluate the `splitBudget` comparison, since the recursion and Int operations may hit a recursion-depth limit even on small literals.

Still checking the `foldBank_partition` proof's cons case, working through the `simp only` step to see whether the filtered-out branch reduces cleanly before the `rw` with the induction hypothesis.

I'm checking the `foldBank_partition` cons case and whether `simp only` with the `hd` hypothesis reduces the filter cleanly. After that, rewriting with the induction hypothesis and `add_left_comm` should close the goal.

I'm checking whether the `simp only` step reduces the lambda `(fun i => !(del i))` cleanly once `hd` rewrites `del i` to `false`, so the filter collapses as expected.

I'm now looking at the `AbelianBank` instance for `Int`, which is exact mathematical integers rather than `Int64`. Wrapping `Int64` would also form an Abelian group, so the theorem would still apply, meaning `Hot == Cold` holds even after overflow. That would make zero-mismatch receipts blind to overflow bugs, since both sides wrap identically. The same concern applies to floats, where `(a+b)-a` need not equal `b`.

I'm checking the floating-point case next: a Float-typed bank can break the group laws, since rounding makes (a+b)−a differ from b. For example, in FP64, 2^53 + 1 rounds back to 2^53, so subtracting 2^53 gives 0 instead of 1, and the same failure shows up in FP32 and bf16.

Now I'm checking the Float case of the group laws, then looking at whether the decoder-iff-fiber-constant result maps cleanly onto the stateless full-disk rollback wall. The Lean model defines no disks, so that mapping is a modeling assertion rather than something the theorem verifies. I'm also noting the bounded-state non-cancellative TTT impossibility, which reads as fine, and starting on the wall F2 claim about a prefix token leaving the window.

I'm checking Astra's eviction counterexample, where a state keeping only the last token leaves the target fiber-constant, so eviction alone doesn't make excision impossible. In a real sliding-window transformer, though, the retained KV entries were computed attending to the evicted token, and removing it would mean recomputing them from a prefix that's gone, so the target usually isn't fiber-constant there.

I'm noting that the F2 and F3 walls are marked [PROVED], but the general theorem only applies under hypotheses that no KV-cache model in the file discharges, so that label overstates what's established. Some other modules do have concrete instances, like `oldest_evicted` and `ring_no_inverse`, which I still need to check. Next I'm starting on the second attack, which is about finite-state claims.

Next I'm checking the finite-precision side of the splitBudget logic, specifically whether the int64 accumulators could overflow before any guard runs. The Lean version uses unbounded Nat, so the Python implementation needs a checked addition against remaining capacity rather than a plain sum.

I'm checking the int64 budget logic now: per-skill caps keep the accumulators well inside range, but the 2^62 limit lets a base-plus-pending sum exceed 2^63 − 1 and wrap, so I need a checked addition against remaining capacity.

I'm working through the int8 analogy to show how an asymmetric base can make the split-budget check admit a state that the symmetric symL1 guard would reject, or the reverse.

Now I'm checking the INT64_MIN edge case in the finite-precision path: taking an absolute value of the most negative int64 can't be represented, so it wraps back to a negative number. That would make a negSum computed via abs look smaller than it is, and the budget guard would pass when it shouldn't. The symL1 guard seems exposed to the same wraparound.

I'm checking the quantization step now: if values are scaled by 2^16 and rounded, the float-to-int conversion is exact only for small magnitudes, and the tie-breaking rule may differ from what the Lean model assumes. The same quantized value has to be reproduced at enrollment and at debit, or the budget accounting drifts.

I'm checking the matrix-versus-coordinate mismatch next: the per-entry split budget can stay within bounds while the operator norm of the whole matrix grows, since all-ones entries give a norm of 2 despite each entry's budget being 1.

Now I'm testing the matrix case, where the per-entry budget can stay within bounds while the spectral norm grows. An all-ones matrix has every entry at the cap of 1, yet its operator norm is n, so the entrywise check tells us nothing about the norm.

I'm checking whether the entrywise budget says anything about the spectral norm. Each entry is capped at 1, so a subset's entries stay in [−1, 1], but the operator norm of a d×d all-ones matrix can reach d, so the scalar entry check alone doesn't bound it. The Frobenius bound is what would keep it sound, and I'm noting that a hereditary failure would need some scalar norm-level split that isn't defined here.

I'm checking whether the per-coordinate sign totals determine the worst-case subset norm, and they don't: the rows ±(1,1) and ±(1,−1) versus (2,2) and (−2,−2) share the same positive and negative totals, yet their maximal subset norms differ, 2 versus 2√2.

I'm working out a Euclidean counterexample: if each coordinate is only checked against a per-coordinate budget B, a vector like (B, B) has norm B√2, so the squared norm can exceed the cap C by a factor that grows with dimension.

I'm checking the matrix case against the entrywise budget: with A = [[0,1],[1,0]] and B = [[1,0],[0,−1]], each has spectral norm 1 while A + B has spectral norm √2, so entry caps alone don't pin the spectral norm. I'm also checking Astra's claim that the row [1,1] applied to [1,1] shows the entrywise check fails for the operator norm, since the operator norm of [1,1] is √2, which exceeds 1.

I'm working out the eigenvalues of the summed positive parts: each A_i⁺ is a rank-one projector onto (e0+e_i)/√2, so the top eigenvalue of P comes from the Gram matrix of those unit vectors, with off-diagonal inner products of 1/2.

I'm checking the hereditary bound for the U₂ estimate: removing a vector of norm t from the set should give a smaller bound, with (k−1) vectors and energy E−t², which I still need to verify against the original.

I'm checking the Cauchy–Schwarz step that keeps the hereditary bound valid after deleting a vector of norm t. Then I'm verifying the SDP relaxation's sign-vector reformulation, where the s₀ = +1 case recovers the subset sum, before applying Nesterov's π/2 bound.

I'm checking the Nesterov π/2 step and the norm factor √(π/2), then noting that the sharpness claim depends on external literature I can't fully verify here, so I'll mark it as a caveat rather than a confirmed result.

I'm checking the Max-Cut reduction next: with oriented incidence columns, the squared norm of Dx for an indicator vector counts the cut edges, so the maximum subset norm squared is the max-cut value, which is NP-hard in the variable dimension.

I'm trying to pin down why a single polynomial-time scheme can't be exact everywhere: each hard-coded scheme only covers one finite multiset, so a pointwise-least scheme being exact on all of them would amount to solving the NP-hard problem.

I'm noting that the fixed-dimension case is actually polynomial: enumerating the zonotope's O(K^{d-1}) vertices gives the exact maximum subset norm, so an exact scheme does exist there, though not as an O(1) incremental summary. That means the obstruction has to rest on the incremental constant-work requirement and on varying dimension, not on fixed-dimension hardness.

I'm checking whether the minimum over infinitely many hard-coded schemes could itself be a polynomial-time scheme, since that is where the argument has to be careful about the class of schemes involved. If the cost is measured jointly in the number of vectors and the dimension, an exact pointwise-least scheme would solve the NP-hard problem, so the obstruction holds without relying on the fixed-dimension case.

I'm checking the lemma about the tilt on the subset S: I shift the logits there by a constant so the total partition stays the same, and the logits outside S are left alone. In exact arithmetic the outside probabilities don't change, but I'm now wondering whether that still holds in FP32 and BF16.

I'm checking the FP32 version of the lock next: the shift on the support set is applied to logits that are already rounded, so the constant can carry its own rounding error into the partition.

I'm checking the FP64 version of the lock with an extreme-logit case: the shift on the support set lands in rounding error and leaves the new logit at 0, so the outside probabilities move by about 0.55 nats. That case uses edits of 2^60, which sits outside the stated regime, so I still need to test it with z_i in [−100, 100], V = 152,064, and |S| = 14 under FP32 and BF16.

I'm now working through a concrete FP32 case: the support logits sit near magnitude 100, where the spacing between representable values is about 7.6e-6, so the rounding error on each shifted logit is on the order of a few of those steps. That perturbs the support mass by roughly e^(±1e-5), which leaks into the outside cross-entropy at about that size. It's tiny, but far larger than the FP64 bound I had before, so I still need to check the BF16 case at the same magnitudes.

I'm now checking the BF16 case at these magnitudes: near 100 the representable spacing is 0.5, so a correction like c = −0.3 added to a support logit of 90 rounds off by about 0.2 nats. If that support token holds most of the mass, the partition shifts by roughly 0.25 nats and the outside cross-entropy drifts by a similar amount.

Next I'm checking whether a concrete BF16 example works: a constant shift d on the support set should be exactly undone by the lock in exact arithmetic, but with the support logit near 90 the rounding grid is 0.5, so the correction lands off by a visible amount.

Checking the BF16 case with two support tokens at 90: I'll try z₁ = 90 and z₂ = 90 with a non-uniform edit, d₁ = +1 and d₂ = 0, since a constant shift would be undone exactly by the lock.

I'm working out the BF16 example with two support tokens at 90, using d = (+1, 0). The correction c comes to about −0.62, which puts both shifted logits at roughly 90.38 and 89.38. Rounded to the BF16 grid of 0.5, each moves up by about 0.12, so the support mass grows by roughly 13%, and if the support dominates, the outside cross-entropy shifts by about 0.12 nats.

Next I'm checking the BF16 number format itself, since the 0.5 grid spacing near 90 depends on its exact layout of sign, exponent, and significand bits.

Checking the BF16 layout confirms the 0.5 spacing near 90, so 90.38 rounds up to 90.5 and 89.38 rounds to 89.5. Next I'm seeing whether that rounding can flip the argmax between a support token and an outside token.

I'm checking whether rounding can produce a strict argmax flip: since the outside logits also sit on the BF16 grid, rounding the support logit can at most create a tie, not a strict reversal.

I'm checking whether rounding could flip the argmax within FP32 as well, where the spacing near 90 is small enough that a locked support logit and an outside logit could end up almost equal. I'm weighing whether to build an explicit FP32 example of absorption, even though the exact bit patterns are hard to work out by hand.

I'm working through a single-token case in FP32, where the lock might not undo the edit exactly because the rounding of z + d and the subtraction of the correction can leave residual error.

I'm working through whether the FP32 case at magnitude 100 gives a similar absorption error: the lock's rounding leaves the restored logit off by up to about 2^-18, which is a few millionths of a nat on the outside cross-entropy. I'm also checking the BF16 analog with the same edit, where the correction rounds to the 0.5 grid.

I'm working through a BF16 example with z = 1.25 and d = 99, where the sum 100.25 sits exactly halfway between two representable values, so I'm checking which way round-to-even goes.

I'm working through a BF16 example with z = 1.25 and d = 99, where the sum 100.25 lands exactly halfway between representable values, so I'm checking which way round-to-even goes and what that does to the restored logit.

I'm checking the BF16 version of the lock with two support tokens at 90 and d = (1, 0), since all the inputs are exactly representable and only the lock arithmetic rounds. I'm working out how the log-sum-exp terms round on the 0.5 grid near 90.

I'm recomputing the BF16 version of the lock with both logits at 90 and d = (1, 0), rounding each log-sum-exp to the 0.5 grid. That gives c = −1.0 and restored logits of (90, 89), a deflation of about 0.38 nats compared with the ideal values, so the outside cross-entropy shifts by roughly that much.

I'm now checking the mixed-precision variant, where the log-sum-exp terms are computed in FP32 and only the logits are stored in BF16. Recomputing the constants, I get a correction of about −0.62, which pushes the ideal logits to roughly 90.38 and 89.38.

I'm checking the BF16 rounding once more, with the support logits at 90 and the correction about −0.62 in exact arithmetic. If each log-sum-exp is rounded to the 0.5 grid first, the correction becomes −1.0, which deflates the outside cross-entropy by about 0.38 nats. If the correction is computed in FP32 and only the logits are stored in BF16, the drift is about 0.12 nats. Either way the outside tokens see a shift of at least 0.12 nats, and since the outside tokens are many, that matters.

I'm noticing the reported value 7.105427357601002e-15 is exactly 2^-47, which is one float64 ulp for numbers in the 32–64 range. That suggests the check ran in float64 on CPU rather than in the BF16 or FP32 serving path, which would mean it missed the rounding effects I've been working through.

I'm noticing the Wave 4 stage 4 run uses a 19,381-byte packet rather than the 32,671 bytes in Wave 3, and its max outside CE drift is exactly 0.0 with zero spread across seeds. That points to a different, deterministic configuration, so I'll flag it for a closer look along with the `dixon_64_time_s` value of 0.0218.

I'm checking the FP64 bound the report cites, 16·u₆₄·log|S|, against its own receipt for |S| = 14. That works out to about 4.7e-15, which is smaller than the observed 7.1e-15, so the report's conjectured bound doesn't hold on its own numbers.

I'm checking the stated bound against the Wave 3 receipt. With u = 2^-53 the bound gives about 4.7e-15, which is below the observed 7.1e-15, so the conjecture fails on its own numbers. If u is instead taken as 2^-52 the bound would hold, so the result depends on that definition. Either way, a bound that ignores the logit magnitude can't be right, since the absolute error scales with the ulp of the logits.

I'm noting that a naive `exp` in FP32 overflows well before the ±100 logit range ends, since e^100 exceeds the float32 maximum and turns into inf. Then log(inf) − log(inf) gives NaN, so the lock would corrupt every support logit. The fix is to compute the mass with a max-shifted logsumexp.

I'm checking the underflow case too: with every support logit near −100, e^{−100} falls into the subnormal range of FP32, where only a few bits survive, so the mass and the correction c could carry relative errors of around 2%. If the GPU flushes subnormals to zero, the mass goes to zero entirely and the result changes again.

I'm looking at catastrophic cancellation inside the logsumexp itself: both terms sit near 100, so the absolute error is about one float32 ulp there (roughly 7.6e-6), whatever the size of the correction. That's acceptable. I'm also checking whether rounding could flip the argmax, which would need gaps below about 1.5e-5 nats, so it's rare, though adversarially constructible.

I'm checking the full-vocabulary logZ in FP32, where summing 152,064 terms could accumulate a relative error near 9e-3 in the worst case, though pairwise summation should shrink that, and I want to confirm the before and after drift uses the same accumulation order.

I'm now checking the early-exit condition for the MW-E5 run, where 5646 of 5648 cases stop early. The test asks whether rounding the low and high ends of the interval around the high-part sum gives the same result, and I'm considering whether an adversary could place the exact sums near a rounding midpoint to force the slower replay path.

I'm working out how many elements each block covers: 1,445,888 divided by 5,648 blocks comes to exactly 256. So a block replays if any one of its 256 elements fails the window certificate, and only two blocks actually replayed, which puts the element-level failure rate at roughly 1.4e-6 at minimum.

I'm working out the cost side of the early-exit failure: if a block replays whenever any one of its 256 elements fails, even a small share of poisoned elements could force every block to replay, which would make the compression worse than the plain fallback.

I'm now checking whether the early-exit certificate can be forced to fail for ordinary inputs, such as sums of 8 BF16 values where exact ties are common. If the output precision is BF16, a tie between two neighbouring values would trigger the replay path in almost every block.

I'm checking whether the window certificate can be fooled by exact ties. With BF16 inputs of similar exponent, the exact sum picks up a few extra bits, so a tie lands on a dropped-bits pattern of exactly 100 fairly often. If the radius is a worst-case bound rather than the actual residual, a center sitting exactly on a rounding midpoint would make the two rounded endpoints disagree and force a replay.

I'm working out how big the window is relative to the rounding grid: with the high part keeping 47 bits and the result rounded to FP32, the per-element chance of a boundary landing inside the window comes to about 2e-6 on random data, and I'm going to see what that implies for 1.4 million elements.

I'm checking the expected count of window failures: with a per-element chance of about 1.9e-6 across roughly 1.45 million elements, that's about 2.8 expected failures, which matches the two replayed blocks I observed.

I'm working out what the 2^-19 per-element rate implies under cancellation: if the eight leaves sum to something roughly 2^19 times smaller than the largest leaf, the window covers nearly every result, so replay becomes close to certain. I'm checking whether TP all-reduce in LLM activations produces that kind of cancellation often enough to matter.

I'm checking whether the partial sums of the TP all-reduce can cancel heavily enough that the result's rounding grid shrinks relative to the certificate's radius. I'm also wondering if the high-part truncation depends on a per-block scale tied to the largest exponent among the leaves.

I'm checking whether a shared exponent across each 256-element block could push the low-order leaf bits outside the 47-bit window, which would make the certificate rely on its radius rather than exact residuals. I'm also looking at how heavy-tailed leaf magnitudes would change the failure rate.

I'm checking whether a per-block shared exponent could leave small elements with too few bits inside the 47-bit window, so their certificate would have to rely on the worst-case radius and fail.

I'm checking how an outlier in a block changes the picture: an element roughly a million times smaller than its block's largest value would fail the window check almost every time. So a single large activation next to typical small ones could force that whole block to replay.

I'm working out the case of a massive activation, where one element is about 10^4 times its typical neighbours. Under the per-block shared exponent, small elements in that block get truncated, so each one fails the window check with roughly 1% probability, and across 255 small elements the block replays about 92% of the time. Whether this matters depends on how often such outliers land in the same block.

I'm checking how the radius is defined and whether the dirty flag triggers for exact multiples, so zero-valued elements come out exact. Subnormal values sitting beside normal ones in the same block have their low bits fall below the window, and their tiny sums would likely fail the certificate, so a block mixing them would probably replay.

I'm checking whether a single poisoned element per 256-element block could force every block to replay, which would be roughly 0.39% of the tensor. I'm considering setting the leaves so the exact sum lands on a tie midpoint for the FP32 output.

I'm checking whether a tiny extra term just below the window can make the certificate fail. A value like 2^-60 would be dropped from the high part and leave the residual dirty, so the tie between 1 and 1+2^-23 would no longer be resolved exactly.

I'm working out how an adversary could force a replay on every block: one element with a large value sets the window, and a nonzero residual below the window makes the midpoint case fail. That means even a few poisoned leaves per block could push the replay rate to 100%, so the 99.96% success rate depends on the workload and carries no worst-case guarantee.

I'm working through what the replay rate implies for the claim: in the worst case the early exit drops to 0%, so the wire cost would rise to about 48 bytes per element, roughly 1.21 times the MW-E4 baseline. I also see a timing problem, since a data-dependent replay makes latency and wire bytes depend on tensor contents, which cuts against the timing-channel hardening story. I still need to check my inference about the per-block shared exponent and the radius formula against the bundle constants, since the 2113-byte block size is the only evidence I have for it.

I'm checking the wire-byte arithmetic against the Wave 3 figure: the 2113-byte block works out to 8.25 bytes per element, so the 8.2624 logged for Wave 3 would only fit if two replayed blocks added their extra bytes on top.

I'm checking the wire-byte arithmetic against the Wave 3 figure of 8.2624 bytes per element, testing whether replayed blocks with different extra payloads could account for the gap.

I'm checking the wire-byte arithmetic on the replay case: the Wave 3 figure of 8.2624 fits if each replayed block adds 6144 extra bytes, which is three more int64 lanes per element, so a replayed block costs about 32.25 bytes per element. Under full replay, that puts the worst case at roughly 8.25 plus 24 bytes per element.

I'm checking the worst-case compression: with the replay adding 24 bytes per element, the full-replay cost is about 32.25 bytes per element, which is roughly 1.24 times compression against the 40-byte MW-E4 baseline rather than 4.84. I'm also confirming the 6144-byte extra per replayed block against the Wave 3 figure. Next I'm comparing the Wave 4 wire bytes, which match 2113/256 exactly with zero variance across seeds, against Wave 3, where two blocks replayed, and asking whether the seeds actually vary the replay behaviour.

I'm checking the report's wire-delta estimate: at 32.25 bytes per element under full replay the saving shrinks to about 1.24×, and I'm testing the 45.9 MB per-ring-step figure against the element count and link speed.

I'm checking the Astra figure for the fused path: 45.9 MB over 0.15 ms gives about 306 GB/s, but that 0.15 ms compute budget is assumed, not measured, since no fused kernel exists yet. I also note that for a p-rank ring all-reduce, per-rank traffic is 2(p−1)/p × N × b, not N × Δb per step.

I'm now comparing the timing figures across the two waves: E5 went from 29.03 ms in Wave 3 to 17.05 ms in Wave 4, while E4 moved from 17.01 ms to 32.26 ms because its layout changed. So the claimed 1.89× speedup holds only against the slower Layout-B baseline, not the original E4 at about 17 ms, where E5 is roughly tied.

I'm checking the layout-B baseline for the E4 timings: the fastest measured E4 runs (16.71 ms in Wave 2, 17.01 ms in Wave 3) are about equal to or faster than E5 at 17.05 ms in Wave 4. So E5 only looks 1.89× faster because it's compared against the slower Layout-B variant, and against the best E4 it is at parity. I'm also noting that the 173×–328× slowdown figures divide Wave 4 times by a native 0.0983 ms measured in Wave 2, which is a cross-wave comparison.

I'm noticing that the CRUCIBLE-08 row still cites the 29.03 ms eager figure from Wave 3, which is stale next to the 17.05 ms Wave 4 number, and the bundle's Wall F5/F6 text repeats that old value. I also want to check whether the Layout-B E4 kernel is really Triton, since the Wave 4 log calls it a make_fx single-graph CUDA path at 32 ms.

I'm checking whether there's actually a Triton kernel behind the Layout-B MW-E4 numbers: the Stage 4 label points to lemma_cpp_dixon and Stage 5 to the layout-B run, and the F6 text asks for a fused Triton kernel as if none exists yet, which clashes with the CRUCIBLE-08 row claiming one passed with 0 mismatches.

I'm moving on to the number audit, checking the executive summary's module and theorem totals against the per-tier sums in the bundle.

I'm adding up the per-tier module and theorem counts to check the executive summary's totals, and both sums come out to the stated figures. Tier 2 adds up to 53, and 434 plus 53 gives the 487 public count.

I'm adding up the line counts across the modules to check the total, and they come to 12,652. I'm also tallying the definition counts in the same pass.

I'm adding up the definition counts per file and the totals come to 460, matching the tallies I had. I'm also checking the inventory entries, where NeuroGenesisReal lists 6 public theorems and 0 definitions even though those theorems use `coord`, `loss`, and `output`, so that count looks wrong.

I'm checking the definition counts against the theorems that use them: NeuroGenesisReal reports zero definitions even though its theorems rely on `coord`, `loss`, and `output`. LemmaCPlusVerified's listed defs also don't match the names its theorems reference, such as `l2Norm`, so the extractor may be missing some declarations.

I'm checking whether the regex-based inventory is missing declarations like `noncomputable def`, `opaque`, `partial def`, or `unsafe`, since that would also make the "Escape Hatches = 0" scan less reliable.

I'm checking whether the inventory's regex could be missing declarations such as `noncomputable def`, `opaque`, or `partial def`, and whether the escape-hatch scan would catch things like `sorryAx`, `native_decide`, or `@[extern]`. The Sprint-7 axiom printout only covers 14 of 31 theorems and its output isn't in the bundle, so I'm not treating the zero-escape claim as verified yet.

I'm checking the Lean file's claimed version and arXiv dates against what I can verify, and treating anything I can't confirm as unverified rather than wrong. I'm also noting that the ContinualTTTVerified `million_tree` statement is cut off in the catalog, so I can't assess it from the entry alone.

I'm checking the report's top-line claim that the eight NEG checks all pass, since the bundle only shows NEG_06 as true and the ACCEPT verdict and Ed25519 flag are what I can actually confirm.

I'm checking whether the report's claim that all eight NEG checks pass is actually backed by the bundle, since only one is visible there. I'm also noting that the signing key is a dev key, so it shows integrity but not who produced the results. Waves 1 and 2 were rejected, and I want to see whether the executive summary mentions that when it counts the stage receipts.

I'm noting that the report's stage-4 GPU label says A100-80GB, but the Wave 3 receipt records an A100-40GB, and the stage JSON doesn't name a GPU at all, so that label isn't backed by the bundle.

I'm checking the Wave 3 stage figures: the raw and compressed scores both sit at 77.8381 with no drop, and the route changes come to 56 out of 1456 evals, about 3.85%. The kill-bar and stretch-target thresholds aren't in the bundle, so I can't confirm the claim that the result clears them, and I'm also unsure of the seed since the bundle doesn't state it for this wave. Next I want to see how the macro accuracy over the 15 tasks is computed against the total eval count.

I'm working out the per-task sample sizes: fourteen tasks with 100 examples and CB with 56, which sums to the 1456 total. On a macro average across the 15 tasks, one flipped example in a 100-example task moves accuracy by about 0.0667 pp, and one in CB moves it by about 0.119 pp. Head-only's −0.267 pp works out to four net examples gained, router-only's +0.333 pp to five net examples lost, and the joint result nets to zero as the interaction term starts to come into view.

I'm working out what the 0.0667 pp step means in practice: it's exactly one example in a 100-example task. That makes the interaction term of −0.0667 pp a single flipped example, and the whole surprise reduces to a net gain of four examples for head-only, a net loss of five for router-only, and zero joint, out of 1,456.

I'm working out the significance of the head-only result with a paired McNemar test, but the net flip count alone doesn't fix the discordant pair counts. Even in the most favorable case, with all four net flips in one direction and none in the other, the exact two-sided p-value is 0.125, which isn't significant at 0.05.

I'm working out the best case for the router-only result: even if all five net losses came from one direction with no offsetting flips, the two-sided exact p-value is 0.0625, still above 0.05. With 56 routes changed, a mix of gains and losses that nets to −5 would be far less significant, around p≈0.42 if the split were 10 against 15.

I'm checking the unpaired binomial standard error for the 1,456 evals, which comes to about 1.09 pp, and the two-run difference at about 1.54 pp. Both effect sizes I'm looking at sit well within that range.

I'm estimating how much power a paired test would need to detect the head-only effect, using a discordance rate and the per-item gap. The standard error for the router-only difference comes out to roughly 0.5 pp at most, and the observed 0.33 pp is well inside that, so neither result looks significant.

I'm estimating the sample size needed for a paired test to detect these effects, which works out to roughly 11,000 to 27,000 evals, about 8 to 19 times the current 1,456. Seeds alone won't get there, since they only resample training randomness and not the test set.

I'm estimating the power of this test, which comes out to roughly 10 to 18 percent for the head-only and router-only effects given the current sample. I'm treating these as rough approximations rather than exact figures. I also want to check the Wave 4 prediction about the flip-net accuracy drop being strictly negative across all three seeds on both backbones.

I'm checking the claim that Wave 4 is still pending. The bundle already records Wave 4 as accepted, and its stage 4 receipt has no accuracy_drop field, a 19381-byte packet rather than 32 KiB, and no Llama 15-task run. So the C-S1 prediction points at an experiment the bundle doesn't show as having happened, even though the report cites Wave 4 receipts while calling those predictions still awaiting it.

I'm reading the claims about Wave 4 and noticing that the three conjectures pointing at Wave 4 stages don't match what those stages actually measure: the Stage 2 run is a router check with no RAG arm, and the Stage 4 run is a Lean/C++ lemma test rather than the Triton layout benchmark. Since none of the five conjectures were tested by Wave 4, the hold-for-Wave-4 framing doesn't hold, and a Wave 5 would be needed to test them.

I'm checking the report's "cancelling to 0.0000 pp" claim against its own numbers: +0.2667 pp and −0.3333 pp do not sum to zero, and the main effects alone net to a 0.0667 pp drop, so the joint result needs an interaction of one test example to close the gap. Next I'm turning to the S2 soundness figures, the 86,550 natural and 5,977 PGD checks, to compare them with what the bundle records.

I'm checking the S2 soundness numbers against the bundle: 86,550 natural checks and 5,977 PGD adversaries with zero violations, but K_V1_passed is false even though the violation count is zero. I also notice only 10,870 of the natural checks were admitted, so the "across 86,550" framing may overstate the coverage.

I'm checking the S2 tightness figures against the bundle: the max ratio of 1.87 and median of 1.64 match, but the 1.39 minimum and the 10.2-nat lower bound in the title don't appear there, so I'm flagging them as ungrounded. The median certificate of 22.70 nats, the 67.27 max, the 26.7% of skills under 0.50 nats, and the −0.519 pp cost all check out.

I'm checking the "10.2 nats" lower bound for the tightness range, and it doesn't hold up: the bundle's 26.7% of skills under 0.50 nats means some certificates sit below 0.5, so 10.2 can't be the minimum. I'm flagging the "10.2–67.3 nats" range and the "20×" figure as contradicted by the bundle. Next I'm moving on to the −0.519 pp accuracy delta.

I'm confirming the −0.519 pp delta from the two accuracy figures, and the 5.7×10^15 reduction is arithmetically right but meaningless, since it just reflects the floating-point floor. I also see that the 79.58 and 77.84 figures come from different subsets, and that the same system reports 76.87 in Wave 1, so the numbers don't line up cleanly across waves.

I'm comparing the Wave 2 K_L1 result at 64 KiB, where compression appears to raise accuracy by about 0.35 pp, against the wave-to-wave variation in this 15-task pipeline, which seems to run around a point or more. That spread looks larger than the 0.27 and 0.33 pp effects I'm weighing from S1, so the sign of those small deltas may not mean much.

I'm checking whether the 0.348 pp gain at 64 KiB holds up arithmetically: dividing by the 0.0667 pp per-example step doesn't land on a whole number of examples, so that figure can't be explained by a clean integer count of flips.

I'm working out the raw accuracy figures for Wave 2 against the 0.348 pp gain, testing whether some whole-number combination of flips on the 100-task and CB subsets reproduces it, and finding that a net of about +7 and −1 lands close enough to explain it.

I'm checking the S3 numbers next, beginning with the 76.87 versus 78.68 comparison, which is a 1.81 pp gap, and the BWT value of about -0.071 pp, both of which check out against the bundle.

I'm comparing the two latency figures for the same component: 0.4034 ms from the Wave 3 receipt and 0.233 ms from the Crucible row, which the report uses in its Q1 table while citing 0.4034 ms in S3. I'm flagging that the 0.233 ms number doesn't trace to any GPU receipt I can see.

I'm checking the 100% recall figure on 200 queries: the 95% lower bound works out to about 98.5%, so the perfect score is weaker evidence than it looks. The exactness claim for branch-and-bound rests on a deterministic Lean theorem rather than on these sampled queries, so it doesn't need the same statistical support.

I'm noticing that the 10k ToolRet figures in the report don't match the bundle: the 33.33% semantic R@1 is there, but the 52.00% orphan-to-base number isn't in any receipt I can see. I'm also thinking that the perfect recall and the 5.4× pruning are on easy synthetic clusters, so they say little about how branch-and-bound would behave on overlapping real tool descriptions.

I'm noticing the report's ToolRet 52% figure is labeled as bleed in the Q1 table but as orphan-to-base in the S3 text, which makes the two sections disagree. Neither label traces to anything in the bundle. I'm also looking at the 33.33% R@1, which is exactly one third and so suggests a very small sample.

I'm checking the prediction that 34 of 300 orphan queries will bleed, which works out to 11.33%, and noting that its binomial uncertainty is about ±3.6 pp, wider than the ±3 pp tolerance it's being judged against.

I'm noticing that the 30/120 adversarial hijack count is identical with the wrapper guard on and off, so the guard seems to have no effect against this attack, even though the positive control is marked as passed.

I'm noting that the v3 wrapper guard blocks nothing here, since the guard-disabled control shows the same 30/120 hijacks, and the report doesn't mention that. I'm also checking the Wave 1 order results: the accuracies are identical across orders by design, but the BWT of −0.071 pp works out to one lost example on one task averaged over 14 tasks, so it isn't zero as claimed elsewhere.

I'm checking the remaining S4 numbers now: the 8.26 bytes per element, the 4.84× compression ratio, and the 99.96% agreement (5646 of 5648) all match their receipts, with zero mismatches and 29.03 versus 17.01 as stated. I'm also noting that Lemma C+'s tightness claim is marked passed even though both of its related checks come back false.

I'm checking the Wave 4 figures: E4 at 32.256 ± 0.133 ms and E5 at 17.052 ± 0.005 ms, with the 8.2539 bytes per element and the 1.89× speedup both matching. The 4.85× wire reduction also checks out as 40 divided by 8.2539. The E5 latency dropped from 29.03 to 17.05 ms between Waves 3 and 4 with no explanation, and E4 went the other way, so whether E5 beats E4 depends on which wave's E4 number is used.

I'm checking the Wave 1 Cortex comparison next, and the "65%" figure looks like the routing accuracy rather than the task accuracy, which is 58.33%. The "100% BM25" baseline doesn't appear in the bundle's Cortex receipt, so I can't confirm that comparison. The Track 1 numbers have the same problem, with the report citing routing accuracy where the task accuracy is what the receipt shows.

I'm checking the Track 1 comparison next: the Jubilee arm ties the tuned SeqLoRA baseline at 20.0%, and that baseline has a positive BWT of +5.556. The report's 20-point margin is measured against the high-LR collapse control instead, which the report doesn't make clear.

I'm checking the Track 1 comparison against the tuned SeqLoRA baseline, which also sits at 20%, so the claimed 20-point margin only holds against the sabotaged high-LR control. I'm also noting that the Cortex early-5 retention of 46.67% sits alongside a zero-BWT claim, which works because immediate and final accuracy are the same.

I'm checking the CL-Bench numbers next: the Jubilee arm's 16.7% is 2 correct out of 12 queries, and the tuned SeqLoRA and base arms both score 0 of 12, so the sample is very small.

I'm checking the CL-Bench results: with only 12 queries per arm, the 2-of-12 Jubilee score against 0-of-12 for the baselines isn't statistically distinguishable. Routing was right on 10 of 12 queries, yet only 2 answers were correct, so the adapters are failing even when they're selected.

I'm checking the CL-Bench baselines, and both look degenerate: the tuned SeqLoRA at lr 1.5e-4 learned nothing, with 0% immediate accuracy, while the high-LR control diverged. I'm also noting the Track 1 numbers, where the 20% final accuracy is hard to judge without knowing how many items were tested.

I'm noting the alien 28-layer certificate, where the 50% to 100% jump comes from a single trainable parameter in a synthetic toy constant, so it shouldn't count as evidence for the method. The Wave 2 K_L2 recall of 0.965 failed its bar, and K_L3 uses only a synthetic 24-dimensional linear target, which is too easy to say much.

I'm checking the Wave 4 two-backbone result, where the only evidence is a Hot-equals-Cold check taking 15 to 24 seconds per backbone and there's no task accuracy on Llama. I'm also noting that the report's "384 opposite-label pairs" figure appears nowhere in the bundle.

I'm checking the energy figures from the NVML counters: the 4,139.6 J delta divided by 827.93 J per test comes to 5 tests, which matches. I'm also noting that only about 13% of the gross energy is net of idle power, so the headline "107.58 J per verified test" flatters the result.

I'm working out the energy accounting from the NVML counters: 4,139.6 J over 5 tests is consistent with the per-test figure. Subtracting idle power leaves only about 538 J of net energy, which implies the whole run took roughly 59 seconds, and the average power above idle works out to about 9 W, which seems too low for a 7B model forward pass.

I'm checking whether the GPU was really under load during Wave 4, since 4.14 kJ over about 59 seconds works out to only around 9 W above idle, which is low for 7–8B model inference. The backbone runs took 39 seconds in total, so I'm asking whether they fall inside that NVML window and whether most of that time is model loading rather than forward passes. The 17.36 GB peak VRAM fits a single 8B model in BF16, so the "live backbone" checks may amount to only a few forward passes.

Checking the energy math against the NVML totals, the 5 tests and 59-second window both reconcile. That puts the mean draw around 70 W, well under a data-center GPU's typical load, so the GPU was mostly idle across Wave 4.

I'm working out the j-per-query figure from the same NVML total, dividing the 4,139.6 J delta by the 60 queries to get the per-query cost.

I'm checking the Wave 4 query count against the NVML total, which works out to 60 queries across the whole wave. The Wave 3 stage timings are all short, from under a second up to about 10 seconds, except stage 4, which runs about 1,456 evaluations in roughly 105 seconds, probably from cached features.

I'm checking the remaining Astra figures against the bundle: the Wave 3 and Wave 4 receipts, the hot/cold logit difference, and the C-S2 median and max values, which I'm still matching up.

I'm checking the remaining Astra claims against the bundle: the C-S1 and C-S2 numbers, the C-S3 retrieval counts, and the C-S4 figures, which I'm still matching up.

I'm checking the remaining Astra figures against the bundle, including the C-S4 replay counts and Wave 4 means, and confirming the C-S5 routing and final accuracy numbers. I'm also verifying that 57.5² is 3306.25, and I'm comparing the FLOPs ratio of 31,654× against that square to see whether it matches the claimed scaling.

I'm checking the FLOPs ratio of 31,654× against the 57.5× length increase. The exponent works out to about 2.56, which is more than quadratic and doesn't fit a plain prefill comparison, so the two sides are probably measuring different things.

I'm checking Astra's claim that the 20 source hashes match the bundle's 16-hex prefixes, and that the test suites passed locally. I have no logs for those runs, so I'm treating them as testimony rather than evidence. I'm also noting that the Mathlib-backed baseline files are next in the report.

I'm now looking at the Mathlib-backed baseline files, which Astra didn't recompile, so that half of the proof stays unverified by an outside party. I also see that every paragraph, including bibliography entries and pen-and-paper derivations, is tagged [PROVED], even though the report defines that tag as kernel-checked in Lean.

I'm moving on to Astra's theorems now, checking each Lean statement for correctness and vacuity and whether the description matches the code. I'm starting with the `Action` structure and the `debit_iff` equivalence, and checking the forward direction first.

I'm checking the reverse direction of the commutation condition now, tracing how the sequenced actions rewrite through the `seq` lemma and the `last` hypothesis until both sides match.

I'm checking the reverse direction of the commutation condition by rewriting the action through the `commute` step, so the goal reduces to the reordered form.

I'm checking that `rw [commute]` rewrites only the left-hand side and doesn't match anything on the right, so the goal reduces cleanly to `A.run s b = A.run s b` and closes by rfl. The theorem then says that a debit is possible exactly when the action is left-invertible and commutes with every suffix action on all states, not just reachable ones.

I'm checking the remaining theorems, starting with `fold_append`. The nil case closes by simp with the left-identity lemma, and the cons case closes by simp with the inductive hypothesis and associativity. Next I'm looking at `tree_lift`, which says that pruning by `keep` and then reducing equals folding over the filtered word, and I'm checking the leaf case first.

I'm checking the `tree_lift` and `two_lifts` theorems now. The tree case reduces cleanly, and for `two_lifts` I'm rewriting the left-hand side through the `before`, `tree_lift`, `cut`, and `fold_append` steps, then applying the sequencing lemma repeatedly to push the undo through the nested runs.

I'm tracing the rewrite steps for `two_lifts`: the first `A.seq` rewrite will match the outer `join` on the left-hand side, and I still need to work out which of the remaining `A.seq` instances the second rewrite will hit.

I'm checking the `span` theorem next, which takes a word split into three parts and applies `two_lifts` to the middle block, so I'm noting which hypotheses it needs to discharge.

I'm checking the `span` step's `before` goal, where the reduction of the word splits as `(u ++ d) ++ v` and `fold_append` gives the nested joins I need.

I'm checking the `comm` hypothesis, which requires the erased block's action to commute with every state and every suffix. That makes the debit criterion apply only when that block acts centrally, so for the non-Abelian Bool transitions it fails and the theorem just confirms the tree cut. I'm treating `span` as a narrow result, since it follows directly from the debit criterion.

I'm noting that the "no global commutativity" caveat matters in practice, since any deletable block has to be central. Next I'm checking the Gauge structure, where the scale map makes the action free, and I'm starting to trace how `restore` recovers the original state.

I'm checking that `normalize_orbit` holds: rewriting with `homogeneous`, the sequencing lemma, and `restore` should turn the right side into `run x g`, so the two sides match.

I'm checking the `normalize_orbit` proof's final step: after unfolding `norm`, I'll rewrite the left side's inner run with `eq`, then cancel the inverse-scale pair with the sequencing lemma and idle to close the goal by rfl.

I'm checking how the `arg 2` selector lands in the conv block, working out which explicit argument of `Action.run` holds the inner `run x g` term so the `eq` rewrite hits the right place.

I'm working out which explicit argument of `A.run` the `arg 2` selector lands on, and so far it looks like the first state argument, `A.run x g`. I expect the `eq` rewrite to replace that term with the right-hand side of `eq`, which still contains `A.run x g` but should be fine since the motive is computed before the substitution.

Checking that the rewrite closes the goal: after `← A.seq` and cancellation, the left side collapses to `A.norm x`, and I'm working out how the right side lines up with it.

I'm checking whether `rw [← A.seq]` could hit the wrong instance, but the outermost `run` is the only nested match, so it lands where I want. I also need to know whether `rw` will close the remaining `norm x = run x (inv (scale x))` goal on its own with `rfl` after `idle`.

I'm checking that `rw` won't already close the goal by rfl before the trailing `rfl`, since `norm` isn't reducible, so the explicit `rfl` is still needed. I'm also noting that I can't verify compilation here and will flag that, and I'm starting on the `protected_iff` direction where the forward witness is built from the inverse scale and the target's scale.

I'm checking that the `unique_scale` identity holds, rewriting the target with `h` so the inverse-scale term cancels against the `back` law. The remaining piece is the `join` reassociation, which should reduce the goal to the identity element.

I'm checking that the proof of `normalize_orbit` closes after the `eq` rewrite, with the inverse-scale pair cancelling so the left side reduces to `A.norm x`. Next I'm confirming that `Gauge` is not vacuous, since `scale` being equivariant should be satisfiable by examples like G acting on itself, or the positive-scaling case on denominators and numerators. I'm working out whether the softmax parametrization fits the same pattern as well.

I'm weighing the remaining caveats: the Lean file certifies the abstract group-action structure but builds no concrete instance, so non-vacuity isn't checked by the kernel, and the link to softmax or RMSNorm is only prose. I'm also noting that floating-point scaling isn't exactly invertible, so the exact-inverse requirement only holds in idealized arithmetic. Next I'm checking the Box section, starting with `pos` and `neg` as sums of the positive and negative parts, and how `enclosed` follows for sublists.

I'm checking the `enclosed` lemma's inductive cases next: for `cons`, adding an element only widens the upper bound via `pos`, and omega should close the inequalities once the `toNat` facts are in view. For `cons_cons`, the element can be bounded on both sides using `a ≤ a.toNat` and the negated counterpart, and I'm verifying the `List.sum` simp lemmas are available in core.

Checking the Lean list-sum facts used in the Box section: `List.sum` is in core, and `List.sum_cons` and `List.sum_nil` are simp lemmas that should close the empty-list case. Next I'm looking at how the `P`, `N`, and `total` helpers and the squared-norm definitions are set up.

I'm checking how `box_sound` follows from the sublist bound, using `List.Sublist.map` to push the per-coordinate projection through. I also want to confirm that `corner` and `other` pick the right endpoint in each coordinate, so the realized point lands on the correct face of the box.

I'm checking that the corner and other points realize the bounds: for each coordinate the positive part comes out as p_i and the negative part as n_i. Next I'm confirming that the attained norm equals radiusSq, since each coordinate's absolute value is the max of p_i and n_i. Then I'm moving on to the `box_minimal` statement, which takes an arbitrary safety function `g`.

Checking the box-minimality proof next, where the sublist witness for `[corner] ⊑ [corner, other]` needs the right constructor name in Lean 4 core, since I'm not sure it's still `cons₂`.

I'm checking whether the `Sublist` constructor in current Lean core is still named `cons₂` or has been renamed to `cons_cons`, since the Sprint-7 file and the Astra proof both use `cons_cons`.

I'm noting that I couldn't compile the file myself, so I'll flag the Lean version question and check the remaining statements by hand. The `g` here depends only on the sign totals, which makes minimality real content, unlike the pointwise version in Sprint-7. The open question is whether per-skill caps on the rows would change the corner construction.

I'm noting that the box-exactness statement is an iff, so the bound is tight in both directions. I'm also starting to look at how `energy` sums squared coordinates across the rows, and what `energy_sub` needs to say about that sum.

I'm checking the `deletion_breaks_block` arithmetic, which holds as pure number inequalities over large values, so `decide` should handle it. What the theorem establishes is arithmetic only, with no link to the engine's code; the claim that the engine accepts the original and rejects the survivor block comes from a Python test I can't run here, so that part stays unverified.

I'm checking the `grid_iff` equivalence for the base case, where the grid value is zero and m must satisfy both m ≤ 0 and m²·n ≤ rhs. Next I'm working through the successor case, where the grid moves up to k+1 once (k+1)²·n fits under rhs.

I'm checking the successor case of `grid_iff` against the fit condition, and confirming that m ≤ k+1 with m not fitting forces m ≤ k. Next I'm moving to `safe_block`, comparing the energy and normSq bounds on the sublist ys against the cap.

Checking the grid-based attenuation next: the scale factor m is computed from the whole surviving set's norm and energy, so it shifts whenever a sibling is removed. That's intended, since the hot and cold paths both recompute it the same way.

I'm checking the v4 admission rule against the hereditary property: P, N, and E only shrink under deletion, so every subset stays safe. The rule is conservative, though. Six aligned rows of (4096, 4096) give a radiusSq of 72a², which exceeds C, so that configuration is rejected even though the exact check might allow part of it.

I'm weighing whether the v4 box bound might be too loose for the admission rule. For orthogonal-sign rows it can overestimate the squared norm by up to a factor of d, so blocks with a real worst-case norm well under the cap could still get rejected. That would mean a capacity loss compared with the symL1-based check, which only looks at the current state.

I'm weighing whether the v4 admission rule is too conservative, so I'd want to measure the admit rate on the real 15-task bank before adopting it. Then I'm checking Astra's Cauchy–Schwarz bound for the v3 rule, where a subset's norm squared stays under 127 times the energy cap, so it remains hereditary.

Next I'm checking the edge and trajectory section, where each edge carries an inside flag and a pair of counts, and the weight of a list is the product of the per-edge values. I'm confirming that the weight splits cleanly into the inside and outside parts, and that outside edges in a locked list contribute equal positive weights on both sides.

I'm checking the `trajectory_iff` proof, where a `rw` on `split_weight` might also rewrite the filtered-list term on the right side of the iff, so I'm tracing which instances the pattern actually matches.

I'm checking how `rw [split_weight Edge.q]` picks its match, since the goal has `weight Edge.q` both on its own and inside the filtered list, and the first match found determines which instance gets rewritten.

I'm working through the `rw` rewrite order: the left side of the iff is visited before the right, so the `Edge.q` match should land on the full weight first. I'm then checking that rewriting the outside factor with `← eq` turns the goal into an equality whose two sides differ only by the positive outside weight.

Checking the prefix-mixture arithmetic next, where the two weighted sums are compared to confirm the stated values.

I'm checking the prefix-mixture example numerically: the first-token weights give 16 and 18 on the two sides. Then I'm working through the second-step probability of the outside token, where the same-prefix conditionals should stay unchanged under both laws.

I'm checking the prefix-mixture numbers at the second step: the outside token's marginal probability comes out to 16/32 under the original law and 18/32 under the other, even though each per-prefix conditional is unchanged. That refutes the report's claim that the per-step drift stays at zero for unconditional probabilities, so that prediction is rejected as written.

I'm checking the `cancellation_path` example: with two inside edges and one outside edge, both paths weigh 24, yet the first inside steps differ, so equal path weights don't imply equal stepwise weights. Next I'm working through the ROC lemma, where the excess term is a truncated subtraction, and I'm checking each term to see whether the inequality holds pointwise.

I'm checking whether omega can handle the nonlinear products in the ROC line proof, since `v * p i` and `u * q i` are products of two variables. I'm unsure whether it treats them as atoms or fails outright, so that step stays unverified.

I'm confirming that omega treats the non-linear products as atoms, so the ROC line proof goes through once the Nat.mul_add distribution is applied. I'm also noting that the list of indices may contain duplicates, so the bound still holds for all supporting lines of the ROC region.

I'm checking the rounded-parent case next: the arithmetic holds, but the children are (1,1) while the parent rounds down to 0, so the scenario may not model children actually derived from the rounded parent.

I'm considering whether the Sprint-7 claim is actually refuted, since the lemma about a fixed exact cap still holds. What looks broken is the docstring's process-level statement about local downward rounding, but only for an implementation that rounds a node after its children were already computed from it. If children are derived from the stored, rounded parent, fairness still holds against that parent, so the counterexample only bites in that specific ordering.

I'm checking the reload case in Astra's scope repair, which is somewhat artificial but still worth flagging as a scope caveat. The crossover lemma with the extra-bandwidth term is just omega arithmetic: the inequality rearranges cleanly into the subtraction form.

I'm marking the `interaction` arithmetic (0 − (−2667) − 3333 = −666) as correct but trivial, and I'm rejecting it as Lean-core material: hard-coding measured receipts as a theorem inflates the count and goes stale whenever the numbers change. I'm now starting the `packet` example, which is cut off at the opening parenthesis.

I'm checking the packet byte total by hand: the sum comes to 32,671, which matches the existing `qwen7bJointPacketBytes 14 25 25` theorem, and the per-term divisions by 8 stay within their bounds.

I'm checking the packet byte allocation next: the 7 rows at 1792 bytes each match 3584 dims at 4 bits, and the full breakdown sums to 15,964 for the fixed overhead, consistent with the earlier total.

I'm confirming the byte split: the fixed overhead is 15,964 bytes, the two scalar groups take 13,025 and 3,682, and together they hit the 32,671 total. At equal per-scalar sensitivity, the optimal allocation is roughly 13,101 and 3,703 bytes, which is essentially the current split, leaving only about 97 spare bytes.

I'm now checking the proposed head-precision reallocation against the packet layout: reducing the four head rows by one bit saves only 1792 bytes, which falls short of the 2 KiB the report asks for. Getting the full saving means also shrinking the seven shared rows, and those touch the router too. So under the current format, the prediction is infeasible as written, provided Astra's packet reading holds.

I'm checking the rate-distortion model for the packet split, where distortion falls off as 2^(−16B/n) per scalar group. I'm setting up the Lagrangian for the head and router bit budgets under the fixed total C, to see whether the optimum sits near the current split.

I'm checking Astra's KL decomposition, which writes the divergence as a sum over steps of expected weighted log-ratio terms, and I'm going through whether the per-step terms match the stated form.

I'm checking the KL decomposition's per-step term: on the support set the log-ratio reduces to a negative shift by the normalizer, which makes the expectation equal to a times the gap between the log-normalizer and the expected exponent tilt. I'm now testing whether the sharp bound on that gap, the maximum of log-moment-generating minus mean over a bounded interval, is attained by two-point distributions, starting with the family that puts mass t at the top of the interval.

I'm checking the sharp bound's two-point extremal case, confirming the optimal mass gives the expression I expected, and comparing its small-width expansion against the Hoeffding w²/8 term.

I'm checking the Langevin-style bound against the oscillation condition, then verifying the outside cross-entropy change stays within log(1 − a + a·e^{±r}) whenever each logit shift is bounded by r. Taking the base support mass toward zero makes that outside change vanish, so the claimed floor proportional to the infinity-norm of the support shift doesn't hold in that regime.

Checking the FP64 size-only counterexample now: with logits at 1 and edits of size 2^60, the +1 is lost to rounding, so the correction comes out to exactly 2^60 minus 2^60, which is 0.

I'm verifying the FP64 size-only example: the +1 is absorbed at magnitude 2^60, so the result is 0 on the support, and the resulting error log((2+e)/(3e)) ≈ −0.547 checks out. I'm also checking that the ±100 range errors around 1e-14 are consistent with the observed 7.1e-15, and I'm now looking at whether that value is exactly 2^-47.

I'm checking the RMSNorm compensation: padding the input to the larger dimension D scales the normalizer by √(d/D), so the gain has to be scaled by the same factor to cancel it out.

I'm checking the FP rounding point: for the "byte-identical" outputs to hold, the width ratio would need to be a power of 4. I'm also noting that the receipt's zero drift likely comes from the closed gate rather than from width compensation. Then I'm moving on to the Hadamard sharpness claim for the box bound.

I'm checking the entrywise bound on the matrix: since the absolute values of the entries are dominated by the nonnegative matrix B, the operator norm of the matrix is at most that of B, which keeps the claimed two-sided estimate in play.

I'm working through the corner-selection argument for the entrywise bound: picking random signs for the rows and columns and choosing each matrix entry to be either the positive or the negative corner, so the expected bilinear score comes out as the average of the positive and negative parts, which should give the lower bound of half the operator norm of B.

Now I'm checking the "every serving bank is Abelian" claim, which fails because the reset operations don't commute. Next is the 64-leaf full-span erase, where I want to test whether the bookkeeping really stays within the O(s log T) bound the report claims.

I'm checking whether the O(s log T) complexity claim for the audit-forest excision holds up against the session code, which seems to scale with the number of erased positions instead. I'm noting that the bundle only reports one measurement at T=68, so there's no scaling evidence to support an asymptotic claim, and I'm flagging it as HOLD until the bound is restated or tested at multiple sizes.

I'm checking the zero-failure bounds next, using 1 − α^{1/n} for the Wave 3 query counts: about 1.5% for 200 BnB queries, about 11.7% for the 0/24 KV mismatches, and so on for the other zero-failure tallies.

I'm checking the per-session failure bound, and the 11.7% figure holds if the sessions are independent draws. Next I'm verifying the break-even quadratic for the C-S5 cost model, solving for m and confirming the positive root. Then I'm confirming the ring all-reduce stage count, and about to probe whether the status labels overstate what was actually proved.

I'm checking whether the Lean file's theorems really verify the claims they are named for. Several of them, like `interaction` and `packet`, just pin down empirical constants, and others such as `prefix_mixture` only confirm small arithmetic, such as 16 ≠ 18. The probabilistic model itself, with its chain, lock, and marginal, never gets formalized, so calling these "[OBSTRUCTION] kernel-checked" overstates what Lean actually established.

I'm noting that the `Gauge` and `Action` structures have no instances in the file, so their non-vacuity isn't witnessed in the kernel, unlike the other modules. I'm also checking that `box_minimal` quantifies over all rows even though the real system bounds them, and I'm verifying that the Python `mul` composition and the exhaustive `debit` check over two-state maps work as intended.

I'm checking the Python test helpers next, and a few of the checks look tautological, like the boolean comparison and the mask-count assertion, so they wouldn't catch much.

I'm now checking the test assertions that look tautological: a comparison that always holds given the samples, a parity check that is trivially true, and a set-size check about context dependence that doesn't test anything meaningful.

I'm going through the Python test assertions that are meant to check the masks and the fork logic. Several look like they don't test what they claim: the optional-stopping check only counts half the masks, the identity-matrix check is trivially true, and the lexicon check and a few arithmetic comparisons don't exercise the code under audit.

I'm checking the remaining test assertions, which look tautological: a product comparison that holds for any ordering, and a float-precision check on 2^53+1. Several of these would pass regardless of the code under audit, so the "[PROVED]" label on the finite checks is overstated. I'm also looking at the randomized norm checks, which are real but small, and at a possible bug in how the `norms()` helper builds its positive part.

I'm checking the `norms` helper next, confirming that the closure over `U` picks up the eigenvectors of `star` after the reassignment, and that the `sub` map over the six-edge masks is built correctly. Then I'm looking at the first assertion, which compares the row-wise maximum of the absolute values against B.

I'm checking the norm helper's first assertion: the max of the absolute values over the subsets should match B, and the positive-part sums should give R squared, since the optimal subset sum achieves the bound and no other subset can exceed it.

I'm checking the remaining norm assertions: the positive-part sums should be bounded by R squared, and the corner choice in the two-way split sends the leftover part to the other side depending on which of pos and neg is larger. Next I'm testing whether the rounding expectation with the arcsine term stays below R squared under the sign-vector maximum.

I'm checking the `grid_bank` helper, confirming that the integer floor formula for the largest allowed entry matches a brute-force search. I'm also verifying that the spectral norm of the scaled matrix stays within the square root of the bound, since the spectral norm is at most the Frobenius norm.

I'm checking the gauge path helper: the perturbation is applied to the first two entries and renormalized, and the sign of the exponent is confirmed. Next I'm tracing how the divergence accumulates over prefixes, weighting each KL term by its probability.

I'm verifying the gauge path helper's remaining checks: the exponent-based log identity for each perturbation sign, and the bound on the divergence term using the range of the perturbation.

I'm checking the `allocation()` helper's split function against a brute-force search over the grid, including the extreme parameter pairs like (1e-12, 1) and (1e12, 1), to see whether the clipping holds up.

I'm checking the routing cost helper against the max over subsets for several values of t, and I'm about to inspect how the ratio-based ordering picks out the subset that achieves the bound.

I'm checking the routing cost helper's split against the max over subsets for several values of t, and confirming that the ratio-based ordering picks out the subset achieving the bound.

I'm confirming the remaining exact-float comparisons in the routing check, and they hold. I'm also flagging the tautological `(1 - (1 - .05**(1/100)))**100` identity, and noting that the `engine()` check depends on the repo rather than being self-contained.

Now I'm checking Astra's claim (g): the C+ statistic is an upper certificate on one protocol, while the locked statistic is measured on another, so their ratio isn't a causal reduction. The 40.8144 to 7.11e-15 drop is within a single protocol, and only the 20× to 135× comparison crosses protocols. Next I'm turning to (h), the F4 claim that worst regret on this pair is at least 1/4, attained at 1/2, by minimizing the larger of the two losses a² and (a−1)².

I'm checking Astra's claim (i), that reaching .98 recall with a .98 fallback forces TV to be at least .96, and (j), that the split is bounded by the symmetric L1 quantity within a factor of two. I'm also noting that the "no dimension-free ratio" claim in (k) holds, and confirming that the positive-part construction for U_psd, which lists P and −N, matches the stated summaries.

I'm checking the remaining claims in the list: the Kernel safety result and the deletion narrative about the column guard. I'm confirming that each stated property matches what the code actually establishes.

I'm checking the deletion example: with six positive and two negative copies of the vector, the symmetric L1 guard rejects the block, but a split-budget guard would admit it. Deleting the two negatives then pushes the squared sum past the cap, so swapping the guard would newly admit an unsafe bank. That contradicts the report's claim that the swap keeps hereditary safety intact for the block guard.

I'm weighing whether the symL1 guard is meant to protect block norms at all, since it seems aimed at int64 overflow of column sums rather than the block's squared energy, which could reach 2^63 on two coordinates and so needs its own check.

I'm working out the overflow side of the splitBudget swap, specifically whether squaring the block sum can exceed the bound B squared in the `m4_symL1_budget_guarantees` argument.

I'm checking the quantization side: if the scale or bit width changes between enrollment and excision, the stored integer state would be in mismatched units, and the Lean model doesn't capture units at all. I'm also planning to classify each of Astra's claims and try to build a counterexample for each one.

I'm testing whether the `debit_iff` statement survives a counterexample: with Bool states and a non-commuting pair, the undo-commutation check fails as expected, so no counterexample appears. I'm now checking `box_exact` with a duplicated coordinate index, and the norm counts match on both sides.

I'm checking the trajectory equivalence with zero weights inside, confirming the products agree, and then working through the ROC-attained case at u=0 and v=0, where both sides come out to zero. I'm also verifying the grid check with n=0, where the bound reduces to m ≤ k, and noting that Astra's "For N=0 use m=q" holds up.

I'm checking the remaining claims in the report, starting with the ones about sign totals and the box check, and confirming the tree-based summary cost and the Kernel result match what the code establishes. I'm also noting a likely overstatement in the hash-matching claim, which I can't verify from here, and I'm going to test whether eviction alone can rule out deletion.

I'm checking whether deleting the first token from either `abc` or `xbc` still leaves `c`, which holds for a state that only retains the last token, though that toy model ignores how real KV entries depend on the prefix. I'm also confirming that a globally surjective observation is needed for decoding, since a singleton observed as false leaves the true fiber unused and any constant target then decodes.

I'm checking the rest of Astra's list (C-S1 through C-S5), and the counterexamples there hold up: the rounding example for C-S1, the constant classifier with AUC 1/2 and TV 1 for C-S3, and the remaining items look fine. The mathematics mostly survives the audit, so the real problems are overstated status labels, some padding, engine claims I can't verify from here, and a few informal arguments that fall short of proof.

I'm checking the claimed corner formula for the Hadamard bound: each entry of a corner is either 0 or J_ij, so the corner can be written as (J + W)/2 with W a sign matrix, which is the step that would give the √d + d over 2 estimate.

I'm checking the Hadamard-style bound next, since the ratio comes out to roughly 2 for large d, and then I'm scanning Astra's lemma list for any real error rather than just presentation issues. The U₂ hereditary step and the min of two hereditary bounds both hold up, and the prefix-mass claim in F11 is essentially trivial.

I'm checking whether the Lean axioms claim holds: the proofs probably rely on propext and Quot.sound, and Classical.choice could enter through omega or simp, which seems plausible, though I'm not sure how the "0 axioms" note in the Sprint-7 header fits with that.

I'm counting the theorems named in Astra's list to confirm the total of 32. Several of them are closed-arithmetic checks that might reduce to `decide` or `omega`, and I'm starting to sort those out from the rest.

I'm tallying the theorems in the Sprint-7 file, which claims 31 public results, and I've listed the first group of eight, covering the abelian group laws and the fold lemmas, with the split-budget and sublist results still to count.

I'm tallying the remaining theorems in the Sprint-7 file, and it lands at 31 with the grand theorem and witness at the end. I notice `neg_add` is proven but never used, and that only about six of the 31 carry real content beyond the four group-axiom lemmas.

I'm checking the docstring claim that the fold is computable in O(1) incremental state, which holds for additions but needs a receipt for deletions. I'm also noting that the header names a principle that doesn't appear in the file, and I'm testing whether the edge cases with an empty sublist and a zero bound cause trouble.

I'm now looking at the Sprint-7 file itself and I don't find any outright false theorem there. The real issues are the triviality of most results, the overlap with existing theorems, parameters that don't do anything, and docstring claims that go beyond what is proved.

I'm checking whether the reported 0.000351-bit leakage is actually distinguishable from zero, since plug-in mutual-information estimators carry a positive bias that could account for a number that small.

I'm now working through the hybrid prompt-caching attack on S5. With 50 rules active, the RAG baseline inflates the prompt about 57.5 times, and per-query attention cost grows far more, while a cached static prefix would pay that cost only once.

I'm sizing the hybrid cache cost for the S5 attack: the 50 rules would be a static prefix whose KV is computed once, so the rule-heavy prompt only costs prefill once while each query's attention still scales with the full cached context.

Working out the per-token cost of one transformer layer for a 7B-class model, so I can see where attention starts to dominate the dense projections and MLP.

I'm working through the attention-versus-MLP cost split for a cached 50-rule prefix, which puts the overhead in the single-digit percent range for a few thousand tokens of rules. That is far from the 31,654× figure, which would only appear if I counted attention alone or used a degenerate baseline. I'm now checking whether a 57.5× length ratio squared would explain the larger number.

Checking the KV memory figure for the cached prefix: roughly 57 KB per token at bf16, so a 2,000-token rule prefix comes to about 115 MB, held once and shared across queries. I'm also noting that the adapter size cap is being checked against the same budget.

I'm sizing the cache-reuse case next: the 50 rules can be reused only if the same ordered set sits in front of every query, so if retrieval picks a different subset each time, the prefix changes and the cached KV stops helping.

I'm working out the deletion case next: removing one rule from the cached prefix forces recomputing the KV for everything after it, so the one-time cost is roughly half the prefix on average.

I'm weighing the deletion and order trade-offs for the cached rule prefix: a deletion costs about a second of re-prefill on an A100, while Jubilee handles it in under a millisecond, so frequent deletions favor the parametric side. I'm also noting that rule order changes the prompt, so the hybrid would need to canonicalize by ID to match the order-invariant behavior.

I'm checking whether the cost win for parametric composition holds up, since the quality side of the 50-rule comparison was never measured. The RAG cost is clear, but Jubilee's accuracy at K=50 with real adapters is still unknown, so the S3 win only holds on cost.

I'm weighing whether the injection weakness matters for S2: the system-prefix rules can be overridden by a crafted prompt, and I'm noting that Jubilee's own router showed a 25% hijack rate on its wrapper tests, so its hard gate does not clearly beat the RAG baseline here.

I'm weighing the decision boundary for the hybrid against the parametric option: the hybrid's amortized cost depends on how often the prefix is reused, and the parametric side carries a small adapter overhead per token. Since Wave 1 already shows a nonzero hijack rate, I'm treating the veto as conditional on the safety gate actually firing.

I'm now sizing the cost of the per-query routing step: Wave 1 measured about 13 ms of incremental routing time per query, against 0.4 ms for the BnB baseline, and that is above the 5 ms bar. I'm setting that against the roughly 1–2 ms of attention overhead the cached prefix would add at m = 2,000.

I'm comparing when the cached hybrid's online overhead, which is small for a few thousand prefix tokens, would undercut Jubilee's measured routing latency. The parametric approach would win on the S3 cost comparison in two cases: when the active rule subset changes per query so the prefix cache keeps missing, or when the prefix grows large enough that its attention cost becomes comparable to base compute.

I'm now comparing the conditions under which the parametric side would win on S3: when the rule subset changes per query, when the prefix gets long enough for attention to dominate, when deletions are frequent, or when many tenants each hold their own rules. I still need to check that the composed adapters match in-context quality at K=50, since that has not been measured.

I'm still checking the cost model for the cached hybrid: with a static shared rule set of a few thousand tokens and rare deletions, the attention overhead stays under about 10% of per-token compute, so cost comes out roughly even, with a likely quality edge for the hybrid. I'm also flagging that the Qwen2.5-7B dimensions I'm using (hidden 3584, intermediate 18944, 28 layers) are from memory, and I'm computing the per-layer dense multiply-accumulate counts for the projections and MLP from them.

I'm checking the per-layer cost numbers: the MLP comes to about 2.04e8 multiply-accumulates and the projections to about 2.33e8 per layer in total. Attention's pairwise term is roughly 7,168 per query-key pair, which puts the crossover near 32,500 tokens. With that, the caching case drops the 31,654× figure to about 1.06×, and an honest full-FLOPs prefill comparison lands near 59× instead.

Now I'm checking the attention-only accounting behind the 31,654× figure, which leaves out the much larger MLP cost, so the honest ratio is closer to 57–60× uncached and about 1.0–1.1× cached. I can't reproduce 31,654× from any single transformer cost model; it implies an exponent near 2.56. Next I'm moving to the fifth attack, the top refinement gaps, starting with the data plane's quantization: the exact integer receipts need to model the rounding step, so a debit has to use the byte-identical stored contribution.

I'm now looking at the data plane's quantization and exact-receipt model: the debit has to reuse the byte-identical stored contribution rather than recompute it, since rounding can differ across CUDA, CPU, and BLAS. I'm also checking the int64 edge cases, the float cast beyond 2^53, and the fact that query-dependent gates can shift which survivors route where, which breaks the fixed-`f` assumption in the Lean model.

I'm now checking whether the router's float scores, especially the BnB pruning bounds, can falsely prune a candidate by a rounding step, since the Lean theorems assume exact integer comparisons.

Next I'm checking the Lean lemma against the C++ lock: the shift is computed in FP64 on CPU, but the served model runs in BF16 on GPU, so the injected value must survive the dtype cast in the HF wrapper's logit hook. I'm also noting that top-k, temperature, and other logit processors run after that hook, which could change the autoregressive marginal.

Now I'm checking the integer-lattice assumptions against the silicon implementation: the Triton and CUDA int64 tensors versus the Lean `Tree.reduce`, the fp32-to-limb decomposition around subnormals, NaN, infinity, and negative zero, and the unpinned bf16 mismatches in the positive controls. The NCCL all-reduce is not actually exercised in this single-GPU simulation, and I need to see whether the wrap-free bound still covers it.

I'm now looking at the audit ledger's write-ahead log and high-water-mark recovery: the Lean model assumes an injective hash and atomic crash phases, while the real filesystem brings fsync ordering, torn writes, and key storage on the same disk into play.

I'm auditing the hf_wrapper.py hooks and the Hot==Cold check, which shows zero logit difference over only a couple of forward passes. I'm also weighing whether batch shape, padding, and CUDA kernel nondeterminism would break bit-exact equality, and I still need to select the final top five gaps from the list.

I'm narrowing the list to five: the contribution function's dependence on query context plus integer and float quantization in the data plane, the Lean-to-C++ floating-point and dtype cast path, the MW-E5 decomposition and missing NCCL coverage, the audit ledger's crash and hash model, and the router's float bounds and exchangeability assumptions.

Now I'm moving on to the remaining gaps: the lemma-to-C++ path, where the locked shift is computed in FP64 offline but served in BF16 online, then the router's integer scores against float embeddings and adversarial inputs, the silicon kernels against the integer trees without NCCL coverage, and the audit ledger's idealized crash and digest assumptions. I'm also noticing a "0/0 divergences" figure in the CRUCIBLE-06 results that I need to check.

I'm noting that the CRUCIBLE-06 result of "0/0 divergences across 6/6 fuzzers" has no real denominator, so it says nothing statistically. I also can't tell whether those fuzzers exercise the compiled Lean models or just a hand-translated Python reference, and the fuzz trial counts aren't reported. Even with zero observed failures, the bound stays loose, and the Sprint-7 module doesn't appear to be covered by any of the listed fuzzers.

I'm checking the test claim: "178/178 passing under `python -O -B`" could be vacuous, since `-O` strips bare `assert` statements. If the suite relies on plain asserts, those passes prove nothing, so I need to see whether the tests use unittest assertions instead.

I'm checking whether the `-O` flag undermines the 178/178 test result: under `python -O`, bare `assert` statements are stripped, so if the suite relies on them those passes mean nothing. The bundle doesn't show whether the tests use `check()`-style raises or unittest assertions, so I'll flag that as something to confirm before trusting the count. Next I'm moving to the promotion table, mapping each Sprint-7 theorem to its Astra counterpart.

Now I'm weighing the Sprint-7 file's AbelianBank lemmas, which look mathematically sound, and I'm leaning toward a fix-and-reverify verdict: add `Fin n → Int` and function-space instances, plus a finite `BitVec 64` instance that makes clear the group laws hold only modulo 2^64 and say nothing about overflow.

I'm weighing whether the Sprint-7 Abelian-bank lemmas should stay as a standalone Lean file or be folded into the existing core. The math holds, but the docstring claims reach past what they prove, so I'd lean toward fixing the framing and adding instances and corollaries rather than promoting them as they stand.

Now I'm going through the Sprint-7 lemmas one at a time. The `safety_zero_absorbs_all_updates` theorem is a tautology that duplicates `veto_priority`, so I'd reject it. The scalar excision lemmas are sound and sharp in one dimension, so they're candidates for promotion, though I need to relabel them so they don't read as new results.

Next I'm going through the splitBudget results: the pointwise-minimal lemma mostly restates the forward direction and its `g` argument does no work, so I'd drop it, while the scalar excision theorem and the trivial bound lemma are worth promoting. The §2.2 claim about swapping symL1 for splitBudget in the GESB-Z engine doesn't hold up, so I'm rejecting it and pointing the fix toward Astra's P/N/E box rule instead.

Now I'm weighing the monotone interval soundness lemma: it's correct but trivial, and it doesn't actually derive the window-certificate results the docs attribute to it, so I'd either show that derivation or drop the unification claim, and remove the "must round outward" wording. The conservative rounding supermartingale lemma is essentially a + b ≤ cap restated, close to an existing directed-bet result, and its docstring overstates what it proves.

I'm marking the standalone fiber-collision theorem as a duplicate of `ring_no_inverse` and dropping it, and I'm planning to rebuild the rounded supermartingale result as an inductive tree argument instead of a one-line bound.

I'm weighing the discrete total-variation acceptance bounds: they're sound, so I'd promote them, but I need to rename the quantity to a positive excess and add a normalization lemma tying it to the absolute-difference sum. Astra's `roc_line` already covers the unit-weight case, so I'll keep one version. The two zero-difference lemmas are redundant, so I'm rejecting them.

Now I'm sorting the Astra results: the Action.debit_iff, fold_append, tree_lift, two_lifts, and span theorems came through, so I'm considering promoting them to the Lean core. Before that, I need concrete instances tying them to ContinualTTT's transitions, and I haven't compiled them, so they don't clear the gate yet.

Next I'm going through the Astra results that carry over to the core: the debit and tree-lift theorems look promotable once they're compiled locally, while the span and two-lift results need a centrality hypothesis stated. I'm also marking the fiber-on-image theorem as the replacement for the Sprint-7 version. The Gauge lemmas need at least a toy instance over ℚ before they count as anything beyond an abstraction, and I'm checking the box and energy results in the same way.

Now I'm sorting the remaining Astra results: `box_sound`, `box_minimal`, and `box_exact` look promotable (with a caveat about unconstrained rows), and I'm tentatively marking the deletion-breaks-block arithmetic as a caveated survivor until an engine receipt confirms its constants. The grid and safe-block results duplicate `step_iff` in a Mathlib-free form, so they're promotion candidates, while the split-weight and trajectory lemmas look trivial and I still need to check them.

Now I'm sorting the remaining Astra results: `crossover` is redundant with `admission_crossover`, so I'd drop it from the core, and the `interaction` theorem depends on a hard-coded receipt, so I'm rejecting it from the Lean core as well.

Now I'm checking the Astra prose derivations, starting with the support-function formula for the subset radius and the Max-Cut hardness claim, which both look standard. The PSD split bound and star example and the U₂ and hereditary results hold up, while the SDP π/2 sharpness transfer and the informal "no sharpest polynomial O(1)" model still need caveats.

I'm checking the Astra prose derivations against the SURVIVED and SURVIVED_WITH_CAVEAT labels I've been giving them. The autoregressive KL bound and the marginal counterexample hold up, and I'm noting the FP64 2^60 case as out of regime while the BF16 one applies. The gain-only floor claim refutes the first part of C-S2, while the C-S1 allocation model needs its equal-sensitivity assumption flagged, and the β(r) ROC and C-S4 crossover results are straightforward.

I'm checking the Astra claims for anything actually refuted, and so far the evidence-based ones (hash match, 178 passing tests, the engine failure reproduction) can only count as testimony rather than survived checks. I'll look harder for a concrete contradiction before accepting any of the remaining items as solid.

I'm checking the "[PROVED]" tags against the repo's own definition, and the empirical test-pass claims carry that tag even though they can't be verified here, so that labeling is wrong. Next I'm looking at the `roc_line` docstring's claim that every nonnegative rational slope works, including the vertical and horizontal limits, and I'm tracing the u = 0 and v = 0 cases to see whether they hold.

I'm checking the remaining Astra claims one by one, starting with the one-dimensional identity that the maximum of the positive and negative totals equals half the sum of absolute values plus the absolute difference, which holds. I'm also confirming that the box-exact construction carries over to the reals, and that the softmax derivation's correction term is the unique common-support shift, which I still need to verify.

I'm checking the remaining Astra claims against the arithmetic: the softmax common-support shift comes out to c = b + log A − log A′, and the outside-probability agreement condition matches the full logit shift. I'm also confirming that the rounding example and the 57.5² = 3306.25 and 1792-byte savings figures hold up.

I'm checking the remaining Astra bounds, including the F12 one-sided confidence limit and the matrix P4 norm estimate, which holds given the stated bound on m²N.

I'm now going through the remaining Astra checks: the Kernel tree-lift note about adjoining an empty identity when only a semigroup is given, and the binary forest packing claim. The Wave 4 stage 2 routing measurements and the Wave 1 router accuracies also check out against what's stated.

Next I'm checking the Astra Lean docstring for `packet`, which claims an "actual maximum profile" that asserts engine structure I can't confirm here. I also want to test `box_minimal`'s claim of a pointwise least certificate from only two sign totals, since duplicate or block-subset coordinates could break it. Finally, the v4 admission rule seems to treat contributions as fixed per query and block, even though they depend on the query.

I'm now checking whether the v4 admission guard is really a one-time check: the Astra contributions depend on the query, so P, N and E can't be fixed per enrollment. That means the certificate would have to be re-evaluated per query at serve time, or bounded over all queries.

The hereditary guard only does real work when a contribution doesn't depend on the query. For the GESB frame coordinates, which do depend on the query, an enrollment-time admission check would need a supremum over all queries, so the v4 rule only holds for query-independent banks or when the check is redone per query.

I'm checking whether the query-dependent GESB coordinates break the v4 enrollment rule, and whether the Sprint-7 claim about storing only two per-coordinate accumulators still holds for them. Then I'll look at whether the `splitBudget` pointwise-minimality result needs anything extra, and whether a trivial `leB` preorder makes the antisymmetry-based argument vacuous.

I'm scanning the bundle's other theorem signatures for vacuity, since as a hostile reviewer I should flag any suspicious hypotheses there too, not only the ones the audit brief names.

I'm scanning the other theorem signatures for vacuity too. `positive_gradient_obstruction` is trivially true since it only refutes ε ≤ 0, so it's decorative. `p3_exact_bnb_single_coord_ub_sound` takes `(v - q) * (v - q) ≥ 0` as a hypothesis, which is always true, so it assumes its only nontrivial step rather than proving it.

I'm checking the remaining arithmetic theorems, like the cancellation lemma for the veto excision and the counting-lift facts. I notice the same n+1−1 = n identity is restated as separate theorems in several modules, which is redundant but not wrong.

I'm listing the theorem-count inflation in the bundle, where arithmetic trivia like the tight-bits lemmas and the 32671 < 32768 packet bound make up a large share of the 518 public theorems.

I'm going through the remaining theorems for trivial arithmetic and pure ring identities, like the RMSNorm zero-pad law, which is just distributivity and commutativity under a descriptive name.

I'm checking the leftover arithmetic lemmas: the Lemma C++ margin identity is just (a + c) − (b + c) = a − b, and the orphan bleed floor follows from linear inequalities. That makes the 518-theorem count look like weak evidence of verification depth, and I'm about to look at the ellipsoid tightening witness.

I'm now noting that `hot_eq_cold_bytes` is just a congruence of `hot_eq_cold` pushed through an arbitrary serializer, so it only looks like byte-level verification. The same goes for `delSHA_zero`, which holds for any `serializeHash` function, so it adds little evidence.

I'm planning how to structure the audit report, with a verdict up front and then a breakdown of each attack, keeping the length in check. I also see that the `tbik` and `foldBank` congruence results follow the same pattern as the byte-level and SHA-level theorems: they look like serialization guarantees but only push an arbitrary function through an equality. That is the extraction gap I need to flag.

Next I'm working through the numbers for the macro granularity, counting 15 tasks at 14 × 100 plus 56 to get 1456, and I'm rechecking the other derived totals before I write up the attacks.

Checking the granularity arithmetic: one example in a 100-item task is 0.0667 points of the 15-task average, and the 56-item CB task gives 47/56 = 83.93%. The interaction term works out to one unit, so the joint effect is slightly negative compared with the sum of the head-only and router gains. I'm now testing whether some combination of CB flips could account for the +0.3333 router gain.

I'm checking whether the combined flips could account for the +0.3333 router gain, which would need the CB changes to line up with the per-example unit, and the arithmetic leaves that as implausible.

Now I'm working out the significance tests for the head and router gains. A sign-test p-value is the best-case floor here: four discordant examples all going one way gives 0.125, and five gives 0.0625. More realistic discordant counts would push the router result well above conventional thresholds.

Now I'm checking the paired-test standard error for the router result: the discordant count sets it, at about 0.3 to 0.5 points for realistic splits, so both effects sit within about one standard error.

I'm working out the minimum detectable effect for the paired test: with 1,456 items and a discordance rate of about 1 to 4%, the threshold is roughly 0.7 to 1.4 points, so the 0.27 and 0.33 point effects fall well below it. Scaling that to the observed effect sizes, I'd need something like 11k to 27k examples to reliably detect them.

I'm checking the remaining stability claim: if the three-seed runs all come out negative on both backbones, that's about a 1.6% chance under a null of no effect, so the criterion works as a test, but the power is weak if the true effect is tiny. I'm also confirming the NVML figures, and the MW-E5 replay at 24 bytes per element, with a worst case of 32.25.

Checking the rounding bounds on the logical wire bytes figure, I get a value of about 6140 for the remaining term, which fits 6144 (256 × 24), so roughly 24 bytes per element looks right. I'm also weighing a per-element failure model around 2^-19, though I want to see whether the expected failure count under a uniform-phase assumption actually matches the two observed failures.

I'm checking whether the FP32 leaves fit inside the 47-bit window: with the summed result's leading bit at about s+46, the ulp is 2^(s+23), and the worst-case radius gives a per-element failure rate near 2^-19. Multiplied by about 1.45 million elements, that predicts roughly 2.8 failures, which matches the two observed. Any residuals would only show up if leaf bits fell below 2^s, and with 24-bit leaves aligned near the top of a 47-bit window, they don't.

I'm checking whether the four test regimes mix within a single block, since a block that straddles a regime boundary would have dirty leaves and could account for the two failures.

I'm weighing how to present the failure mechanism: the two observed replays could come from blocks straddling regime boundaries, but that's inference, so I'll flag it as such. Either way, the 99.96% figure seems to reflect how the synthetic test tensor is laid out rather than real robustness, so I'd ask for a per-regime replay breakdown.

Now I'm sketching an adversarial input for the replay: in each 256-element block, one element gets large and small leaves placed so the sum lands on a rounding tie and the tiny term falls below the 47-bit window.

I'm working out an adversarial input for the replay: with x = 2^24 and y = 1, the exact sum sits on a rounding tie, and a tiny term near 2^-30 flips which way it rounds. A 47-bit window would miss that term, so the certificate can't decide and the block has to replay. For the 94-bit second stage, the tiny term has to go lower, around 2^-80, which FP32 can still represent.

I'm sketching what a real poison input would look like: one element per block with a large value, a value that puts the sum on a rounding tie, and a tiny term below the window, which would force a replay in every block. I'll present that as conditional on the window semantics in the Lean signatures. I'm also asking whether gradient data could plausibly hit that dynamic range within one element or block, since that decides whether the adversarial case is realistic or just a theoretical worst case.

Now I'm checking whether gradients with dead units next to live ones can spread enough dynamic range across a 256-element block to exceed the 1-lane window, which would force replays under that scheme.

Now I'm checking whether real gradients or activations can span enough dynamic range within one 256-element block to cut low bits from the smaller leaves. A ratio above about 8.4 million to one would do it, and typical post-norm activations sit near 10^5 while massive activations can push toward 10^6, so this is borderline rather than clearly realistic.

I'm trying to construct a strict rounding flip in the all-BF16 path, since a plain tie at 90.0 doesn't settle the argmax. The support token and the outside token both land on the same BF16 value, so I need to find a setup where the rounded support logit ends up strictly below the outside one.

I'm working out a strict rounding flip, since a tie at 90.0 doesn't settle the argmax. The idea is to find z and d where the two log-sum-exp terms round in opposite directions, pushing the BF16 logit gap past half a grid step.

I'm checking whether a BF16 logit can round the wrong way with the log-sum-exp terms: one rounds down by about 0.19, and for the other I need a value near 91.26 that rounds up to 91.5. Solving for that gives a per-term shift near 0.93, but that lands on 91.0 after grid rounding, so I'm going back to the grid points around 90.5, 91.0 and 91.5 and checking LSE(91.0, 90.0) directly.

Now I'm trying a mixed support set to push the log-sum-exp below the grid point, aiming for a fractional part just under a quarter so it rounds down by the largest amount.

I'm testing a concrete case for the strict-flip question: with the support token at (90, 88.5), the BF16 log-sum-exp rounds down to 90.0, a drop of about 0.2. Shifting the logits to (91, 88.5) only moves the result by about 0.12, so that route doesn't give a large enough error.

I'm trying to get a strict flip instead of a tie: the all-BF16 path deflates the support logit by about 0.38, but an outside logit on the BF16 grid can't land strictly between the rounded and ideal support values. So I'm testing whether a larger combined rounding error, from two log-sum-exp terms rounding in opposite directions, can push the support top far enough down.

I'm testing three support tokens with z=(90,90,90) and d=(1.5,0,0), which pushes the BF16 result up to 92.0 while the ideal log-sum-exp is 91.87. The combined rounding gives an error of about −0.23, but the resulting support top lands at 90.5 with an ideal of 90.73, so no grid point falls strictly between them and this setup doesn't give a strict flip.

I'm working out whether a strict argmax flip is even possible here: the combined rounding error from the two log-sum-exp terms tops out at about 0.5, which only produces ties on a 0.5 grid, so a strict flip would need a binade crossing.

I'm reconsidering whether a strict flip is reachable here: the rounding error from the two log-sum-exp terms caps at about 0.5, which only yields ties on this grid, so the honest claim is a tie. And in a tie, PyTorch's argmax returns the first occurrence, so if the outside token has a lower index, the greedy choice changes.

I'm checking the report's C-S2 floating-point bound, `16 · u_64 · log|S|`, against the receipt's own numbers. With |S| = 14 and u = 2^-53, the bound comes out below the observed error under both natural log and log base 2, so the stated bound is already violated. With ε = 2^-52 the bound holds.

Checking the remaining numbers: the Wave 2 and Wave 3 raw baselines differ by about 0.28 points, and the Wave 1 figure is further off, so run-to-run system variation is on the same order as the effects I'm comparing.

Now I'm going through the remaining numbers in the report: the S5 figures, the 0.233 ms latency against the 0.4034 ms reference, and the A100-80GB hardware claim, all of which I'm marking as unverified. I'm also noting several other specific figures (the 1.39× ratio, the 10.2 nats, the 384 pairs, the 0.85 threshold, the 0.25 pp bar, the 8/8 result, the 52% ToolRet figure, and the BM25 100% results) that have no supporting grounding in what I've seen.

I'm checking the receipt's Dixon timing against the report's stated 22.9 ms, which doesn't match the Wave 4 mean of about 21.8 ms. That mismatch runs against the report's claim, so it's worth flagging as a minor discrepancy.

I'm checking the remaining claims in the report, including the claim that the Wave 1 results are off by a noticeable margin and the description of the F6 NVML telemetry figures. I'm also noting that the Layer-19 upper-only result comes from a synthetic certificate, and that the Wave 4 run reports all eight negative controls as passing while earlier waves recorded a kill-bar failure code.

Checking the report's Epistemic Status, I see that the Sprint-7 conjectures still read as pending Wave 4, yet Wave 4 has already run without containing those experiments. So none of them have actually been tested, and the label is a holdover that should really point to Wave 5.

I'm going through the conjecture verdicts now: C-S1 gets a hold for a redesign, since its effect is indistinguishable from noise and the head-only saving is too small to test in this packet format. I'm also marking the Sprint-7 conjecture C-S2 as refuted, because its floating-point bound is already violated by the report's own receipt.

I'm now assessing the C-S4 conjecture, which I'm putting on hold because there's no fused kernel or NCCL path to test it against, and the replay's adversarial worst-case figure of 1.24× isn't something I can confirm from what's here.

I'm weighing the remaining verdicts: the phase-diagram conjecture gets rejected as stated, since the mutual-information order parameter is undercut by the swapped-lexicon case, while the matched cost-quality experiment on S3 stays open. I'm also going through the Walls F1–F6, starting with F1, where the floor likely holds at slope 1 rather than as a sharp bound.

I'm settling how to frame the F2 and F3 walls: F2 needs an actual collision instance for the KV model, since eviction alone isn't enough, while F3 is an obstruction I can state against an explicit model but that the Sprint-7 file doesn't prove. I'm also taking F4 as already covered by the existing no-universal-fidelity theorem, and F6 as a gap rather than an impossibility.

Now I'm checking how the Lean bundle's SevenPillars.ring_no_inverse statement lines up with the other wall claims, to confirm the duplicate-style references match what's actually in the file.

I'm checking the two Lean formalizations against what the report claims they capture. The first, `SevenPillars.ring_no_inverse`, is the same collision argument as `fiber_collision_impossibility`, just with different names. The second, `survivor_factorization`, gives an if-and-only-if characterization of when an output factors through a view, and that is the same content as `exact_decoder_iff_fiber_constant`, except the existing version also includes uniqueness, so it is the stronger of the two.

I'm checking the remaining Lean pairings now. `SevenPillars.rebuild_any` looks like the same statement as `foldBank_hot_excise_eq_cold` specialized to `Int`, though the new version generalizes it to any abelian group, which is a modest but real improvement. I'm also matching `SevenPillars.veto_priority` against `safety_zero_absorbs_all_updates`, which appears to be the same content.

I'm checking the remaining Lean pairings: `SevenPillars.all_subsets_safe` looks like a sharper version of the sublist-budget result, and `orphan_floor` matches the discrete variation-floor lemma in the Bayes file.

I'm checking the last few duplicate pairings: `finite_np` is the full NP lemma and so stronger than the `_sharp` version, and the wave-directed bet and conservative-bet lemmas are similarly trivial matches. The interval characterization in the Maxwell file is stronger than the monotone pinch lemma. That puts three of the four "master laws" at or below existing Tier 1 and Tier 2 results, so the net new content is only the polymorphic `rebuild_any` and the sharper `splitBudget` iff.

I'm now testing whether the splitBudget bound holds when plugged into the compositional bank, starting with an explicit Euclidean counterexample built from the eight-row setup.

I'm checking the Euclidean counterexample with a = 2^28: the per-coordinate split budget is 6a ≈ 1.61e9, which is under the 2^31−1 cap, so the bank gets admitted. The current squared norm is 32a² ≈ 2.31e18, still within 2^62−1. But once the two negative rows are deleted, it climbs to 72a² ≈ 5.19e18 and overflows the cap. The symmetric L1 bound would have been 2^31 and correctly rejected it at admission, so swapping in splitBudget lets a bank through that then fails on deletion.

I'm working out a spectral counterexample: two rank-one updates whose entrywise split budget is 1 while their combined operator norm is √2, which shows the entrywise bound doesn't control the spectral norm.

I'm working through a few more counterexample candidates for the split budget: a correlation case where the entrywise totals match but the radii differ, and an int64 overflow case where deleting a negative delta pushes the sum past the cap.

Now I'm working through a few more overflow cases for the split budget: with an int64 base and deltas near 2^61, the bound admits a bank that symmetric L1 would reject, and deleting the negative entries pushes the sum past the cap, though the per-call safety check should catch that and fail closed. I'm also considering how an integer absolute value of the minimum int64 could behave, and whether a quantization scale change between enrollment and debit could double the receipts and drive the balance negative.

Now I'm checking the Lean model for the O(1) incremental update claim. posSum and negSum are recomputed from the full list each time, and nothing proves that erasing one element reduces the sum by its positive or negative part. So the docstring's incremental claim is unproven in the file, and there is no protection against stale or double debits. That is simple to prove but currently missing.

I'm putting all 50 simultaneously active rules into a cached system prefix for scenario S3. I'm also rechecking the per-token overhead figure and the KV cache size for Qwen2.5-7B, which works out to roughly 56 KiB per token in BF16, so about 112 MiB for a 2000-token prefix.

I'm checking the memory budget for the hybrid approach, where the cache is roughly 112 MiB for a 2000-token prefix, so the absolute cost is small unless around 200 distinct rule sets must stay resident on one GPU. I still need the rule length to pin that down, so I'll keep the estimate parameterized by prefix length.

I'm listing the main problems with the AbelianBank abstraction: floating-point addition isn't associative, so the group laws fail in practice, while the cleaner integer models and the semilattice-style operations like routing and tombstones don't fit the group framing at all. I'm also noting that the context-free assumption breaks down, since the receipts show route flips and a negative backward-transfer score.

I'm checking the debit-set hypothesis in `foldBank_hot_excise_eq_cold`, which uses `xs.filter del` exactly, so it never models a double debit or a debit of a non-member, where subtracting a non-member would give a meaningless result that still counts as abelian. I'm also noting that the Lean file has no `Action` instance, the `comm` hypothesis in the span and two-lift theorems is strong, and the `Gauge` class has no instance, while `locked` looks fine and the 8/32 arithmetic and empirical constants are closed.

I'm checking Lean compile risks in Astra's code, like the `List.Sublist.cons_cons` constructor name and the `conv` and `reduceCtorEq` steps, without asserting they're wrong. I haven't compiled anything, so the Stage C rerun needs to capture `#print axioms` output.

I'm now checking the report's numbers against the bundle, looking for any figure that is mismatched, rounded in a flattering direction, or not grounded in the source.

I'm now checking the report's figures against the bundle and flagging any that don't match. The wave-3 stage-4 hardware is listed as A100-80GB when the receipt says A100-SXM4-40GB, and the "1.39×" tightness lower bound doesn't appear in the bundle, which gives a median of 1.6409 and a maximum of 1.8682. I'm also noting that the "+0.2667" and "−0.3333" figures shouldn't be netted to zero, since the residual is a single test example and reflects an interaction.

I'm now checking the report's numbers against the bundle and flagging any that don't match or look rounded in a flattering direction. The "10.2 nats" looseness figure isn't in the bundle and conflicts with the 0.2667 fraction of skills under 0.5 nats. The "0 violations" claim leaves out that only about 10,870 natural checks were admitted and that two verification checks failed. The "5.7×10^15×" reduction is a ratio against a single FP64 ulp, and the "0.233 ms" figure appears in no receipt, where the Wave 3 measurement is 0.4034 ms.

I'm going through the remaining numbers in the report, starting with the ToolRet figures: the 52% bleed rate doesn't appear in the bundle, and the 33.33% R@1 has no sample size attached. I'm also checking the TV_BGE-M3 threshold, which has no measurement behind it, and the 384 opposite-label pairs, which aren't in the bundle either. Finally, the S5 comparison lists 65% and 30%, but those are routing accuracies, while the answer accuracies are 58.333% and 20.0%.

I'm working through the remaining numerical claims in the report, where a few more figures look inflated or mislabeled. The "57.5×" KV and "31,654×" FLOPs comparison corresponds to an exponent of 2.56, and the "1.89× faster than MW-E4" claim is measured only against Layout-B, since the best E4 variants and E5 land within about 2% of each other.

I'm now checking the remaining report figures, including the claimed sub-0.15 ms fused overhead and sub-300 GB/s bandwidth, which have no kernel behind them, along with the 8/8 negative-control result, the 0.25 pp kill bar, and the Dixon d=64 timing, where the report's 22.9 ms doesn't match the receipt's 21.77 ms mean. I'm also noting that the crucible still cites a stale 29.03 ms eager figure and calls the Layout-B kernel Triton when F6 only asks for one, and that the wave-4 three-seed statistics show zero standard deviation on six metrics, which reflects deterministic invariants rather than real variance.

Now I'm writing up the numerical audit, listing the remaining mismatches as a compact table of roughly twenty rows. I'm also checking the wave-4 three-seed statistics, where six metrics show zero standard deviation, and I'm verifying the Lean verdicts for Astra's roughly thirty-two theorems.

Now I'm checking the remaining Lean claims and the promotion table, including the Z/2^64 abelian-group case, to see whether Hot equals Cold still holds under integer overflow.

Checking the wrapped int64 case: two's-complement addition and negation still form an abelian group, so the excise-equals-cold identity holds bit for bit even when the values are numerically meaningless, which means a zero DelSHA mismatch count cannot catch overflow. The floating-point cases behave the same way: FP32 gives (2^24 + 1) − 2^24 = 0 and BF16 gives (256 + 1) − 256 = 0, so rounding breaks the subtraction identity.

Checking the BF16 representability of 90 and 91 on the half-unit grid, then the mixed-precision case, where the logsumexp is computed in higher precision and the shift is about +0.12 nats per token. Next is the all-BF16 case, where rounding the logsumexp values pushes the outside tokens' change to roughly −0.38 nats.

I'm checking the MW-E5 subsection now: their Lean theorem `midpoint_obstruction` shows there are inputs the window certificate can't decide, and with 256-element blocks a single poisoned element per block forces full replay while touching only about 0.39% of elements. I'm also checking their replay-cost inference, which assumes 24 bytes per element, against a worst case of 32.25 bytes per element.

I'm checking the mixed-precision-style poison case for the MW-E5 midpoint, where a single tiny value sits just beyond the window a certificate can read, so the certificate can't tell which way the rounding goes.

Now I'm checking the McNemar-style significance for the Attack 3 comparison, and the best case I can get comes out to an exact p of 0.

Now I'm working out the McNemar comparison for the router arm: the best case gives an exact p of 0.0625, and the head comparison gives 0.125, while the joint result can't be significant at all. Since the receipts only report net differences, I'll have to state the discordant-pair counts as assumptions and note that power lands around 10–18%.

I'm checking the zero-failure bounds for the remaining test sets, and the three-seed Wave 4 run only bounds per-seed failure probability below about 63%.

Now I'm working through the promotion table, starting with the core AbelianBank theorems and the Int and product instances, which need the missing instance definitions and a re-verification pass.

Now I'm settling the fate of the Law-2 helper lemmas and the exact excision theorem: the theorem itself checks out and is self-contained, so I'm marking it for promotion to the Lean core, with the docstring cleaned up and the "genuinely new" and O(1) wording dropped.

Now I'm going through the remaining promotion decisions: the splitBudget pointwise-minimality theorem is just a restatement and gets dropped, and the GESB-Z swap from symL1 to splitBudget is rejected because the 8-row bank refutes it. The monotone interval soundness and the rounded supermartingale theorem both need fixing and re-verification, and the exact decoder iff-fiber-constant result should be replaced by a fiber-on-image lemma that cites the survivor factorization.

Now I'm going through the rest of the promotion decisions: the duplicate fiber-collision theorem gets dropped in favor of the existing ring result, and the discrete TV acceptance floor needs its posExcess renamed, a normalization lemma added, and it folded under the ROC line and attainment results. The TV-zero indistinguishability lemmas and the grand unification theorem with its witness are both being rejected, and on the Astra side I'm marking the debit, fold-append, and tree-lift lemmas for promotion once they compile and are tied to the ContinualTTT instance.

Now I'm going through the Astra items: the gauge lemmas need an instance added, the box family is ready to promote, and the deletion-breaks-block result has to be tied to the engine constants and receipt. The edge family is low value, so I'm weighing whether to promote it as is or formalize the action first.

Now I'm sorting the remaining items into fix, promote, or drop: prefix-mixture and cancellation-path checks need restating as two-step chain theorems, the ROC line and attainment results get promoted, and the rounded-parent, entrywise, crossover, interaction, and packet items are being dropped from the core. The v4 admission rule needs a fix and a hold pending a capacity measurement, and I still have to handle the prose derivations.

Now I'm going through the conjectures: the S1 surprise claim gets dropped as a fact, while C-S1 goes on hold. C-S2 is rejected since its three sub-claims are refuted, though its same-prefix statement can be salvaged with a fix. C-S3 needs a fix before it can be held. C-S4 goes on hold, and its numeric threshold is rejected. C-S5's phase diagram is rejected, and its matched S3 experiment is held. The walls F1–F6 just need relabeling, and the gate verdict is no-go for Sprint-7.

Now I'm drafting the verdict: no-go on promoting the grand unification file, no-go on the five conjectures as stated, and a narrower go for the two scalar lemmas plus the Astra kernel once it compiles.

Now I'm drafting the report's opening verdict: no-go on promoting the Sprint-7 Lean file or the five conjectures as whitepaper facts, with the caveat that no theorem there is false and a few pieces survive. I'm also noting the limits: I haven't compiled the Lean files or run the Python, so the Astra engine results are taken as reported.

Now I'm setting up the comparison of the 3 Attack tables, laying out each Lean law's kernel content next to its finding. The AbelianBank fold lemma is sound and non-vacuous on Int, but only Int and the product instances exist, and the wrapped 64-bit integers satisfy the same axioms, so the Hot==Cold receipts can't see overflow.

Now I'm checking the remaining theorems for vacuity and scope, starting with the monotone interval result, where the first two conjuncts just restate the monotonicity hypothesis and only the third needs real work.

Now I'm checking the monotone interval result's last conjunct, the antisymmetry part, which depends on enclosure and monotonicity being assumed, so all the floating-point content is hypothesized rather than proven. Next I'm checking the conservative rounding lemma: it only gives one direction against the exact cap, and the "strict" and "zero Type-I inflation" claims aren't in the statement. The exact decoder iff is correct but duplicates the survivor factorization result, and the fiber collision theorem is verbatim the existing ring one.

Now I'm checking the "sec" part of the argument: the impossibility direction never relies on it, so it doesn't hide a failure for the walls, but if the observation map isn't surjective the theorem can't be instantiated at all.

I'm checking the normalization assumption next: the TV-style quantity only matches the true total variation if the support list has no duplicates, covers the full support, and both distributions sum to the same total. Otherwise it's just a count difference. For example, with p1 = (200, 100) and p2 = (80, 40), the normalized rates are identical, yet the positive-mass quantity comes out to 180, so dividing by 300 gives 0.6 instead of 0.

Now I'm checking the TV-style quantity against a concrete case: with p1 = (200, 100) and p2 = (80, 40), the normalized distributions match exactly, yet the positive-mass measure gives 180, so the theorem's bound is loose in a misleading way.

Now I'm going through the Astra theorems one at a time, checking each claim against a possible counterexample. The debit iff holds up under an exhaustive hand check of the two-state cases, and the tree-lift and fold-append lemmas survive too. The two-lifts span result holds only with a caveat: its commutativity condition forces any bank where arbitrary items can be deleted to be commutative, so the docstring's "no global commutativity" claim is cosmetic. The fiber-on-image result also survives, and the gauge lemmas survive with a caveat I still need to spell out.

I'm working through the remaining theorems in the Astra file one by one. The Gauge lemmas hold up algebraically but have no instance, and the float side has no exact inverses, so the softmax link stays prose. The enclosure and energy-subtraction results check out, while the box minimality and attainment claims only hold against adversarial rows and drift by up to √d in norm. I've also rechecked the deletion arithmetic by hand and it holds, though I haven't confirmed which engine produced that attribution.

Now I'm logging the last few Astra results: the rounded-parent bound only bites implementations that round a stored parent after deriving children from the exact one, and the crossover result is still being checked.

Now I'm classifying the remaining Astra results: the interaction and packet items are true arithmetic but not really mathematical claims, so I'm counting them as survived with a caveat, not as theorems of record. Then I'm moving on to the prose claims on subset radius support, Max-Cut hardness, and the PSD split with star, which I've hand-checked.

Now I'm checking the v4 admission rule, which holds up as sound and hereditary, but its contributions depend on the query, so the P/N/E values can't be fixed as enrollment-time state, and the capacity loss can reach a whole block.

Now I'm going through the Astra items from 20 onward: the autoregressive path formula, KL identity, and sharp range bound check out, and the FP64 lock witness holds but sits outside the regime that matters. The C-S1 allocation optimum only holds under a stipulated distortion model, and I'm still rechecking the cost algebra for C-S4 and C-S5, where the break-even depends on whether the quadratic attention term actually matters.

Now I'm working through the status labels: the "[PROVED]" tag is attached to bibliography entries, local test outcomes, and pen-and-paper derivations, and the test script prints it even though roughly fifteen of its assertions are tautologies. That labeling is the clearest refutation in the batch. The evidence claims about hash matches, the 178 tests, and the engine reproduction I can't verify, and Astra didn't rebuild the seven Mathlib modules.

I'm now checking the Astra claims that might be mathematically false, like the finite-carrier permutation claim and the retained-tree visit bound. The permutation and commuting-injection points hold up. The finite-index characterization of exact compositional summaries also looks right.

I'm checking the RMSNorm necessity claim, and the squaring argument holds for inputs with a nonzero gain. The √(kE) bound against the √((k−1)(E−t²)) + t term also checks out. Next I'm going through the Hadamard-row construction and the unbounded sum for orthogonal unit vectors, which both hold.

I'm going through the last few items in the batch: the symmetric dilation argument, the λ=1 bound of max(0, r−TV), and the C-S4 per-rank weight. I'm also checking the §4 logit error bound and the C-S1 claim that the absolute drop stays within 100 times the weight of changed routes.

Now I'm checking the pure-Init baseline modules in Astra's list, counting how many of the Tier 1 entries are actually pure Init.

I'm checking the remaining Astra items by counting the pure-Init and Mathlib modules, and the tally matches: 11 plus 1 plus 1 pure-Init entries and 7 Mathlib modules, so the baseline is consistent. I haven't found any mathematical errors in the Astra claims, so my honest verdict is that they mostly survive.

I'm noting that Astra's own log flags `gesb_z_compose_frame_coords` as failing after deletion: it accepts the original and then rejects the survivor block, with the test expecting a "block energy" error. Taken at face value, that would contradict the bundle's claim of 100% hereditary excision safety across all 2^K subsets, so I'll need to reproduce it in Stage C before counting it either way.

Now I'm putting together the specific attack list, and I'm sketching the final promotion table. I'm also noting that the Wave 4 HOLD rows shouldn't lean on Wave 4 receipts, since those don't actually contain these experiments. Before I finish, I want to rough out the S5 comparison, where the uncached prefill ratio comes out around 57 to 60 times.

Now I'm working out the S5 prefill ratio at a 35-token prompt versus 2012 tokens: dense cost dominates, giving roughly 59× uncached, while the cached per-query attention extra comes to about 6% of the base.

Now I'm estimating the adapter overhead: with 50 unmerged rank-8 LoRA adapters active at once, the extra per-token cost comes out to roughly 9% of the dense per-layer compute, depending on which projection matrices carry them.

Now I'm recomputing the adapter overhead per token: each rank-8 adapter adds about 7.2e5 multiply-adds per layer across the adapted projections, so 50 of them come to roughly 15% of the dense per-token cost if they sit on every matrix in all 28 layers, or about 5% if they only apply from layer 19 onward.

Now I'm working out the adapter overhead against the base compute: the unmerged rank-8 LoRA sits in the same range as the cached-prefix cost, so the comparison is roughly a wash. The exact adapter configuration isn't pinned down in the materials, so I'm keeping the estimate parametric: hybrid overhead scales as m/32.5k, and I'm treating it as single-digit percent of base compute.

I'm working through the hybrid's cost boundary: it wins on throughput only while the per-query rule set is reused enough times to amortize the cache, and it breaks down once the prefix grows past roughly ten thousand tokens or the number of resident rule sets on one GPU gets large.

I'm now on the KV-cache footprint: 28 layers with 4 KV heads of dimension 128 at 2 bytes each works out to about 57 KB per token, so a 2,000-token prefix costs roughly 112 MiB per rule set.

Now I'm checking the KV-cache numbers: about 56 KiB per token assuming 4 KV heads, so a 2,000-token prefix lands near 112 MiB, and roughly 200 rule sets fit in the leftover memory on a 40 GB GPU.

