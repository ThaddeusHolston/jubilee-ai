I'm treating this as a hostile review and plan to check the mathematics, the Lean code, and the numbers closely. I'll start by sorting out what needs checking, beginning with the degenerate-model and vacuous-hypothesis concerns in the Lean file, specifically the `AbelianBank` class and its basic operations.

I'm checking the Lean class's instances next: `AbelianBank` has Int and products, but no instance for Float, which isn't associative, and no function or dense-vector instance. The claim that it covers the listed models isn't backed by anything in the file.

Now I'm noting that the Hot == Cold equality still holds under Int64 wraparound, since that is still a group, so the theorem says nothing about overflow safety; saturating arithmetic and floats fail the group laws. I'm also looking at the excision lemma, where the deleted contributions are recomputed from the same `f`, which only holds if each contribution depends on the item alone and not on corpus state like BM25's IDF.

I'm checking the degenerate-model worry here: the Lean deletion is modeled as a Boolean filter, so it can't represent subtracting a receipt that was never enrolled or was already removed. Repeated or stale hot-excise debits, and sticky tombstones or re-enrollment, are also outside what the theorem covers.

I'm noting that the vetoCount in the safety lemma sits outside the bank state, so the absorbing-zero property is just a trivial readout that never connects to the bank's updates. Since the bank is an abelian group, no element can act as an absorbing zero, which means the monotonic safety dominance isn't actually proven.

I'm noting that an abelian group with an absorbing element collapses to the trivial group, so calling the structure "Free Abelian Group + Absorbing Safety Zero" is a category error. Calling it "free" is also unproven, since Z/2 is an abelian bank that isn't free.

Now I'm checking the reverse direction of the exact-excision equivalence, comparing the split budgets of the sublist and the full list against the bound B, and planning to close it with a case split and omega.

I'm checking whether omega can close the goal after the `split`, since `hHer` and `hBud` still contain nested if-then-else terms and I need to confirm it handles those.

I'm trying to recall whether omega handles `if-then-else` terms in hypotheses, and I think recent Lean versions do, so the nested conditionals in `hHer` and `hBud` may not block the final step.

I'm trying to recall how omega treats an `if-then-else` term in a hypothesis, and I think recent Lean versions case-split on it, so the nested conditionals in `hHer` and `hBud` may not stop the final step.

I'm trying to recall whether omega handles `if-then-else` terms, and I believe a recent Lean core change made it introduce an atom with case facts for Nat or Int conditionals. If that's right, the nested ifs in `hHer` and `hBud` shouldn't block the final step, though I'm not fully certain of the details.

I'm working out whether omega can handle the `if-then-else` terms left in `hHer` and `hBud` after the split. I believe recent Lean versions treat conditionals over Nat or Int as case facts, so the final step should go through, though I can't confirm that here because I can't compile the file.

I'm now checking the vacuity concerns for this theorem: the model uses unbounded `Nat` and `Int`, so overflow can't arise in the Lean version, though a Python int64 implementation could overflow in `posSum` or `natAbs`. I also need to note that the theorem works on a single scalar coordinate, so it may not carry over to matrix spectral norms without a separate argument.

I'm checking the definition of `splitBudget` against the hypothesis in `splitBudget_pointwise_minimal`, where `g` is evaluated only at the single point `xs`. That makes the result just the forward direction of the earlier equivalence, so it doesn't establish any property of `g` beyond that one value.

I'm noting that the "genuinely new" label doesn't hold up: the max-subset-sum identity is elementary, and a weaker form already appears in the existing safety lemmas, so the novelty is essentially nil. I'm also checking the "strictly 2x tighter" claim, which only holds in the fully balanced case, so "up to 2x" is the accurate phrasing.

I'm checking whether the safety spec is right: the theorem bounds per-coordinate sums over sublists, but the system needs to bound the block squared norm and energy instead, and Astra's six-rows-plus-one-negative case seems to be the concrete counterexample I need to verify.

I'm checking the numbers against the cap: seven rows with one coordinate at ±a gives a column sum of 7a and an additive energy of 14a², both within the int32 and int64 limits. The full squared norm, with the negative row cancelling one unit, comes to 50a², still under the cap, and I'm about to see what happens once that negative row is removed.

Checking the two-negative-copies case next: eight rows push the column abs sum to 8a, which is over the int32 cap, so the old column guard rejects it. A bare split still admits it, since the positive and negative sums stay under the cap, but deleting both negatives would give a squared sum of 72a², which is over the limit.

I'm checking the numeric bounds in the Lean lemma: seven rows give 14·2^56 for the energy and 50·2^56 for the full squared sum, both under the 2^62 cap, while removing the negatives pushes the squared sum to 72·2^56, which exceeds it.

I'm checking whether `decide` can handle the `let` bindings in the theorem statement, since it has to see through them to reach the numeric comparisons with the 2^62 cap.

I'm working out whether `decide` can evaluate the `let`-bound numeric comparisons in that theorem statement, and I think the anonymous constructor will see through the `let` via zeta-reduction. I still can't compile the file here, so I'll flag that my check is a static read and not an independent build.

I'm looking at whether the theorem's hypotheses are vacuous: if the order is trivial, monotonicity just means f is constant on related pairs, so it's not empty but instantiating it is trivial. The statement reads as a few lines of monotonicity, since the first two conjuncts are essentially the definition of a monotone function.

I'm checking whether the theorem's hypothesis `hMono` just restates itself, since the first two conjuncts are essentially `hMono` applied directly. The third conjunct is the squeeze argument, so the whole principle amounts to: if f is monotone and f(lo) = f(hi), then f is constant on the interval. That's weaker than the claim that it collapses the roughly 22 lemmas across five modules, because the real difficulty there lies in proving the enclosure bounds and the monotonicity of the rounding functions.

I'm now checking whether the envelope conjuncts, `leB (f lo) (f exact)`, actually capture the directed-upward Higham slack bound from the floating-point lemma, since there the computed value is the rounded evaluation, not the exact one.

I'm checking whether the "pinch" conjunct matches the real setup: in MW-E5 the midpoint is the center value, the exact sum sits between lo and hi, and the claim is that equal rounded endpoints force the rounded exact value to equal the rounded midpoint. I'll look at how the rounding with its sticky flag enters that comparison next.

I'm checking the `mw_e5_exact_early_exit_soundness` statement, where the sticky flag `nz` appears identically on both sides of the equation. Next I'm looking at `conservative_rounding_preserves_supermartingale`, which is just a one-line omega argument about naturals and so adds little. I'm also noting that Astra's point is that the parent cap is exact rather than rounded, which means the multi-step process isn't covered once children get rounded down.

I'm working through the rounded-parent case: if the parent gets rounded down to 0 while its two children stay at 1 each, the fair bound 1+1 ≤ 2·1 holds, but 1+1 > 2·0 breaks it. So the supermartingale guarantee fails whenever the parent is rounded more aggressively than its children.

I'm noting that the docstring says "strictly supermartingale" while the lemma only proves `≤`, so I'll flag that wording. I also want to point out that the "zero Type-I inflation" claim isn't proven in this file, since it would need Ville's inequality from `ville_tree` in SevenPillars. The FWER result, though, looks like a multiplicity and optional-selection issue rather than a rounding one, and the report seems to blur those two together in its log1p discussion.

Next I'm checking the conservative log-wealth update, and whether rounding the threshold comparison downward would make the test anti-conservative, which the model doesn't account for.

I'm now checking whether the decoder equivalence holds without requiring obs to be surjective. Under fiber-constancy, a decoder exists whenever every observation is in the image of obs, but if the target Y is empty while O is not, no function can be defined at all.

I'm checking the decoder iff's degenerate case, where the target is empty and the observation space isn't, so the left side is false while the right side holds vacuously. The surjectivity hypothesis rules that case out, and the impossibility direction doesn't need it at all, so the section requirement only matters for the existence direction and is stronger than it needs to be.

I'm checking whether the decoder iff needs the surjectivity section at all. The impossibility direction, which is what the report actually relies on, doesn't use it, and in real systems the observation map isn't surjective, so the section hypothesis makes the named theorem uninstantiable for the walls it cites.

I'm checking whether the decoder theorem's impossibility direction actually needs the surjective section, and it doesn't. The real gap is that these four walls each still need a concrete collision witness, which no module supplies, and the decoder model only covers deterministic total functions, so randomized or request-dependent decoding would have to be encoded into the observation type.

I'm noting that "eviction alone rules out deletion" doesn't hold, since a last-token state can still leak the deleted data. For the full-disk rollback case, the target is freshness and the collision comes from the disk bytes by construction, so that one is fine. I'm also checking the universe levels and finding everything sits in `Type`.

I'm checking whether the total-mass assumption matters here: the truncated-subtraction sum equals half the total variation only when both distributions have the same mass, and otherwise the positive and negative parts differ by the gap between the two totals.

I'm checking whether the normalization in the discrete TV bound holds when the two distributions have different total masses. With unequal totals, the truncated sum isn't the true total variation, and scaling both sides to rates would need the totals M1 and M2 handled separately.

I'm working out what the duplicates case does to the argument: the termwise inequality still holds, but the "TV" label only means something once the totals match and the list covers the support. Without those conditions, the Lean statement says nothing about bleed versus recall minus total variation.

I'm checking the sharp version of the discrete bound, where the acceptance set is chosen as the points where p2 is below p1, and each term then holds with equality. I also want to note that the duplicate-point case still holds termwise, but the mass it adds isn't a true probability.

I'm checking the two-point case where P puts all its mass on outcome 1 and Q splits evenly, with total variation 0.5. Since recall has to be at least 0.98, the test has to accept outcome 1 with probability at least 0.98, so I'm working out what that forces the bleed to be.

I'm checking the two worked examples against the total-variation line, where recall of 0.98 forces bleed of 0.48 in the first case and 0.48 in the second, both matching the bound. Next I'm looking at the `zero_cue_rag_indistinguishable` lemma, which only needs `p1 = p2` pointwise to conclude the two event masses are equal, so the TV-floor detour is unnecessary.

I'm now checking the "zero-cue RAG" corollary, and it comes down to substitution: if the two query distributions are equal, every event has equal probability, so the result holds trivially. Its real content rests on the assumption that the query distributions actually coincide in that regime. I'm also wondering how the orphan-bleed setup maps onto P1 and P2 for the excised skill, and whether the live sibling's gate should accept its own queries while rejecting the excised skill's.

I'm now checking the Jubilee meta-theorem, where the four conjuncts appear to share no variables or hypotheses, so the conjunction is just a bundle of separate claims. The orphan-bleed floor is the same inequality I've already seen in several other files, so this adds no new content.

I'm now checking the meta-unification's conjuncts, which don't share variables or hypotheses, so the "unification" is only a bundle of separate facts. The capstone also leaves Law 3 and Law 4 out of the master conjunction, and its non-vacuous witness covers only part of them.

I'm checking the test witness's numbers and confirming that the `decide` calls on the Int and Nat computations should reduce cleanly. The sublist bound inside the witness comes straight from the theorem, so it holds by construction.

I'm checking whether the `zero_add` proof holds up inside the `AbelianBank` namespace, where `add_comm` resolves to the class's own lemma. The concern is that `rw [add_comm]` could match the wrong `add` occurrence, since its metavariables would unify with the first `add` it finds.

Now I'm checking the associativity rewrite in `add_left_comm`: the `← add_assoc` step regroups the left side, and then I need to commute `a` and `b` inside it.

Now I'm checking the associativity step for `neg_add`, where the first `add_assoc` rewrite regroups the whole left-hand side.

I'm checking how `rw [add_assoc]` and `add_neg_cancel` will match inside the `neg_add` proof, since the first `add ?a (neg ?a)` instance that kabstract hits decides whether the rewrite closes the goal.

I'm now working through how `rw [add_assoc]` and `add_neg_cancel` match inside the `neg_add` proof, since whichever `add ?a (neg ?a)` instance kabstract finds first decides whether the rewrite closes the goal. The outer term doesn't match, so the question is whether the `a`-instance or the `b`-instance gets picked.

I'm checking how kabstract visits the term to see which `add ?a (neg ?a)` instance gets matched first, since that decides whether the rewrite closes the goal.

I'm tracing how kabstract picks the first `add ?a (neg ?a)` match in the `neg_add` proof, which is `add a (neg a)` and not the `b` instance. That makes `zero_add` and then `add_neg_cancel` close the goal by rfl. I'm also checking the congruence step that comes next.

I'm checking whether the `← add_assoc` rewrite in the h2 hypothesis matches the whole left-hand side, and whether the same instantiated pattern appears anywhere else in the expression.

Checking how `add_neg_cancel` matches in the `add (add a b) (neg (add a b))` subterm first, which reduces the left side to `add zero (add (neg a) (neg b))`. The right side still ends in `add (neg (add a b)) zero`, so I'm about to see how the remaining rewrites line up on both sides.

I'm confirming the `neg_add` and `add_sub_cancel_left` steps, where the `add_comm`, `add_assoc`, and `add_neg_cancel` rewrites reduce the sides to `neg (add a b)`. Next I'm checking the `foldBank_perm` induction, which I'm about to start with the `cons` case.

I'm checking the `foldBank_perm` induction's swap case next, where `add_left_comm` should close the goal after the two folds are rewritten. Then I'll move on to `foldBank_hot_excise_eq_cold`, which starts by rewriting with `foldBank_partition` and `add_sub_cancel_left`.

I'm working through the `foldBank_hot_excise_eq_cold` proof now, starting by expanding the fold over the partition and then cancelling the excised part with `add_sub_cancel_left`. After that I'll apply the permutation lemma to the filtered list so both sides line up.

Next I'm checking the `splitBudget_hereditary` proof, which should go through with a double `split` and `omega`. I'm also looking at `sumInt_filter_nonneg`, where the `by_cases` and `simp` steps look fragile.

I'm now turning to the larger concern: an `AbelianBank` abstraction might be hiding the real non-Abelian, rounding problem in the Python code. Floating-point addition isn't associative, and the Lean file already shows a concrete counterexample where rounded folds over different orderings disagree, so any bank whose state is fp32 or bf16 can't satisfy the instance.

I'm now checking the BM25 case: its additive statistics are fine, and since the score is a deterministic function of exact integer state, the hot and cold paths agree. The continual-TTT audit forest is the weak spot, since its transition monoid doesn't commute and `adapt` and `reset` can give different results depending on order.

I'm noting that the continual-TTT update is non-commutative, so the header's claim that AbelianBank covers it is wrong, and the Lean corpus's own witnesses already show this. The MW-E4/MW-E5 limb addition is abelian, but only under an unbounded model or mod 2^64, so the wrap-free bound and carry normalization remain uncaptured. Next I'm checking the NeuroGenesis LiveBank's `hot b ks` path.

I'm noting that NeuroGenesis's LiveBank is keyed and filter-based rather than additive, so it probably doesn't fit the AbelianBank instance. The C* audit-log `project` is idempotent as a join, which rules out a group structure, since an abelian group where every element is idempotent would be trivial.

I'm checking the "collapse" claim against the prior modules: the tombstone layer that gives sticky no-readmission is provably not an AbelianBank, and the hot-equals-cold result for the project step is a different theorem. So far none of those modules has been refactored to import the master, and beyond Int and Prod there are no instances, which leaves the compression claim unverified.

I'm checking whether the abelian-group abstraction hides a repeated-debit bug in the excision path, and whether the tombstone "sticky" behavior conflicts with group structure. In a group, a subtracted entry can be re-added and the state looks like it was never deleted, so the group itself carries no memory of the deletion, which is good for privacy but means blocking re-admission needs state outside the group. Next I'm going through the Lean file's `JubileeCrossProof` theorems one by one to check they aren't vacuous, starting with the `Action` structure.

I'm checking the forward direction of `debit_iff`: the `b = one` case reduces to `undo (run s a) = s` using the idle law, and the commutation condition follows by applying the hypothesis to `join b a` and rewriting with the sequencing law.

I'm checking the `debit_iff` forward direction now, working through how `A.seq` rewrites the nested `run` term in the hypothesis. The first rewrite hits the outer `run (run s a) (join b a)`, so I need to see how the rest of the sequencing lines up.

I'm tracing the `debit_iff` forward direction through the rewrites: the second `seq` step turns the right side into `run (run s b) a`, and then the `last` hypothesis rewrites the left side so that `undo` drops off the nested run term.

I'm checking the reverse direction of `debit_iff` now, verifying the commutation step by rewriting the goal with `commute` and then applying the `last` hypothesis to close it.

I'm checking whether the universally quantified statement is vacuous or misleading, since "∀ s b" ranges over every state and every action.

I'm checking whether this generalizes the existing `receipt_iff` result: the Astra theorem is the fixed-block version for a monoid action, with one block `a` needing to commute only against the rest rather than globally. I'd call that a modest but real generalization, so I'm marking this theorem as surviving the audit.

I'm working through the remaining theorems in the Lean file, noting that `fold` and `fold_append` hold by the left identity and associativity laws. Next I'm looking at how `reduce` and `prune` interact with the tree lift.

Checking the `reduce`/`prune` lemma case by case: the empty tree and the leaf with `keep` false both reduce to `one` on each side, and the leaf with `keep` true matches `fold f [i]` via the right-identity law.

I'm checking how `word` and `prune` avoid depending on the action, since they don't mention `A`, `M`, or `X`, so only `I` is included. That means `A.reduce` resolves through dot notation, and I'm now looking at how the `tree_lift` statement relates `reduce` over a pruned tree to `fold` over the filtered word.

I'm checking the `Tree` inductive next, confirming that its own `I` binder shadows the section variable without pulling `M` or `X` into scope. Then I'm looking at how `reduce` is defined by structural recursion over the tree's constructors.

I'm checking the `tree_lift` branch case, where the simp set should unfold the reduction and fold the filtered word together. Then I'm checking the `two_lifts` statement, starting with its cut and before hypotheses about how the word splits.

I'm tracing the `two_lifts` proof by rewriting the left side with `before`, `tree_lift`, `cut`, and `fold_append`, then applying the sequencing law to the nested `run` term. I'm simulating the first `seq` rewrite on the outer `run s (join (join U a) V)` to see the resulting goal.

I'm checking whether `A.fold f v` can be unified with a join, which decides whether the first `seq` rewrite's pattern matches the inner `run` term.

I'm checking whether `fold f v` can be unified with a join pattern during the `rw` step, which depends on the transparency setting. I'm reasoning that `rw` uses instances transparency, so `fold` shouldn't unfold on a variable list and the pattern match should fail there.

Next I'm checking the `two_lifts` proof by rewriting the `run` terms with the sequencing law. The inner `fold` list can't unify with a join under instance transparency, so the rewrite descends into the left subterm instead. Once the right side is rewritten too, the goal reduces to the `debit_iff` reverse direction applied at the state after `U`.

I'm confirming that `two_lifts` holds as a restatement: the tree reduces to U·a·V, the survivors are u++v, and with `a` debit-able the undo-then-run equals the run of the pruned tree. The `before` hypothesis is assumed there, and I'm now moving to `span`, where the word splits into u, d, v with the filter conditions on each piece, and I'll check how `A.fold f d` gets passed into the `two_lifts` application.

I'm now checking the `span` lemma's `before` goal: rewriting the reduction with `all`, then the word decomposition, then `fold_append` twice to get the left-associated join.

I'm checking the `apply` call for `two_lifts`, where the `_` placeholders for `cut` and `before` should become new goals. I'm also confirming that `u ++ d ++ v` associates left, so the two `fold_append` rewrites close the goal by `rfl`.

I'm now asking whether `span` is vacuous, since its `last` and `comm` hypotheses demand that the block `fold f d` be invertible on every state and commute with every element of M, not only with the actual suffix.

I'm now checking whether `span` is actually vacuous, since its `comm` hypothesis demands commutation with every element of M, and I want to see whether the Lean statement admits any witness at all.

I'm checking whether the `Action` and `Gauge` hypotheses have any concrete instances in the Lean file. The file builds none, though a simple example like integers acting on themselves would show they aren't vacuous. I'm now looking at what a regular action on a group with an equivariant scale map would need.

I'm checking the `Gauge` structure and noting that an equivariant `scale` map forces the action to be free, so the setup is essentially a trivial principal bundle with a global section. Then I'm looking at `Gauge.restore`, which should give `run (norm x) (scale x) = x` after unfolding `norm` and applying the sequencing and inverse laws.

I'm now checking that `Gauge.restore` goes through: the norm unfolds to running the inverse scale, and the sequencing and inverse laws cancel back to `x`. Next I'm setting up the `normalize_orbit` proof, which rewrites the orbit equality through `homogeneous` and the `norm` unfolding.

I'm checking the `rw` chain for `Gauge.normalize_orbit`: the `homogeneous` rewrite turns the scale of the orbit point into a join with `g`, and then the sequencing and `restore` lemmas finish the equation.

I'm checking the `normalize_orbit` proof's final step, where I unfold `norm` and use `conv` to rewrite the argument of the inverse. The goal is still open at the point where the `conv` block and the cancellation lemmas take over.

I'm working through how `conv` focuses on the state argument of the outer `run`, where the inner `run x g` sits. I'm planning to rewrite that subterm with the `norm` expansion so the cancellation lemmas can apply to the result.

I'm tracing how the conv block rewrites the state argument of the outer run, replacing the inner `run x g` with the expansion from `eq`. The goal is now one run whose state is the rewritten term and whose inverse argument still has to cancel against it.

I'm rewriting the cancellation step of the `normalize_orbit` proof: the left side gets folded back into a single `run` with the joined scale and inverse, so the cancellation lemma can apply.

I'm confirming that the `normalize_orbit` cancellation goes through: the `norm` unfolding turns into a single run of the inverse scale, and the sequencing and cancel lemmas reduce it to `norm x`. Then I'm checking whether `rw`'s automatic `rfl` closes the goal on its own, since `norm` isn't unfolded at reducible transparency and the explicit `rfl` should still be needed.

I'm checking the `protected_iff` forward direction: from `norm y = norm x`, I'll take the witness `join (inv (scale x)) (scale y)`, rewrite the sequencing law, and then use `restore` to close the goal.

I'm verifying the `unique_scale` step: rewriting the goal through `h` and the homogeneity law, which turns the right side into a product with `g` that still has to be simplified against `inv (scale x)`.

I'm confirming the remaining `Gauge` theorems are standard torsor facts, then checking whether the softmax and RMSNorm claims connect to anything in the Lean file. They don't: `Gauge` is never instantiated with those operations, so the link is prose only, and I'll mark it as surviving with that caveat. Next I'm starting to verify the softmax derivation, where a common logit shift on the outside set needs to be checked.

I'm checking the softmax shift formula now: the common outside logit shift needs a matching inside correction, which works out to the log-ratio of the partition sums. Setting the base case to zero recovers the lock partition lemma, and I'm starting on the C-S2 expression that follows.

I'm checking the RMSNorm compensation now: padding with zeros changes the denominator by a factor of sqrt(d/D), so the rescaled gain has to absorb that same factor for the old outputs to be recovered.

Now I'm moving to the Box section, checking the `pos` and `neg` sums and the `enclosed` lemma by induction on the sublist relation, where the cons case should close with `simp` and `omega`.

I'm now checking whether `omega` can handle the `Int.toNat` terms in the `enclosed` cons case after `simp` has unfolded `pos` and `neg`, since it needs to see through the sign split on each element.

I'm checking how the `List.sum` lemmas interact with the `cons_cons` case, and whether the `simp` call can reduce the sums cleanly before `omega` takes over.

Checking the list-sum lemmas in the `slnil` case, which should reduce to zero on both sides. Then I'm matching the `box_sound` statement to the per-coordinate bounds on the positive and negative parts.

Checking the box-soundness step now: I'm applying the sublist bound coordinatewise and using omega on the sum inequality with the positive and negative parts.

I'm checking the `sq` unfolding in the induction step, which needs the cons case expanded so I can compare the head term against the bound.

I'm checking that the `sq` unfolding works with `apply Nat.add_le_add _ ih`, since the cons case has to reduce to a sum of squares before the induction hypothesis can close the tail.

I'm checking the `box_sound` step at the last coordinate, where the squared beta-redexes need simplifying before `omega` can compare the two bounds.

I'm checking how the corner and other points realize the positive and negative parts, splitting each coordinate by whether n is at most p. In both cases the sums come out to p and n, and I'm noting that the attainment claim is next.

I'm now checking the `box_minimal` claim: the corner and other points give a witness for any safe summary function, so the radius bound is the least certificate for the two sign totals. The catch is that the witness rows are not constrained to anything beyond those totals, so I need to see whether that is a real restriction.

I'm considering whether the per-row caps change the "least" claim, since the corner might not be realizable with only a couple of rows. I'm also noting that P and N range over all coordinates while the sums only run over the listed ones, which is fine. That leads to the sharper Euclidean analogue, where the block norm is the sum of squared maxima per coordinate, and the conclusion is that the per-coordinate split budget does not certify the block norm.

I'm checking whether the v4 rule is sufficient for the GESB-Z guard: bounding energy and the block squared sum by C carries over to every sublist, so safety holds. Next I'm asking whether it is overly conservative compared with the existing per-column symL1 bound of 2^31 − 1.

I'm comparing the old guard to the v4 rule: the old system accepted the original block and then raised a ValueError on the survivor block, so deleting one skill made the survivors fail. Cold rebuilds would raise the same way, so Hot == Cold still holds, even though the behaviour is an availability problem rather than silent corruption.

I'm checking Astra's claim that replacing the symL1 column guard with splitBudget keeps excision-closure for the block guard. It doesn't: splitBudget only bounds each coordinate's sum, while the blockwise squared-norm cap isn't hereditary, so the report's upgrade claim in 2.2 is refuted for this block guard.

I'm now building explicit counterexamples for the Euclidean and spectral norms, starting with two unit vectors whose coordinatewise split stays within budget while their sum's norm exceeds it. I'll note that the engine behaviour comes from Astra's test, since `data_plane.py` isn't among the attachments I can check directly.

I'm building a concrete failure case for the hereditary claim: two opposing vectors whose individual norms stay small while their sum's norm sits at zero, so deleting one of them could push the survivor over the bound.

Now I'm building the matrix counterexample: two rank-one pieces whose entries each stay within the per-entry budget, yet whose combined operator norm comes out larger than the bound.

I'm building a concrete matrix example to show that entrywise budgets don't bound the spectral norm: an all-ones matrix has entries of size 1 but operator norm equal to its dimension.

I'm checking whether the P4 spectral cap of 0.45, which appears in the receipts for Cortex and Track 1, actually bounds the composed adapter, since the entrywise summaries don't control operator norm on their own.

Next I'm working out a concrete int64 overflow case for splitBudget in the `safe_serve` style, since the base and delta values could show the survivor block exceeding 2^63 − 1 after a deletion.

I'm noticing that the int64 guard is fragile in a different way: `abs(Int64.min)` cannot be represented, so a check like `abs(x) ≤ B` can wrongly pass for the most negative value.

I'm working through the int64 wraparound issue: accumulating the positive and negative sums in int64 can silently wrap, so a bound check that passes on the wrapped value is unreliable. I'm noting that the Lean model uses Nat and so doesn't capture this, and that numpy's array arithmetic gives no exception on overflow.

I'm now looking at quantization scale drift: splitBudget runs on integer lattice coordinates at scale 2^q, so skills enrolled at different quantum_bits would have incomparable integers, and I need to check whether mixing raw values across those scales breaks the bound.

I'm working through the bit-width question: the budget doubles with one extra quantum bit, which is only a single bit of headroom, and in the block squared-norm guard the limit is 2^62, so the per-coordinate bound m has to satisfy b·m² ≤ 2^62.

I'm now checking the BF16 and FP32 behaviour of the lock-step loss under extreme logits, looking at whether logsumexp cancellation or rounding could shift the argmax ranking or add drift outside the cross-entropy term. I'll try to build a concrete numerical case for that.

I'm working out how floating-point error enters the lock step: the computed shift c is a difference of two logsumexp values, each carrying a rounding error that scales with their magnitude, so the outside partition may not come out exactly preserved.

I'm working through the BF16 side now: near 100 the representable spacing is 0.5, so the locked logits get rounded to that grid and can each drift by up to about 0.25 nats.

I'm working through the BF16 example now: with S = {1, 2} at z = (100, 99) and an outside token at 98, I'm checking whether rounding the locked logits to the 0.5-spaced grid near 100 shifts the outside partition by a visible amount.

I'm checking the BF16 rounding for the locked logit: z1 + d1 lands at about 100.3, and since the grid spacing near 100 is 0.5, it snaps to 100.5 rather than staying put.

I'm working out the BF16 lock example with a concrete setup: two skills at logit 100 and one outside token at 100, with a shift that needs finer resolution than the 0.5-spaced grid can represent.

I'm working through the BF16 example with the exact locked logits, where both land on the 0.5 grid and each moves up by about 0.12, so the new outside mass comes out to e^100 as before.

I'm checking the BF16 storage case numerically: the outside partition moves from 1/3 to about 0.307, a drift of roughly 0.08 nats. I'm comparing that to the reported 7.1e-15 and wondering whether that figure comes from the model's logits being stored at a different precision.

I'm checking the float arithmetic: 7.105427357601002e-15 is exactly 2^-47, which is one FP64 ulp for a value in the range 32 to 64. That suggests the reported drift was measured in double precision, not the BF16 storage case I just worked through.

I'm checking the float64 measurement: 7.105427357601002e-15 is exactly 2^-47, one ulp for values in [32, 64), which matches the 40.8 nat unlocked drift. So the locked drift was likely measured in double precision rather than the BF16 serving path.

Next I'm checking the FP32 case: near 100 the spacing is about 7.6e-6, so each locked logit can be off by up to roughly 3.8e-6 nats. That is orders of magnitude above the reported 7.1e-15, so the report's bound of 16·u_64·log|S| doesn't hold at the FP32 scale.

Now I'm checking how the float64 scale gives a larger absolute error for the log-sum-exp terms, and whether cancellation in the difference could matter here. I'm also noting that naive exp(100) in FP32 would overflow to infinity, since it exceeds the float maximum.

I'm now checking the overflow threshold: in FP32 and BF16, a naive log-sum-exp overflows once the logits pass about 88.7, so a z near 100 would already produce infinities and NaN in the locked logits. In FP64 the limit is about 709.8, so z up to 100 is safe there, but a large shift d could still push it over.

I'm checking the float64 case next: with z = (1,1,1) and both edits at 2^60, the exact answer cancels to (1,1,1), but in double precision the 1 is absorbed into 2^60, so the log 2 correction disappears from the support's partition and the returned logits come out as (0,0,1).

I'm checking the float64 arithmetic for the rounding of the locked logits: adding 2^60 to the base logits swallows the small terms, and the shift c is rounded to a multiple of 128 near −2^60. Those two rounding steps cancel to exactly zero, so the returned logits come out as (0, 0, 1) rather than (1, 1, 1), and I'm working out the outside CE change from that.

I'm now testing whether a float32 example with logits near ±100 gives a real error, working out a case with one large skill logit and one very negative logit to see where absorption happens.

I'm now checking whether the rounding of z_i + d_i + c for each locked logit in FP32 actually limits the outside drift, estimating it at roughly 6e-6 nats for logits near 100 and noting that this is far above the reported 7.1e-15.

I'm checking whether rounding within the support could flip the ranking of logits: since the same shift c is added to every support logit, rounding is monotone, so gaps can collapse into ties but shouldn't invert.

I'm checking whether rounding within the support could flip an argmax: the same shift is added to every support logit, so the order can only collapse into ties, and a tie can change the result if the tie-break favors a different index. In BF16 near 100, any margin under about 0.25 could collapse this way.

I'm checking whether BF16 rounding of the shift c could itself move a support logit past an outside token. If the top support logit sits at about 100.24 and the top outside logit is 100.0, the exact argmax is the support token, but rounding to the 0.5 grid can collapse the support logit onto 100.0 and create a tie.

I'm checking whether rounding can produce a strict argmax inversion between a support token and an outside token. Since rounding is monotone and the outside logits already sit on the BF16 grid, the only effect I can find is ties, which can still change the result through the index tie-break.

I'm working through how BF16 rounding scales with logit magnitude: near 100 the grid is coarse enough that within-support gaps can collapse into ties, and at more typical logit ranges the per-logit error is around 0.06 nats, so the lock can't be exact there if results are stored in BF16.

I'm now looking at a float32 example with logits near ±100, where a naive log-sum-exp would overflow because exp(100) exceeds the float32 range, which would turn the locked values into NaN. Whether the implementation avoids this depends on whether it uses a stable logsumexp, and since I can't see the source, I'm checking that against the float64 test result.

I'm checking whether computing the lock through probabilities instead of log-domain sums would break in FP32: the support's probability mass could underflow to zero, which would send the log and the correction term to −inf and NaN.

Now I'm working through a concrete FP32 example with z = (100, 100, 100) and a shift d = (1, 0), to see how much the outside cross-entropy actually drifts.

I'm working out the FP32 rounding of the log-sum-exp for the support, where the exact value is 100 + log 2 and the float32 spacing at that magnitude is about 7.6e-6, so I'm checking which grid point it lands on.

I'm working through the float32 rounding of the two log-sum-exp values, getting about −1.4e-6 and +1.3e-6 of error, and then computing c as their difference to see how the errors carry into the shift.

I'm checking the float32 rounding of the locked logits: the shift c comes out to about −0.6201171875 against an exact −0.6201145070, so each locked logit carries an error of roughly −2.68e-6, and that error is what scales the outside mass.

I'm working out the float32 drift: the shift comes out to about −0.6201171875 against an exact −0.6201145070, so each locked logit is off by roughly 2.7e-6, and that gives an outside cross-entropy change near 1.8e-6 nats. That is about 2.5×10^8 times the reported 7.1e-15, so the machine-epsilon figure would not hold for float32 serving. The exact size depends on how the float32 log-sum-exp rounds, but it is at least on the order of |z|·2^-24.

Now I'm checking the arithmetic for the float32 spacing near 100, converting log 2 into units of 2^-17 to see which grid point the sum lands on.

I'm now checking the float32 rounding of log(1+e): scaling it by 2^17 puts it near 13,279,331.8, so I'm working out which grid point it lands on and what error that leaves.

Now I'm rounding the float32 value of log(1+e) onto the 2^-17 grid, working out where the scaled value lands and what error that leaves.

I'm checking the float32 rounding of the locked logits now: 101 plus the rounded shift lands on 100.3798828125, which is exactly representable on the 2^-17 grid, so the error from the shift carries straight through to each locked logit.

I'm now checking the float32 drift in the normalizer: the locked logits sit exactly on the 2^-17 grid, so the shift error of about -2.7e-6 passes straight through, and the outside mass scales by roughly 1 - 1.8e-6.

I'm confirming the FP32 drift estimate: the shift error works out to about −1.787e-6 nats, and the softmax itself adds roughly 1e-7 relative error on top. For typical logit magnitudes around 10 to 20, the drift is still around 1e-7, which is seven orders of magnitude above the 7.11e-15 figure. That makes the 7.11e-15 number look like an FP64 artifact rather than a property of FP32 serving.

I'm checking the report's own bound: 16·u·log|S| with u = 2^-53 gives about 4.7e-15, which is smaller than the measured 7.1e-15, so the proposed bound would be violated by its own number unless the unit roundoff is taken as 2^-52.

I'm checking whether the conjectured bound holds against the report's own measurement: if u is the standard unit roundoff 2^-53 and |S| = 14, the bound comes out to about 4.69e-15, which is below the observed 7.11e-15, so the report contradicts itself under that convention.

I'm checking the report's own bound against its measured value: with the standard unit roundoff u = 2^-53 and 14 classes, the proposed 16·u·log|S| comes to about 4.69e-15, which the measured 7.1e-15 already exceeds. Under ε = 2^-52 it would be 9.38e-15, so it only passes by a factor of about 1.3, and either way the bound has no derivation behind it.

I'm now looking at the claimed 99.9646% early-exit rate and whether an adversary could push activations into heavy-tailed, subnormal, or near-midpoint regions to force every block into full replay. The Lean `midpoint_obstruction` lemma is where I'd check that.

I'm checking whether an adversary can force full replay by placing each block's exact sum at a rounding midpoint, since the Lean `midpoint_obstruction` lemma shows the window certificate fails whenever the sum lies within the radius of a tie.

I'm checking how the adversary would force replay: placing each leaf's contribution right at a rounding midpoint so the certificate straddles the tie and fails, which the Lean midpoint lemma already suggests.

Now I'm working out the early-exit rate: the replay count of 2 out of 5,648 blocks gives about 0.0354%, and I'm checking whether "block" there means blocks of 256 elements, since 5,648 × 256 = 1,445,888 matches the total.

I'm working out the worst-case wire cost if a block has to be replayed, counting the full 40-byte limb payload per element on top of the first pass.

I'm checking the wire cost under adversarial inputs: a replayed block would send the full 40 bytes per element plus the first pass, which comes to about 48 bytes per element, worse than E4's 40. The Lean lemma gives 2113 bytes per 256-element block for E5, about 8.25 bytes per element, and I'm confirming that figure against the Wave 4 per-element number.

I'm checking the wire cost against the Lean block constants: 256 elements at 8 bytes plus 65 bytes of metadata gives 2113 bytes per block, and I'm working out the blended bytes per element with the two replayed blocks included.

Now I'm working out the replay cost: if a replayed block's bytes are added to the 2113-byte baseline, the blended average only matches the receipt's figure if a replay costs about 6,140 bytes, not the 10,240 the E4 layout would suggest. That gap suggests the replay uses a narrower intermediate encoding, which I still need to pin down.

I'm working out the replay cost: the Wave 3 blended figure only fits if a replayed block costs about 6,140 bytes, which is close to 256 × 24, so the fallback likely adds roughly 24 bytes per element on top of the baseline.

Now I'm checking the compression figures against the wire-cost numbers. Under full replay the bytes per element come to about 32 B, which would put compression near 1.24×, and I'm verifying the Wave 3 and Wave 4 ratios against their receipts.

The replay cost needs pinning down before I trust any of this. The Wave 3 blend only fits if a replayed block costs roughly 6,140 bytes, which I read as about 24 bytes per element on top of the baseline. Under 100% replay that puts the wire near 32 bytes per element, and a further escalation to the six-limb fallback would cost more than E4's 40.

I'm considering whether real gradients could trigger the same failure without an adversary, mainly through catastrophic cancellation: when the shard contributions nearly cancel, the result's precision shrinks while the truncation radius stays tied to the operand scale, so the certificate fails.

I'm checking whether a zero-centered window with a nonzero radius can ever pass the certificate, since rounding the two ends of a window straddling zero generally gives different results.

I'm considering whether the block-floating-point scaling makes things worse: if every element in a block shares one shift set by the block's largest value, the small elements keep only a few significant bits in the high part, so their certificates are the most likely to fail.

I'm considering whether a heavy-tailed block could force replay on its own: if one element is around 1e30 and others are around 1e-10, the shared 47-bit window leaves the small elements entirely in the residual, so their certificates fail whenever the dynamic range exceeds roughly 2^23.

I'm checking whether a heavy-tailed block can force replay without any adversary: with a 47-bit window and a 24-bit significand, any element much smaller than the block's top magnitude falls outside the window, so the dynamic range within a block is what matters.

I'm working out whether the block header explains the 65 extra bytes: one byte could hold the shared shift, with the remaining bytes going to per-element flag bitmaps.

I'm checking the block header layout: a one-byte shared shift plus two 32-byte bitmaps would account for the 65 extra bytes, and the 47-bit window with a 2^16 leaf sum fits the digit range I'm working with.

I'm working out the window certificate for each element: the truncation radius scales with the shared shift, so any element much smaller than the block's top magnitude risks failing the rounding check.

I'm checking whether the outlier activations in the LLM residual stream, often 100 to 1000 times typical, could push a block past the tolerance. Using a 2^20 dynamic-range budget, a single outlier at that scale would leave the small elements failing their certificates, forcing a replay of the whole block.

Working through the exponent arithmetic: with a failure probability of about 2^-9 per element, a 256-element block that contains an outlier has roughly a 39% chance of forcing a replay. Moderately heavy-tailed blocks therefore look much more likely to fall back than the clean Gaussian case, and I want to see how the Wave 3 receipt handles that.

I'm working through the failure probability for an element whose magnitude sits far below the block top, since I had been estimating it as roughly 2^-19.4. Taken at face value that margin would leave typical elements only about a bit below the top, which looks too tight for Gaussian-like data, so I'm going to redo the exponent arithmetic for small elements.

I'm estimating the average failure probability over a Gaussian-like distribution of magnitudes, summing the per-band contributions up to the cutoff where the failure probability saturates at one.

I'm checking whether the observed two replayed blocks out of 5,648 fits a Gaussian model at all. A per-element failure rate near 2e-5 would predict roughly 33 replays, so either the window is wider than I assumed or the test data is not Gaussian.

I'm now considering the adversarial cases directly: a per-element midpoint attack, a dynamic-range attack where a single outlier per block forces replay, and a cancellation attack. The Lean corpus's `midpoint_obstruction` suggests a 100% replay rate is achievable by construction, with every block containing an element whose exact sum lands on a rounding midpoint.

I'm working through the Lean witness for a midpoint tie: with the leaves `2^94`, `2^70`, and `±1`, the truncated high parts come out identical, so the certificate cannot tell the two sums apart and the block has to be replayed.

I'm checking the witness numbers now: with one element near 1 and a tiny residual near 2^-94, the rounding outcome flips on a term the 47-bit window cannot see. I'm weighing whether an adversary could realistically arrange that in real gradient data, and I doubt they could control the bits that precisely.

I'm now weighing how much the early-exit rate depends on the data distribution, since the reported 99.9646% is an aggregate over an unspecified mix and says nothing about LLM gradients. That means the wire-size savings in C-S4 are only valid conditional on the replay rate, so the claim has to carry that condition explicitly.

I'm checking the wire-size claim: with the replay rate ρ as a variable, bytes per element come to 8.254 + ρ·R, so the break-even against E4 depends on how often blocks fall back. I'm verifying the arithmetic for N = 1,445,888 elements at 31.74 bytes each, which gives about 45.9 MB, consistent with the 40 − 8.26 savings.

I'm checking the bandwidth arithmetic now: 45.9 MB over 0.15 ms is about 306 GB/s, which is consistent, though the 0.15 ms compute overhead is an unmeasured guess. The 0.9 to 3.8 ms savings range also checks out against the link speeds, and I'm confirming those figures for 100 GbE and 400 GbE.

I'm checking the remaining claims on bandwidth and the ring all-reduce. The link numbers for 25 and 50 GB/s look right for HDR and NDR, and the 57.8 MB case at 25 GB/s works out to about 2.3 ms, so bandwidth still matters at this size. The ring factor of 2(p−1)/p is left out of the wire-size arithmetic, which the source itself flags. I'm also confirming the Wave 4 speedup: 32.26 over 17.05 gives about 1.89×, which matches.

I'm comparing the two Wave 4 numbers against the earlier runs. In Wave 3 the new E5 was slower than E4, so the "1.89× faster" headline is measured against a slower Layout-B E4 rather than the best E4 I have on record.

The Wave 4 comparison is the weak spot here. The 1.89× figure sets the new E5 against a slower Layout-B E4, while against the fastest E4 on record (16.7 ms in Wave 2) the new E5 is about 2% slower. I also need to check the Wave 3 E5 timing, which I had not finished confirming.

I'm now checking the cross-wave comparison: the 0.0983 ms native FP32 baseline comes from Wave 2, but I'm dividing Wave 4 timings by it, so the slowdown ratios mix runs.

I'm checking the wire-size and timing figures line by line now. The early-exit rate of 5,646 out of 5,648 blocks and the per-element byte counts both hold up, and the Wave 4 means and standard deviations match what the report states. Next I'll verify the remaining numbers in the report against their sources.

I'm now going through the report's header claims against the bundle, starting with the signature and verdict fields.

I'm checking the Wave 4 extract against the bundle: it shows `ed25519_verified=True` with no reason codes, but the claim of all eight NEG checks passing isn't backed there, since the c5_nvml line is cut off. I also want to flag that the signing key is labeled `DEV_ED25519_PUBLIC_VERIFIABLE`, which reads as a development key rather than a production attestation.

I'm checking the per-wave public and total theorem counts against the stated totals of 434 and 496 for the canonical set, which the table appears to confirm. The seventeen module figures sum cleanly to 434 public, so the canonical tally holds before I move on to the Seven-Pillars additions.

I'm summing the per-module theorem counts, which come to 496 total and 434 public, and the tiered figures check out as 487 and 549 once the Seven-Pillars additions are included. The definition tallies are still running, so I'll finish adding those.

I'm totaling the per-module line counts to cross-check the report's code-size figures, and adding the two Seven-Pillars modules on top.

I'm tallying the per-module counts against the summary: the public and total theorem figures check out, and I'm confirming the private-theorem split for LemmaCPlusVerified by comparing the table's 30 public and 40 total against the catalog's stated breakdown.

I'm going down the list of named theorems in the LemmaCPlus module (cone dual norm bounds, the outside-cone oscillation lemma, the RMSNorm bound, and the gain-weighted certificate) and checking each against the per-module counts.

I'm tallying the definitions next, and the list of referenced functions like `coneDualNorm` and `l2Norm` doesn't match the theorem catalog, so I want to see which ones are actually declared in the modules.

I'm now checking the list of core definitions in LemmaCPlusVerified, which names only nine, while the theorems refer to several more such as `coneDualNorm`, `osc`, and `softmax`.

I'm noticing that the Lean file's definitions are probably undercounted, since the inventory regex seems to skip `noncomputable def` declarations. The same gap would explain why `NeuroGenesisReal.lean` reports zero definitions even though its theorems refer to `coord`, `loss`, and `output`, so I'll treat that tally as unreliable.

I'm now looking at whether the escape-hatch scan can be trusted, since the same regex that undercounts definitions might also miss things like `sorryAx`, `implemented_by`, `opaque`, or `native_decide`. I also need to check whether the `decide +native` syntax and the `Lean.ofReduceBool` axiom actually show up in the files.

I'm noting that the "0 custom axioms" claim rests on a regex scan, which may miss forms like `decide +native` or `bv_decide`, and that only 14 of the 31 theorems have `#print axioms` output in the bundle to back it.

I'm checking the remaining axiom claims: the proofs that rely on `omega` and `simp` would likely pull in `propext` and `Quot.sound`, and maybe `Classical.choice`, which is fine since the report says "zero custom axioms." The hash prefixes can't be verified from the bundle, and the theorem catalog entry for `million_tree` is cut off, so I'll leave it there and move on to the receipt count.

I'm tallying the stage receipts across the four waves, which gives 18 live NVIDIA A100 stages, and I'm noting that Wave 1 and Wave 2 both ended in REJECT_ABSTAIN. The executive summary only highlights the Wave 4 ACCEPT, so I'm checking whether it leaves out those earlier failures.

I'm noting that the header presents the evidence as uniformly ACCEPT, even though Waves 1 and 2 ended in REJECT_ABSTAIN and three of the 18 stage receipts report `all_kill_bars_passed: False`. I'll flag that as selective emphasis, and I also want to check whether Wave 3's ACCEPT, signed only with a checksum, holds up.

I'm noticing the GPU label doesn't line up: the Wave 3 header and the S1 report both say A100-80GB, but the receipt itself records A100-SXM4-40GB, so that claim isn't grounded in the bundle.

I'm now checking the Wave 3 stage-2 claim that all 384 opposite-label pairs collapse to identical Layer-19 states, which caps the upper-only LoRA at 50%, and I'm confirming it against the recorded accuracy figures.

I'm checking the stage-2 receipt's numbers: the Layer-19 accuracy is 0.5 and the layer-0 accuracy is 1.0, but the "384 pairs" figure doesn't appear anywhere in the bundle. The stage is named "alien_28layer_certificate," which makes me wonder whether it's a synthetic network rather than the live Qwen model, and a 0.82-second wall-clock time is hard to square with real 7B training.

The Layer-19 "collision" looks built into a synthetic construction rather than measured from the live model, so the 50% cap is by design, not an empirical finding. The live Qwen hook only reports a 0.328-nat logit shift, and the 50% to 100% toy certificate shouldn't be presented as a deep-representation result. Wave 3 Stage 1 is similar: its 0.43-second runtime and event counts make it a data-structure check, not a model-quality measurement.

I'm checking the orphan-routing figure against the bundle: 266 of 300 go to the base skill, so 34 are routed elsewhere. That doesn't establish they landed on a sibling specifically, since they could have gone to any live skill. I'm also looking at the ToolRet 52% number, which the Crucible-02 row only partly shows, so I can't confirm it from what's in view.

I'm checking the ToolRet figure against the bundle and finding that the 52% orphan-to-base rate isn't there, only the 33.33% semantic R@1 from the Crucible-02 row. The report also files that same 52% under sibling bleed in one place and under orphan fallback in another, so I'll flag the inconsistency.

I'm checking the Crucible-02 latency figure against the Wave 3 stage 3 receipt, since they report different values for what looks like the same measurement. The bundle gives 0.233 ms for the CPU run and 0.4034 ms for the silicon receipt, and the report uses the faster number in one place and the slower in another. I'll flag that as inconsistent sourcing.

I'm checking the MW-E5 claim next: the bundle shows zero Kulisch mismatches at K=65,536 against the 320-bit reference, which matches the report. I'm also noting that the K=65,536 leaves are a separate synthetic test, so the result shouldn't be read as a live-model finding.

I'm checking the Float64 rounding claim and the E-process FWER figure against the bundle. The Crucible-05 row does show a 0.900 FWER, but I can't find the 1+0.36 blowup anywhere in it. Next I'm going over the ForkKVCache and NeuroGenesis numbers, which look like they match, and then I'll turn to the Question 2 lemma counts.

I'm checking the Question 2 lemma tallies against the file next. The module counts don't line up: the "~18 lemmas across 4 modules" entry names only three, and the symL1 row does the same thing. The headline claim of collapsing the corpus also doesn't hold, since the theorem count went up by 31 rather than down, and I can't find any old lemma re-derived as a corollary of the master.

I'm checking the Lean lemma count next: the four-way sum comes to 115 lemmas claimed as collapsed into about 12, which nothing in the file supports. The Dixon solver timing also doesn't line up, since the Crucible row reports 22.9 ms while the Wave 4 receipt shows about 21.8 ms, though the report never cites Dixon so it doesn't affect the headline.

I'm checking the Stage 4 figures against the bundle: the 1,456 evaluations, the routed and compressed accuracy both at 77.84%, and the head-only and router-only drops all line up, giving a 3.85% route-change rate.

I'm checking the stage-4 kill-bar and stretch-target claims, which the bundle doesn't supply. I also want to confirm the 1,456 evaluation count: with 15 tasks, the CB task has 56 examples and the rest have 100 each, which sums to 1,456.

I'm working out what the head-only and router-only drops mean at the example level: each 100-example task moves the macro average by 1/15 pp, so the -0.2667 pp head-only figure corresponds to a net gain of four examples and the +0.3333 pp router-only figure to a net loss of five, with the joint drop of zero implying no net change overall.

I'm working through the per-example arithmetic: the −0.2667 pp head-only drop is a net gain of four correct examples across the 100-example tasks, and the +0.3333 pp router-only figure is a net loss of five, with nothing from the CB task fitting either pattern. I'm now checking the raw macro accuracy of 77.8381 by summing the per-task figures.

Checking the macro accuracy the other way: 77.8381 times 15 gives 1167.5715, and the 56-example CB task has to account for the fractional part. At 44 of 56 correct, that's 78.5714, and the remaining 14 tasks sum to an integer 1089, so the figures are consistent. I'm now turning to the interaction term, where the joint drop of zero sits against a main-effect sum of +1 example.

I'm checking the report's headline arithmetic: the head-only gain of +0.2667 pp and the router-only loss of −0.3333 pp sum to −0.0667 pp, not zero, so the title's claim of a 0.0000 pp net drop doesn't hold.

I'm checking whether the standard error supports the claimed significance, starting from the per-task binomial variance. Roughly, each 100-example task has a standard error near 4.2 pp, so the macro average over 15 tasks comes out around 1.1 pp, with the 56-example CB task contributing a little more.

I'm working out the significance question now: the 1.09 pp unpaired SE makes these differences look small, but the comparisons are paired on the same items, so McNemar on discordant pairs is the right test. The bundle gives only net counts (+4 and −5), not the discordant pairs, and router-only discordance is capped by the 56 route changes.

I'm working through the McNemar test on the discordant pairs, starting with the possible splits where the net count of correct-to-wrong changes is 5. The smallest case, five changes with none going the other way, gives an exact two-sided p of about 0.0625, and I'm checking how that p-value grows as the split gets more balanced.

I'm checking the head-only side of the McNemar calculation now, where a net gain of four with no losses would give a two-sided exact p of 0.125. That's the same order as the router-only case, so neither comparison reaches significance at 0.05.

Checking the significance claim now: the best-case exact McNemar p for the router-only loss is 0.0625, and the head-only gain can't get below 0.125, so neither difference clears 0.05 under any discordant split.

I'm estimating how many paired evaluations a McNemar test would need to detect a head-only effect of about 0.27 pp at 80% power. With a discordance rate near 2%, the required sample size comes out to roughly 20,800 paired examples, far more than the 1,456 in this benchmark.

Now I'm working out the power for a larger test: with about 87 discordant pairs expected at N = 4368, the expected net difference is around 12, and the standard error is roughly 9.3, which gives a z of about 1.29.

I'm now estimating power for the router-only effect, which gives roughly 21%, and for the multi-seed protocol overall that puts power near 20–25%. Under a true null, the chance that all six runs come out strictly negative is only about 0.8%, so that predicted outcome is very unlikely by chance.

I'm checking whether Wave 4 already ran the three-seed protocol that C-S1's prediction refers to, since the report marks Wave 4 as accepted.

I'm now checking whether Wave 4 measured any task accuracy at all, since the stage-4 Dixon run only reports packet size and drift with no accuracy figures. That would mean the S1 decomposition was never replicated and still rests on a single run.

I'm now checking whether the timeline holds up: the report calls C-S1 a prediction still awaiting Wave 4, yet it also cites Wave 4 as accepted. Wave 4 Stage 2 as delivered covers the Abelian router, with no S1 or S3 RAG measurement at all, so the inconsistency stands.

I'm now checking the Wave 4 stage numbering against the report's predictions: the MW-E4 Layout-B Triton check is listed as a Stage 4 target, but Stage 4 as delivered is a Dixon lemma run, and the layout-B work appears as Stage 5. I also note the latency target of under 3× native FP32 was missed, at 328× and 173×, and the Crucible-08 Triton claim doesn't line up with what Wave 4 actually reports.

Now I'm checking the Triton claim in Crucible-08 against the F6 note, which says the fused kernel still has to be written. If the report says both, the bundle contradicts itself on whether the Layout-B kernel exists yet.

I'm checking the Layout-B claim against the Wave 4 receipt, where the only measured number is 32.26 ms, about 328× native FP32. If that figure came from the fused Triton kernel, the under-3× prediction is falsified by roughly 109×; if it didn't, the prediction is still untested.

I'm checking the Lean verifier's kill bars against the bundle's receipts, where K_V1 shows zero soundness violations yet is marked as failed. That mismatch suggests K_V1 also has a non-vacuity or parity condition the report doesn't mention.

I'm checking the admitted-sample denominator: only 10,870 of the 86,550 natural checks were admitted, so the soundness count covers about 16,847 cases once the PGD ones are added. A zero count on that many still leaves a nonzero 95% upper bound on the violation rate, roughly 1.8e-4, so "zero violations" isn't a literal zero.

I'm checking the remaining figures in the report's summary against the receipts: the median tightness ratio and max match, the 22.70-nat median and 67.27-nat max match, and the 26.7% of skills under 0.50 nats matches too. The −0.519 pp accuracy cost also checks out against the two accuracy values. The "1.39×" lower bound doesn't appear anywhere in the bundle, so I'll flag it as ungrounded.

Now I'm checking the claim that Lemma C++ reduced the max outside-CE drift across all skills.

I'm checking the Lemma C++ full-vocabulary result next: the drop from 40.8 nats to about 7e-15 is a rounding-floor effect, so the ratio means little. The 79.5833% accuracy figure is identical before and after, but I want to confirm which evaluation subset it was computed on.

I'm checking the Lemma C++ full-vocabulary result and the evaluation subsets behind the 79.58% figure, which seems to use a different denominator than the 1,456-example benchmark. I also want to separate the two claims: C+ is an upper certificate on one protocol, while the locked outside-CE statistic is a different measurement, so their ratio isn't a causal reduction. C++'s near-zero drift is close to a tautology of the lock's renormalization, so the 0.0000 pp accuracy delta is expected rather than evidence.

I'm checking whether the lock's "preserved support mass" property holds: since the renormalizing constant Z is unchanged and the outside masses stay fixed, the total probability on the label set S stays exactly at the base model's value. That means the skill can only reshuffle probability within S and cannot raise it, so under full-vocabulary decoding the answer is still capped at whatever mass the base model already gave the labels.

I'm checking whether the lock's top-1 argmax can actually move to a label token over an outside one. Since the lock keeps the total mass on the support fixed at the base model's value, a label can only win under full-vocabulary decoding if that fixed mass exceeds the largest outside probability. So "zero task loss" holds only under constrained decoding over the support, not unconditionally.

I'm checking the lock's conservation property: the Lean lemmas show the total mass on the label set stays fixed at the base model's value, so the skill can only reshuffle probability among its own labels, not add to them. That means the "zero drift" result holds for restricted decoding over the support, and a caveat is needed for generative tasks. I'll also verify the C-S2 conjecture's statement against that same fixed-mass property.

I'm checking whether the "failing immediately if S = V" part of the conjecture holds: when the support covers the whole vocabulary, the lock just shifts every logit by the same constant, so nothing changes and the off-support drift is vacuously zero. That makes the claim's claimed failure wrong, though the lock still gives no protection in that case. I also note the "only if" direction looks false, since swapping weights inside the support can keep the total fixed without any correction.

I'm checking the multi-step claim against the prefix-mixture example, working through the step-1 and step-2 outside masses to see whether the marginal outside probability really shifts even though each conditional stays fixed.

I'm checking the step-2 marginal: the outside mass moves from 16/32 to 18/32 even though each conditional stays locked, so the per-step claim only holds for conditionals given the same prefix. I'm also considering whether the adapter's edits to hidden states at step 1 could change the later distributions in ways the lock does not cover.

I'm now checking the adapter's effect on the cached keys and values at earlier positions: if the baseline logits come from a cache the adapter already touched, the lock would preserve the wrong reference distribution. Then I'm turning to the S3 results, starting with the 76.87% figure for the v3 variant.

I'm checking the S3 figures against the bundle now: the 76.87% versus 78.68% gap, the BWT, the adversarial hijack rate and its upper bound, the orphan fallback rate, and the latency. I'm also checking the exact-BnB claim of 100% agreement and its timing on the clustered benchmark.

I'm checking the remaining S3 figures against the bundle: the 10,000-skill exact-BnB run matches on timing and agreement, though the "Gaussian clusters" label only appears in the Wave 2 receipt. The 52.00% orphan-to-base number for ToolRet doesn't appear anywhere I can find, so I'll flag it as ungrounded.

I'm noticing that the unguarded positive control produced the same 30/120 hijacks as the guarded system, so the v3 guard appears to block none of them, which the report never points out.

I'm checking the BWT figure of −0.071429 across the three task orders, which is identical in each, and it works out to −1/14 pp, consistent with one test example in one task changing after later enrollment. I'm noting that the identical accuracies across orders fit an order-invariant routing method, and I'm looking at how the report explains the drift.

I'm now comparing the v3 result against the GPM full-head baselines, which were 76.96, 77.02, and 78.14 across the three orders. The v3 score of 76.867 falls below all three, so the report's "beats GPM" flag is false for that variant, while the v2 reference at 78.68 clears them.

I'm now lining up the Wave 2 and Wave 3 accuracy figures against the Wave 1 numbers. The compressed 64 KiB variant in Wave 2 scores about 0.35 points above its raw counterpart, and the Wave 3 raw routed accuracy comes in at 77.84, so the "15-task accuracy" values don't line up across waves and I need to check which configuration each one refers to.

I'm noticing that compressed encodings showed a small accuracy gain in Wave 2 as well, so the "compression helps" pattern appears in two places, though it could just be noise on the same test set. Across the waves, the 15-task accuracy for essentially the same method shifts by roughly 1 to 2 points depending on the pipeline variant, which I need to account for before trusting any single figure.

I'm checking the S4 figures next: the 8.2624 bytes per element for MW-E5 and its 4.841× compression against the 40 bytes baseline, plus the early-exit rate, which rests on just 2 of 5,648 blocks being replayed. I'm also going through the S5 comparisons on Cortex, Track 1, and CL-Bench, where the routing accuracy sits well below the BM25 retrieval baseline.

I'm checking the S5 comparisons next, and the "100% BM25" baseline they're measured against doesn't show up in any receipt in the bundle. The only 100% figure I can find is Jubilee's own recall, so the Cortex, Track 1, and CL-Bench comparisons to BM25 are ungrounded.

I'm noting that the report's Jubilee figures for Cortex and Track 1 use the routing accuracy rather than the end-task accuracy, which is the higher of the two numbers in each case. The CL-Bench comparison follows the same pattern, so the selection consistently favours Jubilee against the BM25 baseline.

I'm checking the CL-Bench numbers now: the 16.667% final accuracy works out to just 2 of 12 queries, yet the kill-bars check still reads as passed. The excision count of two domains doesn't clearly match that 12-query total, and the stateless base sits at 0% while the tuned SeqLoRA baseline also lands at 0%, so the claimed win over SeqLoRA rests on two correct answers.

I'm checking the Track 1 margin: the 20.0-point figure is measured against the collapse control at 0%, not the tuned SeqLoRA baseline, which actually ties Jubilee at 20.0%. The kill bars still read as passed.

Now I'm checking the Cortex comparison, where the control's immediate accuracy sits above Jubilee's.

Checking the arXiv reference and the Cortex sample size: the 58.3% and 21.7% figures look like they come from 60 probes, 35/60 against 13/60, which would be a significant gap. The 65% routing number is harder to pin down, since it could be 13/20 or 39/60.

I'm checking the RAG figures in S3, where the 57.5× KV growth at K=50 matches the bundle, but the 31,654× FLOP multiplier doesn't follow from squaring that length factor, so I'll need to work out what length scaling produces it.

I'm checking why the FLOP multiplier doesn't follow from the KV growth: squaring 57.5 gives about 3,306, not 31,654, so the two figures can't share one length ratio and one of them must use a different baseline.

I'm now checking the F5 claim that software cache scrubbing leaves 0.000351 bits of timing leakage rather than zero, and I'm wondering how that figure was estimated from finite samples, since a plug-in mutual information estimate is biased upward.

I'm working out whether the 0.000351-bit timing leakage reflects a real signal at all. At a few thousand samples, a plug-in mutual information estimate carries roughly that much upward bias, so the figure can't be told apart from zero. The report's claim that software scrubbing leaves a nonzero leak, and the "irreducible wall" label built on it, don't follow from a positive point estimate with no confidence interval.

Now I'm checking the NVML energy numbers: the idle draw of 61.04 W and the 107.58 J per verified test both match the bundle, and the energy delta over the run works out to 60 queries and 5 verified tests.

Now I'm working through the energy figures: the net-above-idle cost of 107.58 J per verified test over five tests accounts for most of the 4,139.6 J total, leaving an implied run of about 59 seconds. That puts average draw near 70 W, only about 9 W over the 61 W idle floor, so the GPU was barely loaded during the window and most of the energy is idle draw.

I'm working out the energy figures from the NVML readings. Over the metered window, the average draw comes to about 70 W, only around 9 W above the 61 W idle floor. That points to a GPU that was barely loaded, since inference under real load on an A100 would typically draw far more, so the "verified tests" were likely not GPU-bound.

I'm checking the peak VRAM of 17.36 GB against typical BF16 footprints for 7B–8B models, which is consistent with the two backbones being loaded one at a time. I'm also wondering whether the 15–24 second elapsed times include model loading, since that would leave only one or two forward passes actually being tested.

I'm checking the single-configuration hot-versus-cold test, where the zero logit difference comes from one prompt on two adapters and counts as a smoke test rather than a certification. I'm also noting the hardware as an A100 in GPU mode, and looking at the Wave 4 hybrid-memory seeds, where bytes per fact average about 282.8 with a small spread.

I'm checking the standard deviations for the three Wave 4 seeds: the values work out to a population std of about 2.49, which matches the reported figure. Since it's computed with n=3 and no sample correction, the spread is understated by roughly a factor of 1.22, so I'm flagging that as a minor issue.

I'm checking the standard deviations on the timing figures and confirming they are population values over three samples, which works out to about 0.133 for one of them. With a sample correction they would be roughly 22% larger, so I'm flagging the spread as understated. I'm also noting that the relative-error columns come out as zero for several quantities.

I'm checking the Wave 4 composition result, where the dyadic v3 group64 outlier shows 2.06% relative error even though the kill bar is marked as passed, so some composition path is noticeably off. I'm also looking at the Dixon lemma stage, where the packet size is identical across seeds and the drift is exactly zero, which fits exact rational arithmetic rather than floating-point noise.

I'm checking the Crucible table against the receipts, starting with the C++ lemma's 32,671-byte packet and its 0.0000 pp net drop on the live A100 Qwen-7B run, which both match. The outside-CE drift of 7.11e-15 also lines up with the bundle, and I'm moving on to the ForkKVCache bit-mismatch count.

I'm checking the live ForkKV receipt, where the 24-session, 28-layer hot-versus-cold claim has no matching entry in the bundle. The Wave 2 fork test replayed zero sessions and recomputed zero suffix tokens, so that check never exercised a real replay.

I'm checking the Wave 2 ForkKV track next, where the algebraic invariance check runs only on synthetic QR adapters and its task-quality status is still unmeasured. The positive-control tie error of 0.6821 is high, and the Track 4 lookup failed its recall bar at 0.965 with a 3.65 ms lookup time.

Now I'm checking the Astra document's empirical claims against the bundle, starting with the verdicts: Waves 1 and 2 are REJECT_ABSTAIN, Wave 3 is ACCEPT on a development checksum alone, and Wave 4 is ACCEPT with a verified Ed25519 signature, with zero hot/cold logit difference on both backbones.

I'm checking the Wave 1 stage 1 results next: 266 of 300 orphan-to-base cases and 30 of 120 adversarial hijacks, along with the order accuracies for the two routers.

Now I'm checking the Wave 1 stage 1 figures: 266 of 300 orphan-to-base cases and 30 of 120 adversarial hijacks, with order accuracies of 76.87% and 78.68% for the two routers.

Now I'm checking the Astra document's verdict claims against the bundle, where Jubilee's routing and accuracy figures in Wave 1 and Wave 2 are the next thing to confirm.

I'm checking the Astra document's claim that the 13 pure-Init baseline modules were rechecked against the bundle, where the pure-Init module list is the thing to confirm.

I'm checking that the 13 pure-Init modules are all accounted for, which they are, and the 7 Mathlib modules match as well. Next I'm counting the 32 theorems in the cross-proof file to confirm each one has a matching axiom audit entry.

I'm matching the 32 theorem names in the cross-proof file against their axiom audit entries, and they all check out to the same total of 32.

I'm checking the `grid` definition next, looking at whether `grid_iff` holds at the base case where k is zero, so I'm working through the small-`m` cases to see if the equivalence survives.

I'm checking whether `grid_iff` holds for the case m ≠ 0, where the goal reduces to a statement involving the nonlinear term `m^2*n`. I'm wondering whether omega can handle that product as an atom or whether the proof needs a different step.

I'm checking how omega handles the nonlinear product `m^2*n`, which it should treat as an opaque atom. That leaves the `m ≠ 0` case as an iff between `m ≤ 0` and a conjunction that still needs confirming.

I'm checking whether omega can settle the `m ≠ 0` case of `grid_iff`, treating the nonlinear `m^2*n` as an atom. I believe it handles the iff and the conjunction in the goal, so the proof should go through without a different step.

I'm checking the succ case of `grid_iff` next, where the positive branch needs `(k+1)^2*n ≤ rhs` to bound `m^2*n` through monotonicity of squaring, and then I'll turn to the negative branch.

I'm verifying the `grid_iff` succ case: for the positive branch the bound follows from monotonicity of squaring and the split condition, and in the negative branch the equivalence holds because the only extra value, m = k+1, is ruled out by the failed test. I'm also checking that `contradiction` picks up the anonymous negated hypothesis in that branch.

I'm confirming the `safe_block` statement now: the energy and norm bounds both sit under the cap, and the grid value satisfies the maximality condition. The key step is feeding `grid_iff` into the proof to get the fit fact.

I'm confirming that the `safe_block` guards hold for every sublist and that `m` is the largest grid multiplier with m² n ≤ min(e, c) q², which is what the Lean statement asks for. The proof doesn't establish any spectral readout bound, so that part has to come from `psi_p4_spectral` separately.

I'm working through the Edge and trajectory part of the Lean file now. I'll check that the weight splits into inside and outside factors, that the outside edges cancel because they're locked and positive, and that this reduces the trajectory equality to the inside-edge equality.

I'm checking how `rw [split_weight]` behaves on the iff's left-hand side: it should rewrite only the `weight Edge.p es` instance, since the right-hand side uses a different filtered list, so the outside factors can then be cancelled.

I'm now checking how `rw [split_weight Edge.q]` rewrites the right-hand `weight Edge.q es` term, since that is the first match in the goal, and how the left-hand product then looks after the split.

I'm checking that the two sides of the equation rewrite cleanly, with the outside-edge weights cancelling against the positive factor from the locked edges. Next I'm rewriting the right-hand `weight Edge.q` term with `← eq`, so the goal becomes a comparison of the inside products.

Now I'm confirming that the `trajectory_iff` equality holds after cancelling the shared positive outside factor, which makes it a fairly modest list-level lemma about products of Nat weights.

I'm checking the `cancellation_path` example next: the two inside-edge orderings give the same weight product, 24 on both sides, with the outside edge contributing the same factor in each.

Now I'm checking the `roc_line` inequality term by term, splitting on whether each `a i` holds and using omega on the truncated-subtraction terms.

I'm checking the `roc_line` inequality term by term, treating the products like `v * p i` and `u * q i` as atoms for omega. Once both sides expand with `Nat.mul_add`, the goal reduces to a linear bound that follows from the induction hypothesis.

I'm checking the `false` case of the `mass` sum, where the `if` reduces to 0 and omega closes it. The `true` case depends on whether `if true = true` reduces cleanly under simp, so I'm confirming that next.

I'm checking whether `simp only` can close the `true = true` condition in the `if`, which depends on `eq_self` being applied automatically.

I'm checking whether the ROC supporting-line inequality is a faithful version of the standard Neyman-Pearson bound for threshold u/v. The termwise argument holds, and the lack of normalization or duplicate-freeness hypotheses is a weakness the stated masses don't fix, though the inequality itself stands.

I'm checking the `rounded_parent` arithmetic, which holds on all three conjuncts. Next is the `crossover` lemma: it reduces to a trivial omega fact about a product atom and truncated subtraction, a fairly minor result.

I'm rechecking the ROC-line lemma and the crossover step, and both hold as written. The interaction figure comes out to −666 on the rounded receipt decimals, and I'm noting that the underlying fractions are not exactly those decimals.

I'm deciding that the `interaction` check is arithmetic on rounded receipt decimals rather than real mathematics about the system, so it doesn't belong in the Lean core. The exact interaction is −1/15 percentage points, and the −666 only reflects how the receipt was rounded.

I'm checking the packet-size sum next: the weighted terms come to 32671, and the scaled-down cases 7×3584/8 = 3136 and 4×3584/8 = 1792 both hold. I'm also noting that the older packet-limit lemma is cut off at the end, so I'll treat that last part as unverified.

I'm checking the allocation arithmetic now: the reserved bytes for the 25 and 14 class entries, plus the fixed overhead and the scaled header terms, come to 32671 in total, which matches the stated packet size.

I'm verifying the allocation arithmetic: 15964 plus 16804 gives the bit budget split, and with equal per-scalar sensitivities the optimum comes out near 13100.6, which rounds to 13101 with 3703 for the other class. I'm also starting to check how the closed-form distortion expression follows from bits per scalar being 8r/n_R.

I'm now working through the closed-form distortion: the bits per scalar come from 8r/n_R, so each term decays as 2^(−16r/n_R). Setting the derivative of the total distortion to zero gives a matching condition between the two classes, which I'm solving for r to get the optimal split.

I'm checking the high-resolution reverse water-filling formula, which matches the stated closed form. The model is only approximate at these low bit depths, so I'm treating that result as a hypothetical model rather than a measurement. Next I'm testing Astra's large analytic claims one at a time, starting with the exact support formula.

I'm checking the exact support formula for the maximum norm of a subset sum, rewriting it as a maximum over dual functionals of a sum of positive parts. The identity holds on the first step, and I'm now working through the positive-part decomposition to see whether the absolute-value form follows.

I'm confirming the dual-norm identity, that the positive-part sum equals half of the absolute sums plus the absolute total, and that this gives the two-sided bound between the split and symmetric L1 forms. Next I'm checking the Max-Cut reduction, where the squared norm of the incidence-matrix combination counts the edges crossing the subset.

I'm checking the PSD exception next: if every matrix is positive semidefinite, the full sum already dominates any subset sum. For general symmetric matrices, I split each into positive and negative parts, which bounds any subset sum between the negative and positive totals, and that bound is attained by the list of those two matrices.

Next I'm checking the star-graph example: the sum over a subset S of the edge matrices has eigenvalues ±√|S|, so its radius is √k, while the positive-part split gives (k+1)/2.

I'm checking the gram-matrix eigenvalue for the star case, where the leaf-vector Gram matrix has eigenvalues (1+k)/2 and gives the positive-part radius.

I'm confirming the Hadamard box-bound claim next: the squared box bound sums the per-coordinate maxima, and I want to see whether the stated sharpness along Hadamard rows actually holds.

I'm checking the box-bound example next: with the ±h_r vectors, any subset sum has norm squared at most d², so the radius is d, and the per-coordinate totals also come out to d, giving a box bound of d^1.5, which is √d times the radius. I'm also noting that the sum of norms over the radius grows without bound for orthogonal unit vectors. Now I'm starting on the rectangular entry totals.

I'm checking the corner bound next: the exact least scalar from the positive and negative summaries is the largest norm over the corners of the box, and each corner can be realized with two rows. I'm also testing whether the two-sided bound between that box value and the full norm holds, using a random sign choice built from the top singular vectors.

I'm checking the corner choice for the random-sign argument, since the corner depends on the signs and the expectation step has to account for that.

I'm checking the corner choice for the random-sign argument, which gives the lower bound of half the box norm. Next I'm testing whether the factor of 2 is tight using a Hadamard sign pattern with one-sided intervals, where the corners reduce to the form (J+W)/2.

I'm checking the bound on the Hadamard-type example, confirming the ratio tends to 2 as d grows. Next I'm testing the sixth claim, a two-sided bound built from the total sum and the summed squared norms.

I'm checking the hereditary step for the two-sided bound: deleting a vector of norm t, the new bound's numerator is at most the old one plus t plus √((k−1)(E−t²)). Then I'm verifying that Cauchy–Schwarz gives √((k−1)(E−t²)) + t ≤ √(kE), so the bound survives the deletion.

I'm now checking the SDP relaxation for the largest subset sum: the sum over a subset can be written as a signed combination of the vectors, so the squared norm becomes a maximum of a quadratic form over sign vectors with a PSD matrix. Nesterov's π/2 result then says this maximum is within a factor of 2/π of the semidefinite relaxation, and I'm confirming that the global sign flip lets me fix the first sign to +1.

I'm confirming the Grothendieck-style tightness step: I'll reduce the signed instance to a paired set of vectors, so subset sums range over signed combinations, and check that the signed optimum is recovered.

I'm working out the Grothendieck-style tightness step now: the signed instance, with paired vectors ±w_i, makes the subset-sum optimum equal the signed maximum. Taking unit vectors for each pair, the SDP objective becomes a convex function over a ball, so its maximum sits on the sphere and matches the signed SDP, which means the ratio can approach π/2.

I'm now checking the references: the Briët, de Oliveira Filho, and Vallentin paper on the PSD Grothendieck problem looks real, though I can't confirm the "manuscript 2443" label. Garey, Johnson, and Stockmeyer from 1976 also checks out.

I'm checking whether the sublist version of the relaxation is no larger than the full one: extend any feasible solution for a sublist by setting the excluded vectors opposite the anchor, and then compare the objectives term by term.

I'm now checking the sublist argument for the hereditary relaxation, then moving on to the claim about why a sharpest unrestricted polynomial O(1) scheme cannot exist under P ≠ NP.

I'm now looking at whether a pointwise-optimal constant-time scheme could exist, and noting that in fixed dimension the exact answer is already polynomial in the number of vectors, so the hardness claim only bites for variable dimension.

I'm checking the per-unit-support KL bound next, working with a variable δ whose range is w and whose mean is a fraction t of that range, to see whether the chord estimate of the exponential gives the stated sharp form.

I'm checking the maximization for the per-unit-support bound: setting the derivative to zero gives the optimal mass t, and substituting it back yields the sharp form log((e^w − 1)/w) − 1 + w/(e^w − 1). That value is attained by a two-point distribution at the endpoints, and for small w it behaves like w²/8.

I'm checking the full-sequence KL decomposition next: each step's divergence reduces to the expected sum of the log-ratio over the support, and the outside terms drop out. Strict convexity of exp, via Jensen, makes each bracket nonnegative, with equality only when the edits are constant on the support.

I'm checking the replacement bound: the exact outside cross-entropy change is a log of a mixture, and for bounded perturbations it sits in a closed interval. I'm also looking at how componentwise logit errors propagate into the log-partition and the outside log-ratios, which stay within the stated error bounds.

I'm checking the Neyman–Pearson step on the example: with P=(1,0) and Q=(.5,.5) at recall .98, the supremum over λ comes out to .49, reached at λ=.5. At λ=1 the bound reduces to max(0, r−TV), so achieving .98 recall with at most .02 fallback would need TV ≥ .96.

I'm flagging the "TV_BGE-M3 < 0.85" figure as an unmeasured number that the report asserts without evidence. The proposed empirical check is also backwards: a held-out classifier's accuracy gives a lower bound on total variation (TV ≥ 2·acc − 1 for balanced classes), not an upper bound, so it can't establish that the 98%/98% target is impossible.

I'm checking the claim that classifier-based estimates only give a lower bound on total variation, and that an AUC doesn't supply the upper bound the report needs. I'm also testing whether the relation between AUC and TV, like TV ≥ 2·AUC − 1, holds as a bound in the direction I'd want.

I'm working out the AUC bound: the ROC curve sits below the line TPR = FPR + TV, which caps the area at 1/2 + TV − TV²/2. Inverting that gives TV ≥ 1 − √(2(1 − AUC)), so an AUC can only ever establish a lower bound on total variation, not the upper bound the report needs.

I'm checking the orphan bleed prediction against the measurement's own uncertainty: 34 of 300 gives a 95% interval of roughly 8% to 15.5%, so a ±3 pp tolerance is tighter than the data can support. The mapping from pairwise TV to bleed across twelve live skills also isn't specified, since the orphaned tasks could spread to any of them.

I'm now checking the directional logic for the orphan bleed: a TV floor only gives a lower bound on bleed at a given recall, so the observed 11.3% bleed would require the total variation between orphans and the live siblings to be at most about 0.85, which is a constraint I still need to verify against the multi-way router's acceptance region.

I'm checking whether the multi-way router's orphan bleed can be bounded by a pairwise total-variation floor, and I'm noting that the floor has to be computed on the router's own feature space. I'm also setting aside the break-even length formula for the serving-cost item, since I haven't worked through its roots yet.

I'm checking the remaining items in the list, starting with the claim that positional exactness needs at least a logarithmic number of bits per token, since the state has to recover the whole word. Then I'm confirming the locality argument for the compiler and the zero-failure bound, where the 2.95% figure holds for 100 trials at 5% significance.

I'm checking the Neyman–Pearson example's minimax bound and its consistency with the no-universal-fidelity claim. Next I'm going through Astra's counterexample table, starting with the non-commutativity of reset operations and the fact that a raw group need not be free Abelian.

I'm checking the engine's erasure claim against its audit trail: a 64-leaf span erase touches only one packed root, yet it still inserts 64 positions and keeps 64 audit events. That means the cost scales with the erased length rather than the O(s log T) I'd assumed, and I need to see whether those retained audit events still hold the erased payload.

I'm checking the audit trail next: the erase test keeps 64 audit events and 64 erased positions after a full-span erase, so I need to know whether those retained records still hold the raw payload. If they do, the data survives in the log even though it's gone from serving state, which would undercut the erasure claim for Attack 5. I'm also noting that the "eviction alone rules out deletion" point checks out for the last-token state, since deleting the first token from either abc or xbc leaves the same c.

I'm checking the claim that the KV cache makes exact excision impossible: later tokens' cached entries depend on the evicted token through attention, so removing it would mean recomputing them from context that's also gone, though the report only assumes that collision rather than proving it. I'm also testing the rounding claim against a concrete case: rounding 1.25 to the nearest integer still gets the comparison with 3 right, so "every sound gate must round outward" doesn't hold as a universal.

I'm now going through Astra's counterexample table, checking the non-commutativity of reset operations and the claim that a raw group need not be free Abelian. I'm also checking the singleton-observation and total-decoder claims, plus the randomized-test bleed bound against its TV line.

I'm now going through Astra's remaining checks, starting with whether the "exact segment-summary" criterion holds: a finite compositional summary should exist exactly when the syntactic congruence has finite index, which is the standard Myhill–Nerode result, so that one seems fine. I'm also confirming the fair-branching scope repair and the Ville-style bound on the hitting probability.

Now I'm going through the interface table, where the tree visit bound of 1+4h per cut lines up with the cuts spec, and the oracle-with-advice example matches the suffix check. Next I'm reading the Python test file for anything that makes the tests pass vacuously, starting with how the action maps on two points are built and composed.

I'm now checking the Python test's `actions()` helper, which enumerates all triples of maps on two states and asserts that the debit condition matches a composition criterion over the generated monoid.

I'm checking the Python test's remaining assertions next, and several of them look tautological: the unit-vector check and the distinct-masks count would pass no matter what the algorithm does. I'm also noting that a boolean comparison in the last line is the kind of check that needs a closer look.

I'm now checking the remaining assertions in the Python test file, and most of them are tautological: the distinct-masks count, the sum-of-masks count, and the length-based set check would pass no matter what the algorithm does. The snapshot-sample check and the last-element comparison also test nothing about the system under review. I'm also noting the grid minimum of the max of g² and (g−1)², which I still need to verify.

I'm noting that the bulk of the `actions()` block, apart from the first two checks, is arithmetic that passes trivially, like the half-of-masks count and the rounding comparison. Those checks don't exercise anything in the system, so they shouldn't count toward the finite falsification coverage being claimed.

I'm checking the Python test's `norms()` helper next, which builds random integer matrices and compares the maximum absolute subset sums against the positive and negative part totals.

I'm checking the Python test's norm helper: for each random integer matrix, the per-coordinate maximum absolute subset sum should equal the larger of the positive and negative totals, and that part checks out. I'm now verifying the second identity, that the maximum over subset sums of the summed positive inner products equals the squared norm R², which follows from the support-function formula for the norm.

I'm verifying the anchored-signs test, which checks that the maximum norm over all sign combinations equals R. Then I'm moving on to the random unit vectors and their Gram matrix, where I'm checking the arcsine rounding identity.

I'm checking the Nesterov-style rounding inequality, which holds because the expected value of the rounded quadratic form sits between the SDP value and the maximum R². Then I'm moving on to the symmetric matrices in the anchored test, building them from random integer entries and looking at their spectra.

I'm checking the Python test's matrix-spectrum helpers next, confirming that the max over subset sums of the eigenvalues matches the expected envelope bounds and the corner-norm comparison. I'm also looking at the loop's last entries, where the lost-correlation example starts listing its rows.

Now I'm checking the remaining Python test assertions: the Hadamard example, where the lost-correlation rows and their subset-sum radii look right, and the 8×8 matrix's spectral norm ratio should come out to √8.

I'm checking the star-matrix test next, where the helper functions pick up the freshly computed eigenvectors, and the subset-spectrum bound should come out to √6. I'll confirm the lambda closures see the reassigned `U` and then check the remaining spectrum comparison.

I'm checking the grid bank routine next, confirming that the integer bound it computes matches a brute-force calculation and that the scaled operator norm stays under the square root of the capacity. I'm also looking at a final int64 bounds check that was still being written.

I'm checking the autoregressive sampling test and how it normalizes the two-token probabilities before taking the negative log.

Checking the autoregressive test's update step, I'm confirming that the normalized two-token probabilities and the shifted log-terms line up with the KL accumulation, and that the next-level path probabilities match the reference distribution.

Still checking the remaining identities in the Python test, including the chain-rule KL check over the prefix weights.

Checking the `local_lock` case next: the locked probabilities stay as they are, and the outside mass holds at one half, so the trivial comparison passes. Now I'm moving on to the `allocation()` routine, where I'm testing a split of the budget across the coefficient pairs and comparing the cost at the returned point against a brute-force minimum over the full range.

I'm checking the allocation routine's integer optimum against the continuous one, with the cost comparison holding at the stated tolerance. I'm also confirming the two boundary-case checks on the returned x values and the final inequality on the 3584 arithmetic.

Now I'm checking the routing-cost helper, where the max over subsets of the summed positive parts should equal the total positive excess, and the greedy allocation ordered by the ratio of the two distributions.

Checking the remaining checks in the routing-cost and ranking section, including the TV examples, the Bayes optimum, and the break-even case, and confirming that the ring chunk and zero-failure checks hold.

I'm checking the engine test's `safe_serve` call next, where a float base of 2^51·0.875 should be scaled so the result matches 7·2^60, and I'm confirming that the ValueError about `base_z` is raised as expected.

Now I'm checking the right-regular-action claim in the paper: for the action s·a = sa, commuting with every other right multiplication forces a to be central, and left invertibility forces right cancellation.

I'm checking Astra's softmax example next: with three equal logits, doubling only the two supported weights should shift the outside probability from 1/3 to 1/5, and that arithmetic holds. I'm also confirming the tree-lift claim that the two lifts act identically for the debit criterion, and then I'll move on to the softmax derivation.

I'm checking the audit rows for the compositional bank next, where separate positive and negative totals at or below 2^62−1 should keep every partial sum inside the int64 range, since each intermediate value is a subset sum.

I'm checking the two-case bound on the frame readout: when the bank norm is at most E it gives N_b/L², and when it exceeds E it gives E²/(L²N_b), so both cases land at or below E/L².

I'm checking the grid-readout bound for the frame code now: with at most 127 rows and the energy capped accordingly, the subset norms stay within the int64 range. Next I want to confirm the magnitude of each scaled coordinate so that the conversion to binary64 is exact.

I'm checking the remaining bounds in the matrix section, where the operator norm is capped by the Frobenius norm and both stay under the squared tolerance. I'm also confirming the per-factor identity for the prefix probabilities along one path.

I'm checking the per-row bit savings in the encoding section, confirming that dropping one bit on four of the seven shared rows comes to under 2 KiB and that dropping it on all seven comes to 3136 bytes.

I'm checking the report's C-S1 claim that moving 2–4 KiB of the fixed 32,768-byte budget from head precision to router precision is feasible. Dropping one bit on the four head-dedicated rows saves under 2 KiB, and reaching 3 KiB would mean touching all seven shared rows, including the router's, so the premise looks arithmetically inconsistent with the layout as I read it, though I can't confirm that without the `lemma_cpp.py` source.

I'm checking the remaining claims in the report's audit table, and the data-processing argument for the frontier looks sound. I'm also looking at whether the claim about two interval deletions isolating any position holds.

I'm checking whether Astra's "[PROVED]" label on its prose derivations matches the report's own key, which reserves that tag for results kernel-checked in Lean 4.36.0.

I'm noticing that Astra tags nearly everything as "[PROVED]", including pen-and-paper derivations, literature citations, and even a bibliographic reference, even though the report reserves that tag for results checked in Lean. I think the whitepaper should separate these into something like "[PROVED-KERNEL]" and "[DERIVED-PROSE]".

I'm checking the tag usage in Astra's document now, since it labels nearly everything "[PROVED]", including a bibliographic reference, a hypothetical worked example, and a test-run report with no log attached. By the bundle's own definition, that tag is reserved for kernel-checked Lean results, so most of these uses break that rule.

Checking the Lean file for unused variables, since warnings are treated as errors, and confirming that the section variables and the hypotheses in `two_lifts` and `trajectory_iff` are all actually used.

I'm checking whether Lean's unused-simp-argument linter could turn warnings into errors, since some `simp` calls list arguments like `A.right` that may go unused in one of the branches.

I'm now checking Astra's claim that a simultaneously diagonalizable input attains the sharp bound: for commuting matrices, I'd pick the eigenvector that maximizes the summed positive parts and choose signs that favor it.

I'm verifying the bound for the Astra report's PSD case: the sign choice on the extremal eigenvector attains the stated value. I'm also checking the box bound, which follows since each coordinate sum is at most the maximum subset norm, and then noting that the report's "[PROVED]" tag is being used on several prose derivations.

I'm now checking the report's claim that there's no gain-only floor for off-support drift, since Astra seems to be building a counterexample to the C-S2 argument about RMSNorm outlier gain.

I'm checking whether Astra's Lean theorems are vacuous or mis-specified, starting with `box_exact`, where the function equalities over all coordinates look fine.

Now I'm checking the Lean `Gauge` structure's scaling condition for the softmax setup, where the protected total acts as a degree-one homogeneous norm.

I'm now checking the protected-normalization condition, which says two positive vectors share the same normalization exactly when they are proportional, so the abstraction is legitimate but fairly trivial. Next I'm going through whether the `span` hypothesis is stated correctly.

I'm checking the remaining claims in Astra's report, focusing on its two-interval deletion and the softmax gap-preservation statement. I'm also confirming that the paired-effects derivation follows from the displayed equations.

I'm checking the remaining claims in Astra's audit, such as the −1/15 pp interaction term, which is one test item out of a 100-item task. I'm also confirming the wire-time comparison in C-S4, where perfect overlap hides the savings, and verifying the lower bound on encoding length in F7.

I'm now checking the report's "[PROVED]" tags on the prose derivations, and whether the pen-and-paper sections that carry that tag fit its definition. I'm also confirming the roc-line boundary cases, where a zero slope or zero threshold makes the inequality trivial.

I'm checking Astra's rectangular operator-norm claim, which reduces to maximizing uᵀAv over unit vectors and, for symmetric matrices, using ±uᵀAu. I'm also confirming that the symmetric dilation keeps the norm and stays linear in v, so the hardness result extends to symmetric indefinite updates. Next I'll look at the "sufficient v4 transaction" kernel claim that all three nonnegative totals fall on deletion.

I'm checking the remaining sentences in Astra's document, mainly the claim that the four-way total is nonincreasing on deletion and the bounds on the block operations. I'll verify the arithmetic in the overflow note, where 8a comes out to exactly 2^31, just past the 32-bit limit.

Now I'm going through Astra's section on the support formula and the two-copy integer bound, checking that the 2^31 overflow and the hereditary minimum both hold as written.

I'm checking the split arithmetic for the 13101/3703 byte allocation by computing the continuous optimum and comparing the neighboring integer costs.

Checking the split arithmetic, the equal-sensitivity optimum works out to about 8.05 bits per scalar, almost exactly the current 8-bit allocation, so the 13101/3703 result only shifts 97 spare bytes and doesn't justify any reallocation. That undercuts the premise of C-S1 unless the per-scalar sensitivities really differ.

Now I'm checking Lean's `Sublist` constructors, since the `List.Sublist` definition in core may use different case names than the `enclosed` proof assumes.

I'm checking Lean's `List.Sublist` constructors now, since the third one might be named `cons₂` or have been renamed in a newer version, which would break the `enclosed` proof.

I'm checking the Lean naming for the sublist constructor, which I think was renamed from `cons₂` to `cons_cons` in a recent Lean version. Both files use the new name, so they agree, though I can't confirm the rename myself.

Checking the `energy_sub` step now: the `cons_cons` case should reduce to adding the same square term to both sides, so `Nat.add_le_add_left` on the inductive hypothesis should close it up to definitional unfolding.

I'm checking whether Astra's claim about the v4 transaction is too conservative, since requiring the summed squared maxima to stay under the cap could reject workloads that currently succeed.

Now I'm checking the v4 kernel's capacity limits against the block size: with 64-wide blocks, the summed-square cap only admits about one full-amplitude row, and I want to compare that with the old energy guard for small blocks.

I'm working through the v4 capacity bounds now: for 64-wide blocks, the summed-square cap only lets through about one full-amplitude row, so I'm comparing that against the old energy guard to see which configurations v4 newly rejects.

Now I'm checking whether v4's hereditary block guard actually loosens or tightens what the engine admits. Under the current engine, a bank of six positive rows and one negative row passes, but the corrected rule would reject it once the positive sum reaches the cap, so the fix shrinks capacity rather than expanding it.

I'm checking whether Astra's v4 rule is really a capacity gain, and it looks like the reverse: the block guard rejects the bank of six positive rows and one negative row that the current engine admits. I'm also noting that the per-query certificate has to be recomputed for each query, because the coordinates depend on the hidden state for that query.

I'm noting that the per-query certificate can't be fixed at enrollment, since the coordinates depend on the query and hidden state, so the O(1) incremental-state claim doesn't hold for these rows. That applies to both the split-budget and box rules, which would need a bound that holds uniformly over all future queries, such as per-skill caps on the coordinates.

I'm weighing whether the worst-case bound is the only way to guarantee that deletion never breaks a query. With signs unknown for every future query, the hereditary guarantee falls back to a symL1-style sum of caps, so splitBudget's supposed capacity gain disappears. Any real gain would have to come from a per-query runtime check, which doesn't need the hereditary property at all.

I'm considering whether the "2× capacity" claim holds up, since the per-query coordinates mean the certificate can't be fixed at enrollment and the O(1) maintenance argument falls apart. I'm also checking whether Astra's "keep exact sign totals" recommendation is a real claim or just advice, and it reads as advice. Astra's crossover docstring and the "survives these examples" remark look fine, so most of the document holds up, and I still need to find a concrete error rather than assume one.

I'm going through Astra's numeric and prose claims one by one to look for an actual error rather than assume one. The box-bound, the one-dimensional max formula, the table row on Abelian banks, and the TV figure for the P and Q example all check out so far, and I'm now looking at the fair-fork example where the parent rounds to zero.

I'm going through the rest of Astra's numbered checks, the fork example, the monoid on bits, and the C-S2 case, and so far each one holds. The section 4 overclaims are next.

I'm now going through the remaining numbered checks in the report: the 1-in-16 fallback case, the chance-level claim for the S1 baseline, and the F12 item. The next part covers the reproduction section, where I'm checking whether the seven Mathlib-backed baseline files were inspected against the bundle.

Checking the Mathlib side now: seven of the twenty modules, including the two with the real analysis content, were only inspected against the bundle and never rebuilt. The bundle also has no build log, and it names Lean 4.36.0 without pinning a Mathlib commit or lake manifest, so the kernel status of those files rests entirely on the bundle's word.

I'm now looking at the two Lean lemmas on the split budget: whether it stays computable from two running counters and hereditary, and whether the pointwise-minimality statement says anything at all, since the budget function `g` is only ever evaluated on the list it's given.

I'm noticing that the tautology cuts deeper: a budget that bounds every sublist sum must be at least the exact maximum, so "pointwise minimal" just restates the definition of the max. The only real content here is the closed form max(P, N), the standard fact that the largest subset sum is the sum of the positives.

I'm now checking the Lean instance proofs for the product structure, where `add_assoc` is discharged by case analysis and simp. The goal there is stated in terms of the `add` being defined, so I'm wondering whether it reduces cleanly after beta-reduction.

I'm checking the Lean instance proofs for the product structure, where `add_assoc` is discharged by case analysis and simp. Projection reduction should turn both sides into componentwise sums, and then the component-level associativity lemma should close each goal.

Checking the Lean instance proofs for commutativity next: `simp only` with a commutativity lemma only reorders terms under a term ordering, so it may not close the goal on its own.

I'm checking the Lean instance proofs for the product structure now, and the commutativity case looks like it should close because `simp only` can reorder both sides into the same canonical order. I'm also checking that `add_zero` reduces cleanly, since the zero element is a pair of zeros and the projections should simplify to the componentwise identity.

I'm checking the Int instance next, where the field `add_neg_cancel` uses `Int.add_right_neg`, and I'm confirming that the `Int` operations unfold definitionally to the expected field types.

I'm checking whether a trivial ordering on B could make the hypotheses collapse, since antisymmetry would force every element of B to be equal and that would settle the case. Taking the relation to be equality instead, the monotonicity hypothesis only forces f to be constant along the order on A, which leaves the conclusion trivially true but still leaves a non-trivial set of hypotheses satisfiable.

I'm noting that the theorem doesn't actually require a preorder, since `leA` isn't checked for reflexivity or transitivity, so the "preorder" label in the header and report is off. Then I'm turning to a pinch-style vacuity concern in MW-E5: the computed center and radius are exact in the Lean model, but the rounding function f still has to be checked against that.

I'm checking whether surjectivity of the observation map might be hiding a failure when it doesn't hold. The impossibility direction never uses it, so that conclusion stands, and I'm now looking at whether the existence direction actually needs it.

I'm now considering whether the decoder's existence, even when the observation map isn't surjective, depends on non-constructive choice and membership decisions. A set-theoretic decoder can exist where no computable one does, such as when the observation is a hash that is injective on the domain.

I'm now considering how the "iff" says nothing about computational feasibility: a decoder can exist set-theoretically, as when a digest is injective on realized histories, while recovering the history still requires the write-ahead log. The section hypothesis makes this worse, since `sec` is exactly an inversion oracle, so the positive direction amounts to "given an inverter, you can decode," which is trivial. For the cited walls F2 and F3, that positive direction is never used, so the hypothesis only makes the theorem inapplicable to the real observation map, which is never surjective.

I'm checking whether the surjectivity requirement hides real failure modes: the theorem is not false, but the iff can't be applied to real channels, and the existence direction only holds non-constructively, with a degenerate empty-Y case and no account of approximate decoding.

Now I'm checking the 50% cap for the upper-only LoRAs, which would need a counting argument: each colliding pair with opposite labels lets at most one side be correct, so the bound on those pairs follows by summing over them.

I'm seeing that `fiber_collision_impossibility` only rules out a perfect decoder, so it gives "not 100%" and can't yield the 50% cap by itself. The per-pair `collision_obstruction` is the sharper statement, so the meta-theorem is weaker than the claim that it collapses the lemmas.

I'm noticing that the "master" meta-theorem is weaker than the per-pair lemma it supposedly collapses, since it only rules out a perfect decoder rather than pinpointing which pair fails. I also see that `ring_no_inverse` in SevenPillars is the same statement as `fiber_collision_impossibility`, just renamed, and I'm now checking how `survivor_factorization` relies on its section hypothesis.

I'm checking whether the "master" theorem actually adds anything, and it looks like Law 4 is just a renamed copy of the existing `SevenPillars.ring_no_inverse`, with `survivor_factorization` covering the same ground in a stronger form. I'm also going to look at how Law 1's `foldBank_hot_excise_eq_cold` relates to the rest of the bundle.

I'm checking whether Law 1's fold lemma is new or just a restatement: `rebuild_any` in SevenPillars already has the same shape over Int, so the abelian-group version looks like a generalization rather than a fresh result. I'm also noting that `hot_eq_cold` in the composition file works from a permutation split into keep and drop parts, which may be another near-duplicate.

Law 1 looks like `rebuild_any` with Int swapped for a typeclass, so it's a generalization rather than something new. Law 2 is the only one with a genuinely new statement, a sharpened version of `all_subsets_safe` with an iff. Law 3 seems to track the existing supermartingale result, and I'm still checking that.

I'm now comparing Law 3 against existing results: the supermartingale step looks like the directed-bet lemma already in the bundle, and the monotone interval soundness resembles the interval iff. The p5 window certificate is the same pinch argument for Int, so Law 3 is that certificate generalized to abstract orders. I'm starting to check Law 4's distributional claim against the variation-floor bound in the Bayes file.

I'm seeing that the candidate file's later laws largely re-prove lemmas already in the corpus, such as the fold identity matching `rebuild_any` and the variation floor matching an existing list-based bound. The only genuinely new piece looks like the sharpness equality at threshold 1.

Now I'm moving on to the Python-to-Lean gaps, starting with the number domain: Lean's unbounded `Int` and `Nat` don't match the int64 and float types used in the Python code, so overflow and precision issues could slip past the proofs.

I'm noting that the Hot == Cold equality checks can't catch silent overflow, since wraparound arithmetic still forms a group and both sides would wrap the same way. I also see that the floating-point case differs, because there the two paths aren't a group and a mismatch could really appear. Then there's the "0/0 divergences" figure in Crucible-06, which reads as zero divergences across zero comparisons, so I need to check whether any comparisons actually ran.

I'm flagging the fuzzer result as possibly vacuous, since "0/0 divergences" could mean no comparisons ran, and I'd want the trial counts and input distributions before trusting it. Then I'm moving on to the data-plane block guard, where the per-column check and the query-dependent rows don't match the scalar, query-free `splitBudget` in Lean.

I'm now checking the Lean side of the softmax lock, where the model uses exact reals while the runtime computes in FP64, FP32, or BF16, and the serving dtype is unknown. I also want to check how multi-token labels shape the support set, since labels that share a first token could collide and that case isn't modeled. Then I'm moving on to the router, comparing Lean's exact Int evidence and deterministic tie-breaking against the float scores from the embeddings.

I'm checking the router's branch-and-bound pruning, since float rounding in the prefix upper bound could wrongly prune a branch and make it disagree with brute force. The receipt reports zero disagreements over 200 queries, which only bounds the per-query disagreement rate to about 1.5% at 95% confidence.

Next I'm checking the validation assumptions on the ledger side: the Lean recovery model treats the disk as a pure value with a digest flag and assumes hash collision-freeness as a hypothesis. I'm noting that the model has no fsync, torn-write, rename, or concurrent-writer behavior, and that the HMAC key may sit on the same disk as the log.

I'm moving on to the ledger's hardware layer next: the Lean model treats recovery as a pure value, so questions about the HMAC key sharing a disk with the log and about the silicon-side reduction and float-to-limb conversion, especially NaN, Inf and round-to-nearest-even at FP32 overflow, are still open.

I'm checking the subnormal handling in `rneBits` against the fixed-width assumption, since gradual underflow carries fewer significant bits and the empirical tests only cover the 1.4e-45 regime. I'm also confirming that the signed-zero invariance lemmas cover the −0.0 and +0.0 sums. Next I'm moving on to the HF wrapper, where the Lean deep-stack forward only models an abstract single-step RNE, while the real hooks add autocast, compilation, in-place ops, and hook ordering.

I'm now ranking the highest-risk gaps overall, and I'm also weighing a strong hybrid of cached prompts, prefix reuse, and BM25 against the 57.5× decode cost on S3, to see what conditions would let it match Jubilee.

I'm now weighing whether prefix caching can close the gap on S3: if the 50 rules stay fixed across requests, their KV can be computed once and reused, which would cut the per-query cost of the long rule context.

I'm working out the per-request cost of prefix caching: only the new query tokens need a forward pass, attending to the cached rule prefix, whereas a parametric adapter approach adds per-token overhead from composing the K LoRA adapters unless they're merged ahead of time.

Now I'm estimating the per-token cost of the Qwen2.5-7B MLP and projection layers, which come to roughly 2.4e8 multiply-adds per token per layer, and comparing that against the attention cost over a context of n tokens, which is about 7168·n per query token.

I'm working out the memory side of prefix caching: the KV cache for the cached rule prefix, which scales with the number of prefix tokens, layers, and the key/value width for Qwen2.5-7B.

Now I'm working through the memory footprint of the prefix cache for Qwen2.5-7B: with 4 KV heads of width 128 across 28 layers, that's roughly 57 KB per token, so about 66 MB for a 1,150-token rule prefix, shared by every request that uses that prefix. That compares against the parametric side, where 50 skills come to roughly 1.6 MB in compressed form or about 24 MB as raw 480 KiB adapters.

I'm working through the memory cost of the prefix cache: about 57 KB per token, which makes the cached rule KV roughly 1.3 MB per rule, against a small KV for the base prompt. I'm now checking whether prefix caching would actually make the decode overhead small, and I'm starting to pin down the conditions under which prefix-cached RAG would tie Jubilee on S3, beginning with whether the active rule set stays static enough for the cache to hit.

I'm working through when prefix-cached RAG would stop being cheap: if each query pulls a different subset of the rules, the cached prefixes multiply combinatorially and the cache stops hitting.

I'm checking whether prefix caching really makes the cost gap disappear, since caching only helps when the rule prefix is static and I can't cache each rule's KV on its own, because every rule's keys and values depend on the rules before it.

I'm now going through the remaining conditions where prefix-cached RAG would lose ground: a query-dependent rule subset that defeats the cache, the cost of deleting a rule and replaying the cached suffix for audit, and safety-critical rules whose text can be overridden by injected user input. I'm also checking the context-window limit once the rule count reaches the thousands, and decode-heavy workloads.

I'm now estimating the multi-tenant memory trade-off: a per-tenant prefix KV cache of roughly 66 MB versus a 1.6 MB adapter, so a hundred hot tenants would need about 6.6 GB of cache against 160 MB of adapters. Batching different LoRA sets together adds its own per-token overhead from the adapter products, which I still need to weigh.

I'm now checking the multi-adapter cost: composing 50 rank-8 LoRA adapters per token adds roughly 8% overhead, which is more than the roughly 3.4% cost of attending to the cached rule prefix. I still can't tell whether Jubilee pre-sums the adapters into a single delta, so I'll express the conditions in symbolic form.

Now I'm working out the per-layer projection cost for Qwen2.5-7B, with the query and output projections at about 1.3e7 multiply-adds each and the key and value projections much smaller because of the 4 KV heads.

I'm working out the per-token cost of the MLP and projection layers: about 2.3e8 multiply-adds per layer for Qwen2.5-7B. Attention over the cached prefix adds roughly 7,168 multiply-adds per cached position per layer, which for about 1,130 cached tokens comes to around 3.5% of the dense cost.

I'm checking where the 31,654× figure could come from, since the uncached prefill ratio I get is only about 57.5–58.5×. The attention term is small next to the dense layers, so the larger number probably comes from counting only attention-pair operations, and I want to confirm that before accepting it.

I'm checking whether the 31,654× figure could come from an attention-only count, since the total FLOP ratio for a 57.5× longer context should only be around 57.5–60×. Counting only the attention pairs would leave out the dense layers that dominate the cost, so that reading would make the headline number misleading.

I'm checking the back-of-envelope FLOP estimate against the public Qwen2.5-7B config, which is my own assumption rather than something in the bundle. From that, prefix-cached RAG roughly ties with the parametric approach while the rule set stays static and the cache is warm, at about 3.5% extra cost per token. The parametric approach pulls ahead when each query routes to a different rule subset, since the cache misses and prefill costs about 57.5× more, or when the total rule tokens grow past roughly 32k.

Now I'm weighing what else would cut against prefix-cached RAG: a per-tenant KV cache of about 66 MB against 32 KiB packets, the context-window limit, and prompt injection that could override rule text. I also need to check that Jubilee itself doesn't add cost, since its routing step measured 13.04 ms against a 5 ms bar. Its rule-following accuracy with 50 composed adapters is still unmeasured in the bundle, so I can't treat that as settled.

I'm checking how the S3 advantage holds up: it's a cost win over an uncached baseline, while Jubilee's quality with 50 composed adapters is still unmeasured. Next I'm testing the McNemar-style kill bar of 0.25 pp against the paired-difference noise, which at this sample size is large enough that the test can't cleanly separate a zero effect from a 0.25 pp drop.

Now I'm checking how wide the uncertainty is on the paired difference: with around 3% discordant pairs out of 1,456, the standard error is about 0.45 pp, so a 0.25 pp kill bar can't cleanly separate a true zero from a small drop. Working through the confidence interval next, I'm estimating its half-width for a few plausible counts of discordant pairs.

Now I'm checking the user's third objection, that the S1 result (a +0.27 pp head gain cancelling a −0.33 pp router loss, netting 0.00 pp) could be a lucky single-seed cancellation, given a binomial standard error near 1.1 pp on 1,456 evaluations. I'll run the McNemar test and work out whether that net figure is distinguishable from noise before the multi-seed runs.

Now I'm checking the exact McNemar numbers for the router-only changes. Under the null that route changes are equally likely to help or hurt, the two-sided p-value climbs from about 0.06 at 5 discordant pairs to about 0.38 at 21 and nearly 0.5 at 31, so the result stays far from significant unless the discordant count is large.

I'm checking the head-only McNemar numbers next: with 4 discordant pairs the two-sided p-value is about 0.125, and with 10 it's about 0.34. Combined with the router-only results, the smallest p-values I get are 0.125 for the head and 0.0625 for the router, so neither change is distinguishable from noise at this sample size.

I'm now working out how many discordant pairs a McNemar test would need to detect a head-only gain of about 0.27 pp, since the current count gives only a rough sense of power. Using the standard sample-size formula with an effect of 0.2 within the discordant pairs, the required count comes out large relative to the roughly 20 observed.

Now I'm working out how many test items a head-only gain of about 0.27 pp would need before McNemar could detect it reliably. Under the plausible discordant counts, that comes to roughly 10 to 20 times the current test set, and the three seeds on the same items don't add independent evidence, so power stays low.

Now I'm estimating the macro-averaged standard error, using the Wave 1 per-task accuracies as a stand-in, since Wave 3 doesn't give them. Summing those 15 task scores gives an unweighted mean of about 74.

I'm working through the per-task variance next, taking each task's accuracy times its complement over its sample size, starting with the first few tasks and checking that the Wave 3 per-task accuracies match the reported macro average of 76.867.

I'm working through the per-task variance terms, summing the contributions from the remaining tasks from copa through yelp and comparing the total against the macro-averaged standard error.

I'm working through the per-task variance terms, adding the contributions from the last few tasks and getting a total of about 24.8 × 10⁻³. Dividing by 225 gives a macro standard error of roughly 1.05 pp, which is close to the earlier binomial estimate of 1.09 pp.

I'm checking whether the 1.81 pp gap between v3 and v2 is real: unpaired, it's only about 1.2 standard errors, so not clearly significant. The routing accuracy of 92.72% is well below the 98% bar, though, and that gap is clearly significant.

Now I'm checking the user's point about the "56 route changes": the joint accuracy stayed flat, so those flips must have netted out to roughly zero. I'm also noting that the premise that quantization should monotonically degrade accuracy doesn't hold, since small perturbations near decision boundaries can flip predictions in either direction.

Next I'm checking the claim that 4-bit quantization acts as anisotropic shrinkage, since round-to-nearest doesn't shrink toward zero unless there's clipping or a deadzone. I'll also set up explicit numeric counterexamples to the splitBudget attack, starting with the Block/Euclidean case.

Now I'm testing the Block/Euclidean counterexample with concrete numbers: six rows of (+a, +a) and one row of (−a, −a), where a = 2^28. The per-coordinate budget stays under the scalar guard, and the current norm is still under the cap, but deleting the negative row pushes the squared norm past it.

I'm now checking a spectral-norm counterexample to the entrywise budget: with J the all-ones d×d matrix, the entrywise split stays at 1 and the sum cancels to zero, but deleting one term leaves an operator norm of d. For the hereditary cap, two aligned rank-1 adapters at the 0.45 limit each pass on their own while their sum reaches 0.9.

I'm giving concrete counterexamples to the entrywise budget: with A = [[1,0],[0,0]] and B = [[0,1],[0,0]], every entry stays within the budget of 1, yet the operator norm of A + B is √2. I'm also checking the hereditary case with a 2×2 pair where the sum cancels to zero but removing one term leaves a norm of 2.

I'm now checking the int64 overflow case: with a base of 7·2^60 and deltas of ±2^61, the split stays within the limit, but removing the negative delta pushes the sum to 9·2^60, which wraps negative in int64. I'm also noting that the accumulator may wrap in the same way.

I'm now checking the overflow cases in the Lean model: two rows of 2^62 each sum to 2^63, which wraps to a negative value in int64, so a `max(P, N) <= B` check would pass. The same wrap affects `abs` on the most negative int64, which stays negative. I'm also noting a scale-drift issue, where skills enrolled at different quantum bit widths produce a nonzero integer sum even though the real sum is zero.

I'm checking the remaining overflow cases: scale enforcement, and whether the quantum-squared bound overflows int64 when E reaches 2^40 and q is 2^16.

I'm checking the overflow cases in the scale bound: with a wide product, E·q² can exceed 2^64 and wrap, which tends to shrink the result toward zero and fail closed. I'm still working out whether a small cap c could instead keep the wrapped value in range and let something slip through.

Now I'm double-checking the BF16 example: with 8 significant bits, values in [64, 128) step by 0.5, so the logits 100 and the offsets I chose are representable, and the exact lock constant is about −0.620.

I'm checking the BF16 rounding next: the locked logits 100.379885 and 99.379885 both round up to 100.5 and 99.5, so each shifts by about +0.120115. That scales the support mass by e^0.120115 ≈ 1.12763, giving 2.25525, which matches the direct calculation of e^0.5 + e^−0.5.

I'm checking the BF16 rounding of the outside logit and how it shifts the cross-entropy drift and the outside probability. I'm also sketching an argmax-flip example in BF16 with the outside logit at 100.5.

I'm checking whether rounding can produce a strict argmax inversion in BF16: the outside logit is on the grid, so any support value below it rounds to something no higher than it, and I'm working out whether a strict flip is possible with different numbers.

I'm now weighing whether the BF16 argmax flip is realistic, since it only happens if the lock is computed and stored in BF16, while typical pipelines upcast to FP32 first. In FP32 at logits near 100, the drift is on the order of 1.8e-6 nats, and ties only appear when the margin drops below about 3.8e-6.

I'm now writing up the answer to the user's question on whether logsumexp cancellation or BF16 rounding can produce nonzero outside-CE drift or flip the argmax under extreme logits, and I'm planning to extend the small examples to the full vocabulary size and support set.

I'm working through how BF16 rounding distorts the cancellation: the log-sum-exp terms near 100 snap to a 0.5 grid, which pushes the lock constant to −1.0 instead of about −0.62, an error of roughly 0.38 nats.

I'm checking the BF16 rounding of the log-sum-exp terms: LSE of the support logits comes to about 100.69 and rounds to 100.5, while LSE of the shifted support comes to about 101.31 and rounds to 101.5. That makes the lock constant come out near −1.0 instead of −0.62, and with all-BF16 arithmetic the outside probability shifts from about 0.333 to 0.422.

I'm working through the BF16 cancellation numbers: with LSE terms rounding to 100.5 and 101.5, the lock constant comes out to −1.0 rather than about −0.62, which gives an outside probability of roughly 0.422. I'm also planning to extend the example to the full vocabulary and support size.

Now I'm checking the float32 case, where exp(100) overflows to infinity and the lock comes out as NaN. I'm also verifying that 2^-47 is about 7.1e-15, which matches the earlier observation.

I'm now checking the FP64 number in the receipt: the locked drift is one ulp at magnitude 32 to 64, so the "5.7×10^15× reduction" just measures the effect against float64 epsilon and says nothing about FP32 or BF16 serving.

I'm now testing whether an adversary can force full block replay, which would erase the 4.841× wire compression, by checking the byte counts: W3 at 8.2624 bytes per element against W4 at 2113/256 ≈ 8.25391, a gap of about 0.0085 bytes per element.

I'm checking whether the 2-block replay cost holds up at the element level: the extra bytes work out to roughly 24 bytes per element, which would put a fully replayed stream near 32 bytes per element.

Now I'm checking whether a heavy-tailed input could force full block replay: the 65-byte block header suggests one shared shift per 256-element block, so a wide dynamic range in a block would push it into replay.

The receipt's early-exit rate is an aggregate over an unspecified tensor, even though the four correctness regimes include a 1e12 cancellation case where early exit should fail by design. So I need the rate broken out per regime, and I can't tell from the numbers whether the 99.96% figure came from a tensor chosen to look good.

I'm now building the verdict table, starting with the Lean file's AbelianBank class and its helper lemmas, which look mathematically sound but need a few patches before they can be trusted. After that I'll sort the remaining theorems, conjectures, surprises, and walls into verdict groups.

I'm now sorting the Lean file's items into verdicts: the AbelianBank class and its helper lemmas need instances, a docstring fix, and a receipt-validity model before they can stand. The `safety_zero_absorbs_all_updates` theorem looks like a tautology with a misleading name, so I'm marking it for removal. The Int and Prod instances are sound and can be promoted alongside the lemmas.

I'm settling on how to classify the split-positive-negative excision lemma: the math holds, but the docstring claims need trimming before it goes in.

I'm deciding how to classify the remaining Lean items: a correct lemma with an overclaimed docstring gets a fix-and-reverify label, while duplicates of existing results get dropped in favor of the originals. I'm also checking whether the discrete total-variation floor duplicates `variation_floor`, which would mean renaming it rather than keeping both.

I'm going through the remaining Lean items and deciding their verdicts. The `fiber_collision_impossibility` and `exact_decoder_iff_fiber_constant` lemmas duplicate results already present, so I'll drop them, and the zero-cue rag claim is a tautology I'll remove too. `monotone_interval_soundness` holds, but its first two conjuncts just restate hypotheses, so I'm leaning toward keeping only the pinch lemma.

I'm now weighing whether the conservative-rounding supermartingale lemma should be rejected as stated or rebuilt as a process-level result. I'll reject the current form, since it is just a one-line inequality, and keep the option of restating it against the implemented parent. Then I'll move on to the master meta-unification theorem, which I'm dropping because it bundles independent facts and leaves out half the laws.

I'm checking whether any of the foldBank lemmas and the split-budget results are strong enough to go into Lean core as they stand, since they are scalar or polymorphic and don't depend on the wider framework. The polymorphic fold-bank lemmas look like the most likely candidates for promotion.

I'm weighing whether to sort the verdicts into promote, fix, or reject, and I'm leaning toward a two-level split between the Lean statement and the prose claim attached to it. The theorems themselves look mathematically sound, so the real question is which docstrings need replacing before anything is promoted.

I'm sorting the verdicts into two groups: promote, where the statement can merge as is with a neutral docstring and no re-verification, and fix-and-reverify, where the Lean statement itself must change. That includes the AbelianBank algebra lemmas, the foldBank permutation and partition results, and the scalar excision iff, which I'm marking as ready to promote.

I'm weighing whether a promotion verdict can stand given that I haven't compiled anything, so any promotion remains conditional on the kernel check. The module header's claims are false, which means the file can't go in as a whole, even though a few individual theorems could.

Now I'm noting which Astra `JubileeCrossProof` items to check next, starting with the `Action.debit_iff` and `fold_append` lemmas.

