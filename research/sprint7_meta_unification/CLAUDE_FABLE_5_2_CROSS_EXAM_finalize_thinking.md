I'm going to write the final report now, since the workpad has already covered most of the verification. Attack 6 still needs to be completed for Astra's 32 theorems. I also have to keep in mind that I can't compile Lean here, so every Lean-related verdict will be a static read.

I'm going back over the workpad findings for Attack 1, checking the numbers that matter most. The main issue is that `AbelianBank` has only Int and Prod instances, so the list of claimed collapses is not actually covered by any instance or corollary, and the theorem count grew without anything being reduced.

I'm checking the remaining points against AbelianBank: its only instances are Int and Prod, the continual-TTT transition monoid is non-commutative so it can't fit, the C* tombstone join is idempotent which rules out a group, and the NeuroGenesis LiveBank works by keyed filtering rather than addition.

I'm checking the remaining claims on `safety_zero_absorbs_all_updates`: the veto count sits outside the bank state, and the theorem reduces to `none = none`, so it proves nothing. An abelian group with an absorbing element collapses to trivial, which means the "free abelian group with absorbing safety zero" framing is a category error, and "free" is unproven since Z/2 already qualifies. I'm also noting that the "exact O(1) hot excision" claim has no cost model behind it.

Still checking the Lean proof for the split-budget excision claim, specifically how the `if-then-else` on `posSum` behaves in the hypotheses after the `split`.

I'm checking whether omega can handle the `if-then-else` terms left over after the split, since that determines whether the reverse direction of the Lean proof goes through.

I'm checking whether omega can reason about the leftover `if-then-else` terms in the Lean proof, and I'm recalling whether recent versions of omega handle conditionals directly or need them split first.

I'm recalling how omega treats `if-then-else` terms: I believe recent versions case-split on the condition and handle these, though I'm only fairly sure and can't check it here without compiling.

I'm checking the claim that `splitBudget_pointwise_minimal` is a real theorem: it only evaluates the budget at `xs`, so it's essentially the forward direction of the iff with `B := g xs`. That makes the "unique pointwise-minimal budget" framing a restatement of the max being the least upper bound, not a statement about budget functions. I'm also wondering whether the "genuinely new sharp theorem" label holds up against that.

I'm checking the remaining points on the split-budget theorem: the max-subset-sum identity is elementary, and the corpus already has weaker budget lemmas, so the novelty lies in the iff and its tightness. The "strictly 2× tighter" claim only holds at perfectly balanced banks, and I'm noting that the O(1) incremental state is true only for the scalar version with two accumulators.

I'm checking the GESB-Z block guard next: its per-coordinate safety bound doesn't control the block's squared norm, which is the quantity the engine actually tests. I'm also looking at the monotone-interval theorem, where the first two conjuncts follow directly from the monotonicity hypothesis and the third is a squeeze argument, and I'm noting that `leA` is never required to be a preorder.

I'm checking the last part of the monotone-interval theorem: whether the hypotheses can be satisfied at all, and whether the conclusion is trivial when the order relations are degenerate. The theorem only restates the abstract-order version of the existing interval lemmas, so it doesn't cover the enclosure or rounding-monotonicity parts where the floating-point error analysis actually sits. The "collapses ~22 lemmas" claim isn't supported by anything I can see.

I'm testing whether the counterexample to the supermartingale lemma is set up correctly, since in a multi-step process the parent value is itself rounded, which could break the inequality.

I'm now checking whether the conservative-rounding lemma holds in a multi-level tree: if the children are computed from the rounded parent, the per-node bound is fine, but if they come from the exact parent while being compared to the rounded one, it breaks.

I'm checking the conservative-rounding claim against the implemented process: Ville's inequality only applies if the rounded wealth is nonnegative, adapted, and started from the initial capital, and "strictly" overstates a ≤ bound. I'm also noting that rounding the threshold 1/α downward would be anti-conservative, and that the FWER gap closed by commit-before-reveal, not by rounding.

I'm checking the existence direction of the decoder iff, which only uses the section to choose representatives. The real channels I care about, like state bytes and KV contents, are never surjective onto their codomain, so the theorem can't be applied to the walls it cites unless the output is redefined as the image and a section is built. The hypothesis therefore hides inapplicability, and without surjectivity the iff fails in a degenerate case.

I'm checking whether the decoder iff holds without surjectivity: if the source is nonempty, classical choice gives the result, but for an empty source with nonempty observations it fails. I'm also noting that a decoder existing set-theoretically, like inverting a SHA-256 digest, says nothing about whether it can be computed, and that this theorem duplicates `survivor_factorization` and `ring_no_inverse`.

I'm now checking the discrete total-variation acceptance floor, where the next concern is that duplicate entries in `xs` multi-count the event mass even though the inequality still holds term by term.

I'm checking the discrete total-variation floor against duplicates and omissions in `xs`. With repeated entries the event masses get multi-counted, so the mass can exceed the total and the "TV" figure gets inflated; leaving out support points deflates it. So `tvPosMass` only matches true TV when `xs` is a duplicate-free enumeration of the support.

I'm working through the total-variation expression next, noting that the two distributions are unnormalized so their total masses differ, and that the positive-part sum is what the floor is actually computed from.

