# Sprint 7 • Cross-proof synthesis

[PROVED] **Decision.** Keep the exact sign totals for additive coordinates. For a squared block cap, certify both the additive energy and a hereditary bound on the norm of the surviving sum. For a locked decoder, certify outside probabilities at matching prefixes. Neither conclusion supplies a guarantee about unobserved workloads.

[PROVED] **Reading key.** “Kernel” refers to the standalone `JubileeCrossProof.lean` below. “Derivation” means a mathematical proof in this document. “Inspection” and “finite check” refer to reproducible facts about these inputs. Only the kernel statements carry a new Lean certificate. The real-valued, asymptotic and statistical arguments are separate. No Python or CUDA extraction is certified.

[PROVED] **Evidence boundary.** The 20 LF-normalized source hashes match the 16-hex SHA-256 prefixes in bundle section 1. Its baseline counts are 518 public and 580 total declarations counted as theorems or lemmas, including the 31-theorem candidate. The new extension is outside that frozen inventory. The source notes below use module and symbol names. All silicon data come from bundle sections 2–3.

[EMPIRICAL ON SILICON] Waves 1 and 2 have strict verdict `REJECT_ABSTAIN`, Wave 3 has `ACCEPT` with development checksum only, and Wave 4 has `ACCEPT` with verified Ed25519. Wave 4 reports maximum absolute hot/cold logit difference `0.0` on both listed backbones. Those are the tested runs.

## 1. Counterexamples before extensions

| Status | First-pass inference | Concrete witness or scope failure |
|---|---|---|
| [OBSTRUCTION] | Every serving bank is Abelian and an arbitrary deletion costs constant time | Reset-to-0 followed by reset-to-1 ends at 1. Reversing the order ends at 0. A raw group need not even be free Abelian, as addition modulo 2 shows. In `continual_ttt` only the integer and veto components add. Even for integers, summing an unaggregated deletion list reads each posting. |
| [OBSTRUCTION] | Forest cost and storage apply to the whole session | A 64-leaf full-span erase visits one packed root. `excise_ranges` still inserts 64 positions into a set and retains 64 audit events. `excise_span` also enumerates positions. The script checks this distinction. |
| [OBSTRUCTION] | Eviction alone rules out deletion | For a state retaining only the last token, deleting the first token from either `abc` or `xbc` leaves `c`. Requesting the first token instead separates the histories. |
| [OBSTRUCTION] | A boolean veto is an absorbing bank element | One and two vetoes both display “deny”. Delete one and their results differ. The first-pass `none` is a readout, with a fixed positive counter as hypothesis. |
| [OBSTRUCTION] | All sound gates must round outward, and local downward rounding ensures process fairness | Rounding 1.25 to the nearest integer correctly decides the comparison with 3. A fair fork with parent 1 and children 1,1 becomes unfair when only its parent rounds down to 0. Equality at the original fork also disproves strictness. |
| [OBSTRUCTION] | The candidate’s final witness exercises all four laws | Its conclusion lists subset safety, two integer equalities and one event inequality. It contains no serving update, veto or rounded fork. The master conjunction permits empty coordinates, an unrelated nonempty ledger and zero masses. It does not relate their data. |
| [OBSTRUCTION] | A globally surjective observation is needed for decoding | A singleton observed as `false` has an unused `true` fiber. Any constant target decodes. For an entirely empty source and empty target with nonempty observation type, a total decoder need not exist. |
| [OBSTRUCTION] | The sharp TV gap is the best bleed bound at every recall | For `P=(1,0), Q=(1/2,1/2)` and recall .98, a randomized test needs bleed .49. The TV line gives .48. Unequal raw totals such as single-atom counts 2 and 1 give positive excess 1 yet identical normalized laws. |
| [OBSTRUCTION] | Sign totals double every safe capacity and determine energy | `[1,1]` gains nothing. `[2]` and `[1,1]` have the same sign totals and different additive energies 4 and 2. `[1,-1]` has squared sum 0, rising to 1 on deletion. |
| [OBSTRUCTION] | A column guard ensures block and spectral guards | The row `[1,1]` has unit entries and norm √2. Section 3 gives an actual seven-row block that passes before deletion and fails afterwards. |
| [OBSTRUCTION] | One lower bound on a measured channel or one unfinished benchmark is an impossibility theorem | A sample from a nonconstant timing channel can also occur under equal noisy laws. A slow eager implementation is compatible with either ordering of two unmeasured fused implementations. |

[PROVED] **Scope repair.** The original formal implications survive these examples. For a process proof require the actual conditional inequality against the implemented parent at each node, an adapted nonnegative process and controlled initial capital. For example, for fair binary branching impose `l′+r′ ≤ 2w′` at every history. Stopping at the first crossing of level `a>0` up to horizon `T` and iterating conditional expectation gives `a Pr(hit by T) ≤ E W₀`. Take increasing horizons. The original natural-number lemma proves one comparison to a supplied cap. The interval lemma similarly requires an independently valid enclosure and monotone map. An exact calculation or an error-bounded comparison with sufficient slack can also certify a gate.

## 2. One action, three information interfaces

[OBSTRUCTION] **No algebra-only runtime trichotomy.** On bits take the suffix actions `s ↦ s OR bᵢ`. Their monoid has two elements. The factual input 1 always returns 1. With the counterfactual input 0, a stored root OR answers instantly, a balanced tree supports interval deletions, and an oracle exposing only individual bits forces a full scan on all zeros. The algebra is identical. A group also need not support position-free debit. On the integers, negation and increment are invertible but do not commute.

[PROVED] **Derivation · universal lift.** Let words in the free monoid `I*` map by a homomorphism `μ` to a monoid `M`, in chronological order. Use a right action `s·(ab)=(s·a)·b` and a readout `r`. After a mask `k` the target is `r(s·μ(filter k w))`. For an audit observation `O(w,k,s)` a hot decoder exists exactly when equal observations have equal targets, on the realized image, with a section or classical choice. Necessity follows by substitution. For sufficiency choose any representative in each fiber. `fiber_on_image` uses a section just at observed points. For future reuse replace today’s target by the tuple of results for all allowed continuations and queries. This is the predictive quotient in `MaxwellFundamentalCLTheorem`.

[PROVED] **Kernel · inverse lift.** Write `Rₐ(s)=s·a`. A fixed block receipt `a` and undo function `Dₐ` satisfy

$$
 \forall s,b\quad D_a((s\cdot a)\cdot b)=s\cdot b
 \quad\Longleftrightarrow\quad
 D_a R_a=\mathrm{id}\quad\text{and}\quad R_aR_b=R_bR_a\ \text{for every suffix }b .
$$

[PROVED] Take the empty suffix for the left inverse, then suffix `ba` and cancel the final `a` for commutation. Conversely commute past the suffix and cancel. Quantify over a closed reachable carrier and all allowed products, with repeatable blocks. A position-specific receipt, restricted histories or output-only target can require less information. For arbitrary receipts the action image must consist of commuting injections admitting left inverses. On a finite carrier these are permutations. On the right regular action the condition becomes centrality and right cancellation, with a partial quotient on valid products. Naturals under addition need no internal additive inverses. The group completion is optional. In a noncommutative group a supplied suffix product b also allows the context-dependent operation (uab)b⁻¹a⁻¹b=ub. Obtaining b after intervening updates is a separate indexing cost. Abstract existence does not make the inverse computable in bounded time.

[PROVED] **Kernel · tree lift.** `tree_lift` evaluates every binary bracketing after replacing erased leaves by the identity. By induction it equals the ordered fold of survivors, using the homomorphism law at branches. `span` proves that for `u d v` the two lifts act identically whenever the debit criterion holds for `μ(d)`. Applying any fixed readout, including a veto readout on product state, preserves equality. This extends the token-level `ContinualTTTVerified.receipt_iff` and connects it to the chronological interface. If only a semigroup is supplied, adjoin an empty identity.

[PROVED] **Derivation · exact segment-summary criterion.** For a fixed word output `F`, identify `u∼v` iff `F(lur)=F(lvr)` for every context `l,r`. A finite exact compositional summary exists iff this two-sided congruence has finite index. An equal summary forces equality in all contexts. Conversely concatenate equivalence classes and read `F` from a representative, well-defined by the context condition. This also gives the minimum number of summary states. Fixed-word algorithms require bounded size and merge cost in the chosen machine model. For exact integer matrices of growing bit length, count their bit cost separately. Finite index concerns finite states, not all word-RAM summaries.

| Status | Interface | Resource statement and hypothesis |
|---|---|---|
| [PROVED] | State plus debit | One bounded-cost inverse per precomputed, fresh, valid receipt. Without aggregation, `r` supplied contributions cost Θ(r) in the independent-posting model. A flipped unread posting proves the lower bound. |
| [PROVED] | Retained balanced tree | A contiguous cut has at most two partially intersected nodes per level. At most `1+4h` visits per cut in a height-`h` tree with lazy removal, as in `classII`. A binary forest scans O(log T) packs, with at most two partial boundary packs per interval. O(s log(T+1)) summary work for s nonempty spans, O(T) stored nodes, separate reclamation and bookkeeping. |
| [PROVED] | Oracle with common advice | For `n=T−e` remaining transitions in the OR example, omission of any position on the all-zero trace permits one hidden 1. The same trace must then produce two answers. Scanning n is sufficient. This is a worst-case exact deterministic query bound as in `sharp_suffix`. |

[PROVED] The general bounded-query iff is a decision-tree condition. Start with the histories in an advice fiber. Depth zero suffices iff the requested target is constant there. Depth `d+1` suffices iff it is already constant or some allowed probe splits the fiber into cells each solvable in depth `d`. Induction on the first probe proves both directions. This explains precisely where the cost model enters.

### Gauge-equivariant embedding

[OBSTRUCTION] A support-only shift is generally not a global softmax symmetry. With three equal logits and two supported entries, doubling just the two supported weights changes the outside probability from 1/3 to 1/5. A new nonzero RMS coordinate likewise adds energy that zero-padding compensation omits.

[PROVED] **Kernel · homogeneous protected data.** For a right group action on data `x` and scale `σ(x·g)=σ(x)g`, define `N(x)=x·σ(x)⁻¹`. Then `N(y)=N(x)` iff `y=x·g` for some `g`, uniquely `σ(x)⁻¹σ(y)`. Normalize then restore to prove necessity. Associativity and cancellation give sufficiency. For an old and a wider block first project both into the same protected space, e.g. a numerator array and positive denominator `(u,d)` with common positive scaling. Then equality of all protected ratios is exactly membership in the same orbit. Any downstream map of these ratios agrees. A many-to-one downstream readout alone cannot imply the converse.

[PROVED] **Derivation · softmax.** Protect `(exp z_O, Z)` for nonempty outside set `O`. A common outside logit shift `b` requires `Z′=exp(b) Z`. Write `A=Σ_S exp zᵢ` and `A′=Σ_S exp(zᵢ+δᵢ)`. The unique common support correction is `c=b+log A−log A′` for nonempty `S`. It preserves edited within-support gaps. For `b=0` this is `lock`. The supported normalized distribution can change. For arbitrary supported weights the necessary condition is the new total, with no requirement to call a particular correction routine.

[PROVED] **Derivation · RMSNorm.** Protect `(g⊙x, √(‖x‖²/d+ε))` with positive denominator. Padding by zeros to `D` makes the denominator scale by `√(d/D)` if `ε′=(d/D)ε`. Set `g′=√(d/D)g` on old coordinates, using the effective gain. Necessity for all inputs with some old nonzero gain follows by squaring equality on that coordinate and matching the coefficient of `‖x‖²` and the constant, then matching the sign. The old-output equivalence assumes no other cross-coordinate dependence. A nonzero added vector `u` inserts `‖u‖²/D` into the radicand.


## 3. Sharp deletion budgets and a GESB-Z v4 admission rule

[OBSTRUCTION] **Lost correlation.** Take four rows `±(1,1), ±(1,−1)` versus `(2,2),(−2,−2)`. Both give `P=N=(2,2)`. The radii are 2 and `2√2` respectively. Padding the latter by zero rows equates the counts.

[PROVED] **Derivation · exact support formula.** For any finite list in a finite-dimensional normed space let `R=max_S ‖Σ_{i∈S}vᵢ‖`. With `[x]₊=max(x,0)`,

$$
 R=\max_{\|\ell\|_*\le1}\sum_i[\ell(v_i)]_+
 =\tfrac12\max_{\|\ell\|_*\le1}
 \left(\sum_i|\ell(v_i)|+\left|\ell\left(\sum_i v_i\right)\right|\right).
$$

[PROVED] Exchange the two maxima in the dual representation of the norm. For a fixed functional take just the positive projections. Reversing its sign selects the larger side. This is the radius from the origin of the subset zonotope. For Euclidean vectors take `ℓ(v)=uᵀv`. For rectangular operator norm it suffices to maximize over `ℓ(A)=uᵀAv` for two unit vectors, by the singular-value formula. For symmetric matrices use `±uᵀAu`. In one dimension the answer is `max(P,N)=(Σ|xᵢ|+|Σxᵢ|)/2`. Hence `split ≤ symL1 ≤ 2 split`, with equality on the right for balanced totals and on the left for one sign.

[OBSTRUCTION] **Variable dimension.** Give each vertex of an unweighted graph the corresponding column of its oriented edge-by-vertex incidence matrix `D`. For a subset indicator `x`, `‖Dx‖²` counts cut edges exactly. Thus maximizing the squared radius is NP-hard by Simple Max-Cut [1]. Existence of a subset above an integer squared threshold is NP-complete, and universal safety for that threshold is coNP-complete. Column matrices have the same operator norm as their vectors. The symmetric dilation with off-diagonal blocks `v` and `vᵀ` also preserves it, by squaring. This proves hardness even for symmetric indefinite updates. A PSD Gram matrix in the binary optimization does not make the updates PSD.

[PROVED] **Derivation · PSD exception and sharp summary.** If every update is PSD then `0 ≼ Σ_S Aᵢ ≼ Σ Aᵢ`. The largest eigenvalue is monotone in that order, so the full set realizes the answer. For general symmetric updates take spectral parts `Aᵢ=Aᵢ⁺−Aᵢ⁻`, `P=Σ Aᵢ⁺` and `N=Σ Aᵢ⁻`. Then `−N ≼ Σ_S Aᵢ ≼ P`, giving

$$
 R\le U_{\rm psd}=\max\{\lambda_{\max}(P),\lambda_{\max}(N)\}.
$$

[PROVED] This is pointwise least given **only these two matrices**. The list `[P,−N]` realizes the same summaries and attains the bound, even if `P,N` do not commute. A simultaneously orthogonally diagonalizable input attains it by selecting the favorable signs on the extremal eigenvector. In general there is no dimension-free ratio. For the `k` star edges `Aᵢ=e₀eᵢᵀ+eᵢe₀ᵀ` the exact radius is `√k` while the split gives `(k+1)/2`. Indeed each positive part is `(e₀+eᵢ)(e₀+eᵢ)ᵀ/2` and the Gram matrix of these scaled directions is `(I+11ᵀ)/2`. With fixed matrix shape and supplied parts, update the two matrices in a fixed number of matrix operations. Reading dense entries costs linear time in their count and the eigenvalue test is additional. Spectral parts can be irrational. A certified implementation must enclose them or use exact PSD majorants, retaining the same per-update decomposition for deletion.

[PROVED] **Kernel · least bound from coordinate sign totals.** Let `Pⱼ=Σ[vᵢⱼ]₊`, `Nⱼ=Σ[−vᵢⱼ]₊`, `bⱼ=max(Pⱼ,Nⱼ)`. Every surviving sum lies in `[−N,P]`. Hence the sharp uniform certificate given these totals is

$$
 U_{\rm box}^2=\sum_j b_j^2 .
$$

[PROVED] For each coordinate put the larger signed endpoint into a single common first row, with the opposite endpoint in the second. These rows reproduce both totals and the singleton attains the bound. `box_exact` proves the iff for **all lists with these totals** over the integer grid. The same construction works over reals. For a fixed list the bound may be loose. Since each `bⱼ≤R`, `U_box≤√d R`, sharp along Hadamard orders. Use the rows of a `d×d` Hadamard matrix and their negatives. Every survivor sum has row coefficients in `{−1,0,1}`, giving `R=d` by orthogonality and `bⱼ=d`. Also `Σ‖vᵢ‖/R` is unbounded for orthogonal unit vectors. No dimension-free scalar factor transfers to these rules.

[PROVED] **Derivation · rectangular entry totals.** With entrywise `P,N`, let `B=max(P,N)` entrywise. Then `‖A_S‖op ≤ ‖B‖op` since `|A_S x| ≤ B|x|`. This is the least entrywise nonnegative dominating matrix. The exact least scalar from those summaries is the largest norm over corners of `[−N,P]`. Convexity suffices, and any corner plus its opposite endpoint row realizes the summaries. For this box optimum `H`, `H≤‖B‖op≤2H`. Choose nonnegative unit singular directions of `B` (taking absolute values cannot decrease their objective), attach independent fair row and column signs, then choose the favorable endpoint per entry. The mean bilinear score is `uᵀ(P+N)v/2 ≥ ‖B‖op/2`. The factor 2 is asymptotically tight **against the box optimum**. For a Hadamard sign pattern `J` and one-sided intervals between 0 and each `Jᵢⱼ`, `B` is all ones and every corner is `(J+W)/2` with `W` a sign matrix, hence `H≤(√d+d)/2`. This is not a constant guarantee against the actual list.

[PROVED] **Derivation · additional cheap information.** Store count `k`, total `Z` and `E=Σ‖vᵢ‖²`. Then `U₂=(‖Z‖+√(kE))/2` bounds every subset since twice its sum is `Z` plus a signed sum. On deleting a vector of norm `t`, `√(kE)≥√((k−1)(E−t²))+t` by Cauchy–Schwarz. This dominates any increase of `‖Z‖`. Thus `min(U_box,U₂)` is hereditary. For fixed sets of orthogonal frames take the minimum of their valid box certificates as well. Orthogonal transforms require exact or certified arithmetic. The straightforward integer box rule below avoids this.

[PROVED] **Derivation · a polynomial relaxation with a sharp factor.** Form columns `D=[Σvᵢ,v₁,…,v_K]/2` and `G=DᵀD`. Fixing the first sign to +1 gives every subset, and global negation preserves the norm. Consequently

$$
 R^2=\max_{s_i=\pm1}s^\top Gs
 \le L=\max_{X\succeq0,\ \mathrm{diag}(X)=1}\langle G,X\rangle
 \le (\pi/2)R^2 .
$$

[PROVED] For a Gram representation of `X`, random hyperplane signs have correlation `(2/π)arcsin Xᵢⱼ` by the planar angle formula. The power series of `arcsin x−x` has nonnegative coefficients, and entrywise powers of a Gram matrix are Gram matrices of tensor powers. Pairing with PSD `G` gives expected objective at least `2L/π`. The PSD Grothendieck gap is sharp [2] and transfers here. Given a signed instance with columns `wᵢ` use paired updates `±wᵢ`. The zero anchor vanishes, and differences of pairs of unit SDP vectors divided by 2 range over the unit ball. Taking opposite vectors attains every unit solution. No larger optimum arises in the ball since maximizing a convex quadratic in each vector admits boundary maximizers. Thus the norm factor is `√(π/2)`. The relaxation is hereditary by setting excluded vectors opposite the anchor. Solving to precision is polynomial under standard SDP approximation assumptions. Use a verified dual upper bound `Σyᵢ` with `diag(y)−G ≽ 0`, since any feasible primal value is a lower bound on `L`. This is a batch option.

[OBSTRUCTION] **Why the requested unrestricted “sharpest polynomial O(1)” does not exist under P ≠ NP.** In a model allowing any fixed summary scheme and valid supplied deletions, hard-code one finite rational multiset `F`. Track multiplicities of its distinct entries and the count outside it. When the current multiset is contained in `F` return the exact squared answer from a fixed finite table, otherwise return `kE`. This is hereditary even across the boundary by Cauchy–Schwarz. Each fixed scheme takes constant work in `k` at fixed dimension and word size. A pointwise least scheme among all such polynomial schemes would equal the exact answer at every `F`, contradicting the reduction. Preprocessing, uniformity and available summaries matter. Reading even one unrestricted dense vector costs Ω(d) scalar accesses in the worst case.

### Implementation audit

[OBSTRUCTION] **Actual failure in `data_plane.gesb_z_compose_frame_coords`.** At `quantum_bits=16` put both coordinates in one block. Use six rows `(4096,4096)` and one negative copy. In grid units `a=2²⁸`. Each column’s old absolute sum is `7a≤2³¹−1`. The additive energy is `14a²` and the full squared sum is `50a²`, both within `C=2⁶²−1`. Removing the negative makes the squared sum `72a²>C`. The actual routine accepts the original then rejects the survivor block. With two negative copies the old column guard rejects `8a`, while a bare split admits `6a` with current squared sum `32a²` and the same unsafe future subset. The new test reproduces the old path and checks the counterfactual sign inequality. `deletion_breaks_block` checks the seven-row arithmetic.

[PROVED] **Kernel · sufficient v4 transaction.** Per fixed query, block, basis and set of independently fixed contributions, retain exact `P,N,E`. Add or subtract the authenticated row’s positive parts, negative parts and squared energy atomically. Reject stale or repeated debits. Before committing require

$$
 E\le C,\qquad \sum_{j\in b}\max(P_j,N_j)^2\le C,
 \qquad Z=P-N.
$$

[PROVED] Use widened arithmetic or compare each proposed nonnegative increment to remaining capacity before adding. Never take a signed absolute value of the minimum integer. Cache the sum of squared maxima by replacing the old square per changed coordinate. The complexity is O(1) per touched coordinate, independent of the number of enrolled rows. All three nonnegative totals are nonincreasing on deletion. `safe_block` proves every sublist stays within both caps and the grid multiplier is maximal. A stronger certificate with extra information can admit more blocks. This is a research rule, not a modification of the runtime.

| Status | Actual path | Effect of changing only the column guard |
|---|---|---|
| [PROVED] | `ExactCompositionalBank.compose_z`, `exact_sum_compose_frame_coords` | For validated signed lattice values and fixed open gates, separate totals ≤ `2⁶²−1` suffice for all partial sums. Preserve sticky authorization, veto priority, certificate addition, per-skill caps, shape and dtype checks. Recompute or independently bound both safety and content branches. Removing the last veto can activate previously unchecked content. |
| [OBSTRUCTION] | `safe_serve` | With base `b=7·2⁶⁰` and deltas `±2⁶¹` the full sum fits, yet deleting the negative yields `9·2⁶⁰`. For all future subsets test `b+P≤2⁶³−1` and `b−N≥−2⁶³` in widened arithmetic. The existing final check can reject individual calls. |
| [OBSTRUCTION] | `gesb_z_compose_frame_coords`, corresponding Torch and streaming paths | A split controls the individual squares only. Keep `E` and certify `N_b=‖Z_b‖²` as above. The frame readout uses `Z E/(L max(E,N_b))` with the zero case handled separately. Its squared norm is ≤ `E/L²` in exact arithmetic by the two cases. This is a different readout from the grid optimizer. |
| [PROVED] | `lemma_cpp.accumulate/readout`, GESB-Z v3 | There is no symmetric column guard to replace. The routine requires 1 through 127 rows and `E≤⌊(2⁶³−1)/127⌋`. Cauchy–Schwarz gives `N≤kE` for each subset. Retain this guard and the separate empty-state policy. With `q=65536` and `L=4096`, `abs(m Zⱼ)<2⁴⁸`, exactly convertible to binary64. Use wide integers for `Bq²`. |
| [PROVED] | `CompositionAndLemmaCPPVerified.step_iff` and `psi_p4_spectral` | Keep `B=min(E,c)` and `N=‖Z‖²`. For `N=0` use `m=q`, otherwise `m=min(q,⌊√(Bq²/N)⌋)`. Then `m²N≤Bq²` and no larger admissible grid point exists. The new kernel independently proves the same maximality specification by finite descent, without claiming extraction of a square-root routine. |
| [PROVED] | Matrix P4 | For positive q,L and nonnegative τ, `‖mZ/(qL)‖op² ≤ ‖mZ/(qL)‖F² ≤ c/L² ≤ τ²` if the cap covers the entire matrix. For disjoint entry blocks allocate caps summing to at most `τ²L²`. Keep QR–SVD checks for the engine’s actual per-adapter map and account for any non-isometric frame. |
| [OBSTRUCTION] | Unjustified stronger conclusions | Two identical unit maps individually meet a unit cap and add to twice the identity. A block cap per entry alone also fails on `[1,1]`. `E` is monotone under deletion, `N` and the readout energy need not be. Integer exactness need not survive a floating cast, e.g. `2⁵³+1`. Query-dependent rows must be revalidated when hidden states or gates change. |


## 4. C-S2 • Autoregressive partition locks

[OBSTRUCTION] **Marginal counterexample.** On `{a,b,o}` with support `{a,b}` let first-token laws be `p=(2,2,4)/8` and `q=(3,1,4)/8`. This is a legal lock with support multipliers `3/2,1/2`. At the second step take the same outside probabilities `(3,1,2)/4` after the respective prefixes under both laws, dividing remaining mass equally. The outside marginal changes from `16/32` to `18/32`. The path `oo` stays at `1/4`, while `ao` changes from `6/32` to `9/32`. There is no same-prefix KV discrepancy in this example. Conversely, if a modified cache changes a matching prefix’s baseline weights from `(1,1,1)` to `(1,1,2)`, locking to that modified baseline preserves 1/2 instead of the desired 1/3.

[OBSTRUCTION] **Other overclaims.** When `S=V` there are no outside outcomes. The lock is a global shift of the edited logits, so a constant edit preserves the entire distribution. The current Python support API rejects a full set. If support weights `(1,2)` are swapped directly, their sum stays fixed without a nonzero correction. For singleton `S` a correct lock removes the whole edit. An outside guarantee does not identify a unique implementation.

[PROVED] **Derivation · fixed horizon, finite vocabulary.** Use positive base and edited conditional probabilities on the same token histories, and the same deterministic support rule `S_t(h)`. Include EOS as an absorbing convention on compatible histories if needed. At each matching prefix `h` put `a=p(S|h)`, `r=p(·|S,h)` and `Λ=log E_r exp δ`. Assume the lock uses the true base conditionals, leaving the outside numerators unchanged. Then

$$
 q(i|h)=
 \begin{cases}p(i|h)e^{\delta_i-\Lambda}&i\in S,\\
 p(i|h)&i\notin S.\end{cases}
\qquad
 \log\frac{Q(y)}{P(y)}
 =\sum_{t:y_t\in S_t(y_{<t})}(\delta_{t,y_t}-\Lambda_t).
$$

[PROVED] Factor the sequence probabilities and cancel each outside edge. Thus **a path has equal probability iff this sum vanishes**. All-outside trajectories, their union, and their conditional law given that union (if positive) agree. An inside visit need not spoil equality. Factors `3/2` and `2/3` cancel. Equality of every prefix probability on one path is equivalent to each visited factor equaling 1, by dividing consecutive products. `trajectory_iff` is the common-denominator finite kernel for this cancellation. With zeros, compare zero-probability paths directly. Any positive P path with zero Q probability makes forward KL infinite.

[PROVED] **Derivation · full sequence KL.** Taking the negative P-expectation and conditioning on prefixes gives

$$
 D_{\rm KL}(P\|Q)
 =\sum_{t=1}^T\mathbb E_{h\sim P_{<t}}
 \big[a_t(h)\{\Lambda_t(h)-\mathbb E_{r_t}\delta_t\}\big]
 =\sum_t\mathbb E_{P_{<t}}[a_t D_{\rm KL}(r_t\|q_t(\cdot\mid S_t,h))].
$$

[PROVED] Empty supports contribute zero. Strict convexity of exp makes each bracket nonnegative, with equality exactly for edits constant on the support up to null sets. Hence full KL vanishes iff that holds at every P-reachable prefix with positive support mass. For range `w=max δ−min δ>0` the sharp per-unit-support upper bound is

$$
 \Lambda-E_r\delta\le
 \log\!\left(\frac{e^w-1}{w}\right)-1+\frac{w}{e^w-1}.
$$

[PROVED] Translate to `[0,w]`. The chord bound for exp gives `log(1+t(eʷ−1))−tw` at normalized mean `t`. Maximize at `t=1/w−1/(eʷ−1)`. A two-endpoint law with that upper-end mass attains equality. The continuous zero-range limit is zero.

[PROVED] **Derivation · exact leakage condition.** In general define `ρ_t(i,h)=log(q_t(i|h)/p_t(i|h))` from the actual conditional laws, after masks, temperature changes and cache updates. Path equality is exactly `Σρ_t=0`. At a given prefix every outside probability agrees iff the outside logit differences all equal the full shift `log Z_q−log Z_p`. A support-only correction cannot repair unequal outside differences. If the protected probabilities agree on all outside edges reachable by outside-only prefixes, every outside prefix cylinder has equal mass. Conversely divide parent and child cylinder probabilities to recover local equality. Equality at a terminal horizon alone can allow cancellations.

[PROVED] For any common prefix-dependent event `A(h)⊆O_t(h)` write `f(h)=p_t(A(h)|h)`. Subtract the two mixture formulas to obtain

$$
 Q(A)-P(A)=\sum_h(Q_{<t}-P_{<t})(h)f(h)
       +\sum_h Q_{<t}(h)\{q_t(A(h)|h)-f(h)\}.
$$

[PROVED] The second term is zero under an exact matching-prefix lock. The first vanishes **iff** the changed prefix measure annihilates `f`. Apply this to every protected singleton for marginal equality. Its magnitude is at most `osc(f) TV(P_{<t},Q_{<t})` by centering at the minimum. Under arbitrary prefix reweighting, a constant `f` is necessary and sufficient. A changed token affecting later KV normally changes the mixture of histories. A logit-only edit with frozen deterministic cache dynamics leaves matching token histories comparable. If stochastic state is latent, condition on a common sufficient state or use the marginalized conditionals. Truncating to top-k or nucleus sampling can change the domain, so verify the resulting sampling laws.

[OBSTRUCTION] **No gain-only floor or size-only FP64 bound.** On a sparse edit with range constraint `|δᵢ|≤r`, taking the base support mass toward zero makes even the worst outside CE change vanish for fixed r, irrespective of final gain or vocabulary size. In `support_split` take base `(1,1,1)`, support `(0,1)` and both edits `2⁶⁰`. Binary64 loses the ones and the small log-partition correction. The returned logits are `(0,0,1)`, giving outside CE change `log((2+e)/(3e))`, far beyond `16u log 2`. All inputs are finite.

[PROVED] **Replacement bound.** Before locking, the exact outside CE change is `log(1−a+a E_r exp δ)`. Its closed sharp interval is `[log(1−a+a e⁻ʳ),log(1−a+a eʳ)]`, with constant endpoint edits. If a computed lock introduces componentwise logit errors `|eᵢ|≤η_t(h)` relative to the ideal logits, the log-partition error is at most η by factoring out `exp(±η)`. Each outside log-ratio is bounded by `2η`, or η when outside logits are exact. An outside path therefore lies between `exp(−Σ2η)` and `exp(Σ2η)` times base probability. To certify a numeric η one needs actual input, range, summation and library-error assumptions.

[EMPIRICAL ON SILICON] Bundle Wave 1 stage 2 gives median C+ certificate `22.6999` nats, maximum `67.2654` and median tightness `1.6409`. Wave 3 stage 4 reports maximum outside drift `40.8144` unlocked and `7.105427357601002e-15` locked with both own-task accuracies `79.5833%`. Wave 4 stage 4 reports maximum `0.0` for its checks.

[OBSTRUCTION] The C+ statistic is an upper certificate on one protocol, while the locked statistic measures outside CE on another. Their ratio is not a measured causal reduction. Wave 4’s stage name “composition_multitoken” and its three displayed error fields do not establish autoregressive marginal invariance.

## 5. The remaining four silicon surprises

### C-S1 • Quantization and 32 KiB

[OBSTRUCTION] **Counterexample.** For a binary head competing with logit zero, use weights `(.49,7)`, unit-step signed 4-bit rounding and feature `(1,−.2/7)`. The score goes from .29 to −.2. Label the first class correct and accuracy falls. Reverse the label and accuracy rises. Pad with zeros in a residual subspace, repeat observations or keep one. Taking every router gap larger than the error oscillation gives zero route flips, even with nonzero quantization noise.

[EMPIRICAL ON SILICON] Bundle Wave 3 stage 4 reports head-only drop `−0.2667` pp, router-only drop `0.3333` pp, joint drop `0.0` pp, `56` route changes in `1456` evaluations, and raw and joint routed macro accuracy `77.8381%`. The maximum packet is `32671` bytes. Wave 4 stage 4 lists `19381.0` packet bytes, without the same factorial accuracy table.

[PROVED] **Derivation · paired effects.** From the displayed drops the interaction `D_joint−D_router−D_head` is `−0.0666` pp, subject to display rounding. The two main effects alone do not sum to zero. For normalized macro weights `wᵢ` the exact drop in points is `100 Σwᵢ(1_{correct→wrong}−1_{wrong→correct})`. An argmax can change only if the original top gap is at most `osc(error)`, since the old winner must lose its pairwise advantage. Thus the absolute drop is bounded by 100 times the weight of changed routes or at-risk head decisions on unchanged routes. Count any other discontinuous gate change as a changed route. The constant is attainable with a binary flip. A raw micro flip count alone does not give this macro bound.

[OBSTRUCTION] **Packet identification.** `lemma_cpp.encode` packs seven 3584-dimensional shared H residual rows at four bits. `crE`, `crH` and `ch` use eight-bit coefficients. Dedicated head direction count is three or four on the non-base path. A one-bit reduction on four such rows saves 1792 bytes, less than 2 KiB. On all seven it saves 3136 bytes, touching the router too. No current three-bit decoder or per-group distortion curves are supplied. The fixed Qwen/BGE profile does not directly specify a Llama packet. Accuracy drops are signed and cannot be substituted for positive distortion coefficients.

[PROVED] **Derivation · closed-form model optimum.** Let `F` fixed bytes cover shared metadata, shared basis, row scales and biases. Put `C=32768−F`, `r+h=C` trainable byte budgets, `n_R,n_H>0` coded scalar counts, `A_R,A_H>0` calibrated loss scales. Assume separable squared quantization loss `D=A_R 2^(−16r/n_R)+A_H 2^(−16h/n_H)`. The factor 16 is twice eight bits per byte. This is a model hypothesis. It follows, for example, for independent uniform errors of width `wⱼ 2^(−8r/n_R)` under a diagonal quadratic loss with `A_R=Σλⱼwⱼ²/12` and analogously for H. The variance follows by integrating the square over a centered interval.

$$
 r^*=\operatorname{clip}_{[0,C]}
 \left(\frac{n_R C}{n_R+n_H}
 +\frac{n_Rn_H}{16(n_R+n_H)}
 \log_2\frac{A_R n_H}{A_H n_R}\right),\qquad h^*=C-r^*.
$$

[PROVED] Differentiate along `h=C−r`. The marginal reductions are `16 log(2) A_j 2^(−16B_j/n_j)/n_j`. Strict convexity gives the unique continuous optimum. Intersect with any minimum/maximum feasible rates. For integer bytes compare feasible floor and ceiling. For discrete packet profiles enumerate allowed encodings and charge all padding and shared fields. If only one coefficient is zero, allocate all free bytes to the other. Without distortion data, opposite coefficient ratios force opposite endpoints, proving non-identification.

[PROVED] **Worked allocation, explicitly hypothetical.** For the 14-class, 25-row-per-view maximum profile, a redesign varying just the coefficient streams has `n_R=25(258+263)=13025`, `n_H=14·263=3682` and `F=1024+2·1028+7·1796+50·4+14·8=15964`. Current payload arithmetic gives `F+n_R+n_H=32671`. Allowing the full requested ceiling gives `C=16804`. At equal per-scalar sensitivities `A_R/n_R=A_H/n_H`, the best integer payload split is **13101 / 3703 bytes**. If all fixed costs are booked to the first account, the two all-in budgets are **29065 / 3703 bytes**. Any other bookkeeping split of F is equivalent. This illustration requires a revised format. Under the unchanged `MAX_BYTES=32671` and fixed field widths there is no such free reallocation. To vary only prototypes, isolate their actual E/H row counts and move all other fields into F.

[OBSTRUCTION] A prediction about halving route changes or achieving negative drops on every seed cannot be certified here. A discriminating experiment would freeze each dataset split, measure the four paired cells at each feasible byte allocation, fit distortion on calibration data only, and evaluate the interaction and weighted borderline cases on held-out data. Report both backbone profiles separately.


### C-S3 • Search parity, semantic recall and the full ROC frontier

[OBSTRUCTION] A constant classifier on two disjoint point masses has AUC 1/2 and population TV 1. Empirical TV on disjoint samples of the same continuous law can equal 1 even when population TV is 0. A fixed rule’s recall-minus-bleed witnesses a **lower** bound on TV. Neither its AUC nor exact nearest-neighbor agreement supplies the claimed TV upper bound or identifies the optimal rule.

[EMPIRICAL ON SILICON] Wave 1 stage 1 reports `266/300` orphan-to-base and `30/120` adversarial hijacks. Its order accuracies for the two routers are `76.867%` and `78.68%`. Wave 3 stage 3 reports `0` brute-force disagreements in `200` queries with `10000` skills. The separate CRUCIBLE-02 summary reports ToolRet R@1 `33.33%`. The bundle does not supply a ToolRet orphan rate or a measured pairwise BGE-M3 TV.

[PROVED] **Derivation · sharp randomized tradeoff.** Let `P` be the live law and `Q` the orphan law on the same observed features, with the same admissible test `0≤f≤1`. The Wave 1 count leaves `300−266=34` non-base outcomes. This alone gives no pairwise TV upper bound. For finite normalized laws, the minimum bleed at recall at least r is

$$
 \beta(r)=\min_{P f\ge r} Q f
 =\sup_{\lambda\ge0}\left(\lambda r-\sum_x[\lambda P(x)-Q(x)]_+\right).
$$

[PROVED] Each point contributes at most its positive excess, proving the lower bound. Fill outcomes in increasing `Q/P` order, ignoring `P=0`. Take a fraction of the last tie class to hit r. Setting λ to that class’s ratio gives equality term by term. Use the zero rule at r=0. Deterministic restrictions can increase the minimum. `roc_line` and `roc_attained` certify the integer supporting lines for all rational slopes. The fractional boundary argument is analytic. This refines `OptimalOwnRouteBayesVerified.finite_np`, `variation_floor` and the candidate’s slope-one witness. To use it for a changing multi-skill router, specify a fixed post-excision bank and an acceptance event or a specified mixture of orphans.

[PROVED] At λ=1 the bound is `max(0,r−TV)`. Achieving .98 recall with .98 fallback requires `TV≥.96`. It need not suffice. At recall .98 the earlier binary example needs .49 bleed, while `P=(.5,.5,0)` and `Q=(0,.5,.5)` need .48 at the same TV of .5. For a fixed frozen representation any randomized downstream mapping is just a test of that representation after averaging its random coins, so it cannot improve the frontier. New information or different operational targets are needed to cross the optimum. A better rule can still improve over a suboptimal current operating point.

### C-S4 • Wire versus elapsed time

[OBSTRUCTION] In abstract time units, `max(100,40)=100` and `max(101,8)=101`. Perfect compute/communication overlap can hide all wire savings. A serial implementation can likewise spend an arbitrarily large extra time on synchronization or replays. These are model witnesses, not hardware measurements.

[EMPIRICAL ON SILICON] Wave 3 stage 5 records `8.2624` logical bytes per element, compression `4.841×`, `2` replayed blocks among `5648`, `29.0324` ms for E5 and `17.0117` ms for E4. Wave 4 stage 5 reports means `17.051855` ms for E5 and `32.255936` ms for E4 Layout-B, with `8.253906` and `40` bytes per element respectively. The native `0.0983` ms is from Wave 2 stage 5, which explicitly says simulated TP8 on one GPU without NCCL.

[PROVED] **Derivation · exact conditional crossover.** In the serial model let `Tᵢ=Cᵢ+Lᵢ+Wᵢ/β` with effective byte rate `β>0`, including all replay costs, synchronization, packing and metadata exactly once. Let `Δ=C₅+L₅−C₄−L₄` and `S=W₄−W₅`. Then `T₅<T₄` iff `βΔ<S`. For `S>0` a nonpositive Δ always wins. For positive Δ the threshold is `S/Δ`, with equality a tie. `crossover` proves the integer form after clearing time and byte units for nonnegative overhead and savings.

[PROVED] For an ideal equal-chunk p-rank ring with reduce-scatter and all-gather and N total elements, each rank sends `N bᵢ/p` in each of `2(p−1)` stages. Thus `Wᵢ=2(p−1)N bᵢ/p` per rank, plus any other traffic. A full tensor difference is not the per-stage difference. If `β` is measured end-to-end collective throughput that already includes the ring factor, use the corresponding logical volume instead. With overlap, compare actual critical paths, e.g. `max(Cᵢ,Wᵢ/β)+Lᵢ` for perfect overlap. The two single-device comparisons identify no universal link threshold, fused speedup or cause of the change. Test matched layouts at identical N, p, data, replay policy and synchronization, and record realized traffic and wall time jointly.

### C-S5 • Retrieval, parameter updates and information

[OBSTRUCTION] Let a uniform latent ID be a bit. A bijective query encoding gives full mutual information, yet a lexical retriever whose documents use a swapped code always selects the wrong document. A learned inverse is perfect. If the ID is independent of every available input, both systems have the same best guessing probability. With a 3/4 prior the best guess succeeds 3/4 of the time, not 1/2. A rule applied to every prompt can succeed without identifying any latent ID. These are different targets.

[EMPIRICAL ON SILICON] Bundle Wave 1 Cortex gives Jubilee final routing `65.0%` and final average accuracy `58.333%`. Wave 2 Track 1 gives routing `30.0%` and final accuracy `20.0%`. Its CL-Bench protocol replication gives `83.333%` routing and `16.667%` final average accuracy. Wave 4 stage 1 reports mean retrieval R@1 `1.0` with mean `282.8` bytes per fact.

[PROVED] **Inspection.** CRUCIBLE-01 separately summarizes `57.5×` KV and `31,654×` FLOPs for its `K=50` regime. Those cannot both follow just by squaring one length multiplier since `57.5²=3306.25`. Retrieval R@1, routing and final answer accuracy have different denominators or events. Wave 4 stage 2 in the bundle measures routing and Abelian checks, with no displayed S1/S3 TTFT result.

[PROVED] **Derivation · decision boundary.** For finite observation X, target ID J and 0/1 loss, optimal success is `Σₓ maxⱼ Pr(X=x,J=j)`, by choosing the best label separately at each x. Independence gives `maxⱼ Pr(J=j)`. This applies to any engine with the same information. For a fixed set of feasible engines, let `L_e(x)` be conditional expected end-task loss plus priced compute, storage and latency. Require evidence, veto and deletion contracts first. With no cross-query coupling choose the minimum `L_e(x)` pointwise. With two engines choose retrieval iff its risk advantage covers its extra priced cost. This follows by summing the pointwise minima, with ties arbitrary. Include router overhead and its errors. A fixed build cost or global resource cap couples choices and invalidates a purely pointwise rule.

[PROVED] In a stipulated prefill model with base length L, added length `m=K_active ℓ`, KV cost `vL` and attention cost `aL²`, the incremental price in common units is `v m + a(2Lm+m²)`. If retrieval has available risk-plus-cost advantage `D≥0` before this increment and `a>0`, the break-even length is

$$
 m_*=\frac{\sqrt{(v+2aL)^2+4aD}-(v+2aL)}{2a}.
$$

[PROVED] The polynomial is increasing for nonnegative costs, so retrieval is preferred for `m≤m_*`, with ties permitted. For `a=0,v>0` the threshold is `D/v`. If both increments vanish compare directly. This model gives a falsifiable cost inequality at matched quality. It does not predict real prefill time without calibration. None of C-S1 through C-S5 requires assuming an unmeasured hardware law.

## 6. v3.0 frontier and cross-proof index

| ID | Status | Exact boundary | What would change the conclusion |
|---|---|---|---|
| F1 | [PROVED] | Fixed-channel randomized ROC frontier `β(r)`, including zero-cue independence | Additional distinguishing information, a changed task or relaxed operating point |
| F2 | [PROVED] | Eviction obstructs recovery iff an allowed counterfactual splits an observation fiber | Retain distinguishing audit state or restrict queries. Exact histories can cost linear space. |
| F3 | [OBSTRUCTION] | Two histories with identical locally restored bytes but distinct freshness targets cannot be separated locally | Independent freshness witness outside the rollback domain |
| F4 | [PROVED] | The losses `a²` and `(a−1)²` with identical observation require different minimizers. Worst regret on this pair is at least 1/4, attained at 1/2. | Specify the downstream objective and supply distinguishing calibration data |
| F5 | [OBSTRUCTION] | A measured residual channel defeats a tested zero-leakage claim. It does not establish impossibility for every software construction or prove all-channel isolation. | State the leakage model and prove or measure the relevant isolation property |
| F6 | [OBSTRUCTION] | Fused distributed throughput and complete second-backbone task quality remain evidence gaps, not mathematical impossibilities | Matched distributed timing, actual wire traffic and held-out task-quality studies |
| F7 | [PROVED] | Positional exactness costs information. With alphabet size m and distinguishable singleton outputs, two interval deletions can isolate any position. Equal length-T summaries must encode the same word, so at least `⌈T log₂m⌉` bits are needed in a fixed-length state. | External postings, compressed restricted histories, fewer queries or error |
| F8 | [OBSTRUCTION] | Exact general vector or indefinite operator subset certification in variable dimension subsumes Max-Cut | Restricted structure, richer computation budget, or a stated conservative summary |
| F9 | [PROVED] | Exact locality of a survivor's compiled bytes for every mutable sibling context forces the compiler to factor through own data and immutable prior. Compare any context with the empty context. | Change the observable, freeze the prior, or pay for dependency-aware rebuilds |
| F10 | [OBSTRUCTION] | Finite arithmetic can forbid nontrivial locks. With positive integer mass quanta, support total 2 and two supported outcomes, the only positive split is (1,1). Reassociation before exact accumulation can also erase information. | Widen or change representation, constrain domain, or certify a tolerance |
| F11 | [PROVED] | Full prefix probabilities and nontrivial autoregressive edits cannot both be preserved on positive paths. Ratios of successive prefix masses determine every transition. | Protect selected cylinders or compare matching conditionals instead |
| F12 | [PROVED] | No finite passing sample proves a universal refinement over untested inputs. Two functions can agree on every tested point and differ at the next. For n independent Bernoulli checks with zero failures the one-sided confidence `1−α` upper failure limit is `1−α^(1/n)`, by inverting `(1−p)^n=α`. | Exhaust the actual finite domain, prove implementation refinement, or state the sampling population and uncertainty |

[PROVED] **Scope.** F7 and F9 are already latent in `positions_recover` and `necessity_own_route_for_zero_blast`. F10 concerns a specified numerical representation. F12 distinguishes a deductive limit from its conditional sampling calculation. These are additions to the roadmap, not claims of priority.

| Status | Baseline modules, grouped once | Cross-proof role | Crucibles |
|---|---|---|---|
| [PROVED] | `ContinualTTTVerified`, `MaxwellFundamentalCLTheorem`, `MaxwellUnificationKernel` | `receipt_iff`, `classII`, `sharp_suffix`, `predictive_minimality`, `hot_eq_cold_universal` separate the observation, algebra and available work | 01, 04 |
| [PROVED] | `JubileeAlgebraicArmor`, `JubileeUnificationM1M5`, `SR47SiliconCertification` | `symL1Ok_sublist`, `m4_symL1_budget_guarantees_excision_no_overflow` and `monotonic_wal_recovery_no_rollback` rely on separate numerical and persistence hypotheses | 05, 06, 08 |
| [PROVED] | `JubileeV1Capstone`, `JubileeV2Capstone` | `p2_safety_veto_counting_lift_exact` and `p5_mw_e5_window_certificate_zero_ulp` distinguish counted vetoes from interval certificates | 03, 05, 08 |
| [PROVED] | `CompositionAndLemmaCPPVerified`, `LemmaCPlusVerified`, `Track3NonOrthogonalComposition` | `lock_partition`, `psi_p4_spectral`, `lemmaCPlus_gain_weighted_cone_rmsnorm_certificate` and `gesb_block_energy_le_sum_individual` control different observables | 03, 06 |
| [PROVED] | `NeuroGenesisGrowthVerified`, `NeuroGenesisReal`, `OursGDeepGenerativeVerified` | `collision_obstruction`, `compensation` and `fork_kv_selective_replay_hot_eq_cold` specify the protected channel and replay assumptions | 04, 07 |
| [PROVED] | `Track2OwnRouteV3Verified`, `OptimalOwnRouteBayesVerified`, `LifelongJubileeTrack4` | `own_route_v3_delsha_zero`, `finite_np`, `adaptive_pooled_basis_breaks_hot_eq_cold` separate local compilation, statistical testing and mutable priors | 01, 02 |
| [PROVED] | `SevenPillars`, `Analysis`, `JubileeGrandMetaUnification` | `all_subsets_safe`, `tv_orphan`, `conservative_bet`, `exact_excision_closed_iff_split_pos_neg` and the slope-one TV inequality supply the scalar baseline | 01–08 |

## 7. Reproduction and scope of certification

[PROVED] The accompanying standalone source imports only `Init`. Its 32 theorems each have an axiom audit below. The allowed standard Lean dependencies used are `propext`, `Quot.sound` and `Classical.choice`. No custom axioms, placeholders, native decision shortcuts or implementation overrides occur. Checked using Lean 4.36.0 with warnings as errors. The seven Mathlib-backed baseline files were inspected against the bundle, without a fresh Mathlib rebuild. The 13 pure-Init baseline modules were rechecked.

[PROVED] From the directory containing this report, run the first two commands for the standalone checks. In the repository the third command also tests the current engine, with NumPy and standard library only. It expects the documented old block failure and numerical witness so that behavior changes trigger review.

```powershell
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true JubileeCrossProof.lean
python -B test_cross_proof.py
python -O -B test_cross_proof.py --engine
```

[PROVED] The original 7 Sprint 7 tests, 13 targeted engine tests and 178-test repository suite passed in the local environment. The original repository run flagged a path literal in the Sprint 7 test’s own regex. A portable drive and separator pattern now scans the test itself and the new directory. Finite falsification checks cover transition maps, tree cuts, indistinguishable transcripts, sign envelopes, Max-Cut encoding, PSD sums, sampled SDP rounding identities, grid maxima, RMS compensation, prefix enumeration, both KL formulas, the allocation optimum, ROC duality, serial and overlapped cost examples, and the finite decision rule. Samples do not establish asymptotic complexity, global relaxation sharpness, population behavior or silicon performance. The baseline audit continues to count its original 20 modules and scans this extension separately.

[OBSTRUCTION] The release engine, whitepaper and original candidate remain unchanged. Independent hostile review and matched new hardware experiments remain outstanding. The research extension is not a release certification.

### Mathematical references

[PROVED] [1] M. R. Garey, D. S. Johnson and L. Stockmeyer, “Some simplified NP-complete graph problems,” Theoretical Computer Science 1 (1976), 237–267. Simple Max-Cut hardness is the external complexity input.

[PROVED] [2] J. Briët, F. M. de Oliveira Filho and F. Vallentin, “The positive semidefinite Grothendieck problem with rank constraint,” introduction, Optimization Online manuscript 2443. The external sharpness input is the asymptotic PSD sign relaxation gap. Section 3 gives the transfer to subset sums.

## Appendix • Standalone Lean kernel

[PROVED] The following code matches `JubileeCrossProof.lean`.

```lean
import Init

/- [PROVED] Abstract contracts only. Chronological product means left word first. -/
set_option autoImplicit false
namespace CrossProof

structure Action (M X : Type) where
  one : M
  join : M → M → M
  run : X → M → X
  left : ∀ a, join one a = a
  right : ∀ a, join a one = a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idle : ∀ s, run s one = s
  seq : ∀ s a b, run s (join a b) = run (run s a) b

namespace Action
variable {M X I : Type} (A : Action M X)

/-- [PROVED] One receipt for a whole block, arbitrary suffix, repeated blocks allowed. -/
theorem debit_iff (a : M) (undo : X → X) :
    (∀ s b, undo (A.run (A.run s a) b) = A.run s b) ↔
    (∀ s, undo (A.run s a) = s) ∧
    (∀ s b, A.run (A.run s a) b = A.run (A.run s b) a) := by
  constructor
  · intro h
    have last (s : X) : undo (A.run s a) = s := by
      simpa only [A.idle] using h s A.one
    refine ⟨last, fun s b => ?_⟩
    have h' := h s (A.join b a)
    rw [A.seq, A.seq, last] at h'
    exact h'
  · rintro ⟨last, commute⟩ s b
    rw [commute, last]

def fold (f : I → M) : List I → M
  | [] => A.one
  | i :: is => A.join (f i) (fold f is)

theorem fold_append (f : I → M) (u v : List I) :
    A.fold f (u ++ v) = A.join (A.fold f u) (A.fold f v) := by
  induction u with
  | nil => simp [fold, A.left]
  | cons _ _ ih => simp [fold, ih, A.assoc]

inductive Tree (I : Type) where
  | empty
  | leaf (i : I)
  | branch (l r : Tree I)

def word : Tree I → List I
  | .empty => []
  | .leaf i => [i]
  | .branch l r => word l ++ word r

def reduce (f : I → M) : Tree I → M
  | .empty => A.one
  | .leaf i => f i
  | .branch l r => A.join (reduce f l) (reduce f r)

def prune (keep : I → Bool) : Tree I → Tree I
  | .empty => .empty
  | .leaf i => if keep i then .leaf i else .empty
  | .branch l r => .branch (prune keep l) (prune keep r)

theorem tree_lift (f : I → M) (keep : I → Bool) (t : Tree I) :
    A.reduce f (prune keep t) = A.fold f ((word t).filter keep) := by
  induction t with
  | empty => rfl
  | leaf i => cases h : keep i <;> simp [prune, h, reduce, word, fold, A.right]
  | branch l r hl hr =>
    simp only [prune, reduce, word, List.filter_append, A.fold_append, hl, hr]

/-- [PROVED] A hot receipt and a tree cut act identically on every initial state.
    No global commutativity, no inverse for the prefix or suffix. -/
theorem two_lifts (f : I → M) (keep : I → Bool) (t : Tree I)
    (u v : List I) (a : M) (undo : X → X)
    (cut : (word t).filter keep = u ++ v)
    (before : A.reduce f t = A.join (A.join (A.fold f u) a) (A.fold f v))
    (last : ∀ s, undo (A.run s a) = s)
    (comm : ∀ s b, A.run (A.run s a) b = A.run (A.run s b) a)
    (s : X) :
    undo (A.run s (A.reduce f t)) = A.run s (A.reduce f (prune keep t)) := by
  rw [before, A.tree_lift, cut, A.fold_append, A.seq, A.seq, A.seq]
  exact (A.debit_iff a undo).2 ⟨last, comm⟩ _ _

/-- [PROVED] For one contiguous erased word the two factorizations follow from the mask. -/
theorem span (f : I → M) (keep : I → Bool) (t : Tree I)
    (u d v : List I) (undo : X → X) (hist : word t = u ++ d ++ v)
    (hu : u.filter keep = u) (hd : d.filter keep = []) (hv : v.filter keep = v)
    (last : ∀ s, undo (A.run s (A.fold f d)) = s)
    (comm : ∀ s b, A.run (A.run s (A.fold f d)) b = A.run (A.run s b) (A.fold f d))
    (s : X) :
    undo (A.run s (A.reduce f t)) = A.run s (A.reduce f (prune keep t)) := by
  have all (w : Tree I) : A.reduce f w = A.fold f (word w) := by
    induction w with
    | empty => rfl
    | leaf i => simp [reduce, word, fold, A.right]
    | branch l r hl hr => simp only [reduce, word, A.fold_append, hl, hr]
  apply A.two_lifts f keep t u v (A.fold f d) undo _ _ last comm s
  · simp [hist, List.filter_append, hu, hd, hv]
  · rw [all, hist, A.fold_append, A.fold_append]
end Action

/-- [PROVED] A constructive section only on realized observations suffices. -/
theorem fiber_on_image {S O Y : Type} (obs : S → O) (goal : S → Y)
    (pick : O → S) (onImage : ∀ s, obs (pick (obs s)) = obs s) :
    (∃ d : O → Y, ∀ s, d (obs s) = goal s) ↔
    (∀ s t, obs s = obs t → goal s = goal t) := by
  constructor
  · rintro ⟨d, hd⟩ s t e
    exact (hd s).symm.trans ((congrArg d e).trans (hd t))
  · intro h
    exact ⟨fun o => goal (pick o), fun s => h _ _ (onImage s)⟩

/- [PROVED] Homogeneous scale on protected data. Only inverses of scales are used. -/
structure Gauge (G X : Type) extends Action G X where
  inv : G → G
  cancel : ∀ g, join g (inv g) = one
  back : ∀ g, join (inv g) g = one
  scale : X → G
  homogeneous : ∀ x g, scale (run x g) = join (scale x) g

namespace Gauge
variable {G X : Type} (A : Gauge G X)

def norm (x : X) : X := A.run x (A.inv (A.scale x))

theorem restore (x : X) : A.run (A.norm x) (A.scale x) = x := by
  rw [norm, ← A.seq, A.back, A.idle]

theorem normalize_orbit (x : X) (g : G) : A.norm (A.run x g) = A.norm x := by
  have eq : A.run x g = A.run (A.norm x) (A.scale (A.run x g)) := by
    rw [A.homogeneous, A.seq, A.restore]
  unfold norm
  conv => lhs; arg 2; rw [eq]
  rw [← A.seq, A.cancel, A.idle]
  rfl

theorem protected_iff (x y : X) :
    A.norm y = A.norm x ↔ ∃ g : G, A.run x g = y := by
  constructor
  · intro h
    refine ⟨A.join (A.inv (A.scale x)) (A.scale y), ?_⟩
    rw [A.seq]
    change A.run (A.norm x) (A.scale y) = y
    rw [← h, A.restore]
  · rintro ⟨g, rfl⟩
    exact A.normalize_orbit x g

theorem unique_scale (x y : X) (g : G) (h : A.run x g = y) :
    g = A.join (A.inv (A.scale x)) (A.scale y) := by
  rw [← h, A.homogeneous, ← A.assoc, A.back, A.left]
end Gauge

section Box
variable {I : Type}

def pos : List Int → Nat
  | [] => 0
  | x :: xs => x.toNat + pos xs

def neg : List Int → Nat
  | [] => 0
  | x :: xs => (-x).toNat + neg xs

theorem enclosed {xs ys : List Int} (h : ys.Sublist xs) :
    -(neg xs : Int) ≤ ys.sum ∧ ys.sum ≤ (pos xs : Int) := by
  induction h with
  | slnil => simp [pos, neg]
  | cons _ _ ih => simp only [pos, neg, Int.natCast_add]; omega
  | cons_cons _ _ ih => simp only [pos, neg, List.sum_cons, Int.natCast_add]; omega

def P (xs : List (I → Int)) (i : I) := pos (xs.map (fun x => x i))
def N (xs : List (I → Int)) (i : I) := neg (xs.map (fun x => x i))
def total (xs : List (I → Int)) (i : I) := (xs.map (fun x => x i)).sum

def sq (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: is => (f i)^2 + sq f is

def radiusSq (p n : I → Nat) := sq (fun i => max (p i) (n i))
def normSq (xs : List (I → Int)) := sq (fun i => (total xs i).natAbs)

/-- [PROVED] The same survivor mask is applied in all columns. -/
theorem box_sound {xs ys : List (I → Int)} (h : ys.Sublist xs) (coords : List I) :
    normSq ys coords ≤ radiusSq (P xs) (N xs) coords := by
  unfold normSq radiusSq
  induction coords with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    apply Nat.add_le_add _ ih
    apply Nat.pow_le_pow_left
    have he := enclosed (h.map (fun x => x i))
    simp only [total, P, N]
    omega

def corner (p n : I → Nat) (i : I) : Int :=
  if n i ≤ p i then (p i : Int) else -(n i : Int)
def other (p n : I → Nat) (i : I) : Int :=
  if n i ≤ p i then -(n i : Int) else (p i : Int)

theorem realize (p n : I → Nat) :
    P [corner p n, other p n] = p ∧ N [corner p n, other p n] = n := by
  constructor <;> funext i <;> simp only [P, N, List.map, pos, neg, corner, other] <;>
    split <;> omega

theorem attain (p n : I → Nat) : normSq [corner p n] = radiusSq p n := by
  have h : (fun i => (total [corner p n] i).natAbs) = (fun i => max (p i) (n i)) := by
    funext i
    simp only [total, List.map, List.sum_cons, List.sum_nil, corner]
    split <;> omega
  unfold normSq radiusSq
  rw [h]

/-- [PROVED] Pointwise least squared Euclidean certificate from ONLY two sign totals.
    An unconstrained pair of rows realizes the extremal corner for each pair of totals. -/
theorem box_minimal (coords : List I) (g : (I → Nat) → (I → Nat) → Nat)
    (safe : ∀ xs ys : List (I → Int), ys.Sublist xs → normSq ys coords ≤ g (P xs) (N xs))
    (p n : I → Nat) : radiusSq p n coords ≤ g p n := by
  have h := safe [corner p n, other p n] [corner p n]
    (List.Sublist.cons_cons _ (List.Sublist.cons _ .slnil))
  rw [(realize p n).1, (realize p n).2, attain] at h
  exact h

/-- [PROVED] Exact cap test uniform over all inputs sharing these two summaries. -/
theorem box_exact (coords : List I) (p n : I → Nat) (cap : Nat) :
    (∀ xs ys : List (I → Int), P xs = p → N xs = n → ys.Sublist xs →
      normSq ys coords ≤ cap) ↔ radiusSq p n coords ≤ cap := by
  constructor
  · intro h
    rw [← attain]
    exact h _ _ (realize p n).1 (realize p n).2
      (List.Sublist.cons_cons _ (List.Sublist.cons _ .slnil))
  · rintro h xs ys rfl rfl sub
    exact Nat.le_trans (box_sound sub coords) h

def energy (cs : List I) : List (I → Int) → Nat
  | [] => 0
  | x :: xs => sq (fun i => (x i).natAbs) cs + energy cs xs

theorem energy_sub {xs ys : List (I → Int)} (sub : ys.Sublist xs) (cs : List I) :
    energy cs ys ≤ energy cs xs := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [energy]; omega
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

/-- [OBSTRUCTION] Actual 16-bit-grid block guard. Even the old absolute column guard passes. -/
theorem deletion_breaks_block :
    let a := 2^28
    let cap := 2^62 - 1
    7*a ≤ 2^31-1 ∧ 7*(2*a^2) ≤ cap ∧ 2*(5*a)^2 ≤ cap ∧ cap < 2*(6*a)^2 := by
  decide

/-- [OBSTRUCTION] A row matrix [1,1] maps [1,1] to 2 at unit entry cap. -/
theorem entrywise_not_spectral : (1+1 : Nat)^2 > 1^2 * (1^2+1^2) := by decide
end Box

/- [PROVED] Reference maximum on a finite grid, without a square root primitive. -/
def grid (rhs n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (k+1)^2*n ≤ rhs then k+1 else grid rhs n k

theorem grid_iff (rhs n k m : Nat) :
    m ≤ grid rhs n k ↔ m ≤ k ∧ m^2*n ≤ rhs := by
  induction k with
  | zero =>
    simp only [grid]
    by_cases h : m = 0
    · simp [h]
    · omega
  | succ k ih =>
    rw [grid]
    split
    · rename_i h
      exact ⟨fun le => ⟨le, Nat.le_trans (Nat.mul_le_mul_right n
        (Nat.pow_le_pow_left le 2)) h⟩, And.left⟩
    · rw [ih]
      constructor
      · exact fun h => ⟨Nat.le.step h.1, h.2⟩
      · rintro ⟨le, fit⟩
        by_cases e : m = k+1
        · subst m; contradiction
        · exact ⟨by omega, fit⟩

/-- [PROVED] Joint subset guard and maximal grid attenuation, including zero energy. -/
theorem safe_block {I : Type} (cs : List I) {xs ys : List (I → Int)} (h : ys.Sublist xs)
    (cap q c : Nat) (he : energy cs xs ≤ cap) (hn : radiusSq (P xs) (N xs) cs ≤ cap) :
    let n := normSq ys cs
    let e := energy cs ys
    let rhs := min e c * q^2
    let m := grid rhs n q
    e ≤ cap ∧ n ≤ cap ∧ m ≤ q ∧ m^2*n ≤ rhs ∧
      ∀ j, j ≤ q → j^2*n ≤ rhs → j ≤ m := by
  intro n e rhs m
  have fit := (grid_iff rhs n q m).mp (Nat.le_refl _)
  exact ⟨Nat.le_trans (energy_sub h cs) he, Nat.le_trans (box_sound h cs) hn,
    fit.1, fit.2, fun j hj hfit => (grid_iff rhs n q j).mpr ⟨hj, hfit⟩⟩

/- [PROVED] Positive integer edge weights with common denominators on matching prefixes.
   The Boolean marks a visit to the edited support. -/
structure Edge where
  inside : Bool
  p : Nat
  q : Nat

def weight (f : Edge → Nat) : List Edge → Nat
  | [] => 1
  | e :: es => f e * weight f es

def locked (es : List Edge) : Prop :=
  ∀ e ∈ es, e.inside = false → e.p = e.q ∧ 0 < e.p

theorem split_weight (f : Edge → Nat) (es : List Edge) :
    weight f es = weight f (es.filter Edge.inside) *
      weight f (es.filter (fun u => !u.inside)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [weight, ih]
    cases h : e.inside <;>
      simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, reduceCtorEq,
        ↓reduceIte, weight] <;> simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem outside (l : List Edge) (hl : locked l) :
    weight Edge.p (l.filter (fun u => !u.inside)) =
      weight Edge.q (l.filter (fun u => !u.inside)) ∧
    0 < weight Edge.p (l.filter (fun u => !u.inside)) := by
  induction l with
  | nil => exact ⟨rfl, by decide⟩
  | cons a l ih =>
    obtain ⟨eq, pos⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    cases ha : a.inside with
    | true => simpa [List.filter_cons, ha] using And.intro eq pos
    | false =>
      obtain ⟨eqA, posA⟩ := hl a List.mem_cons_self ha
      simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, weight]
      exact ⟨by rw [eqA, eq], Nat.mul_pos posA pos⟩

theorem trajectory_iff (es : List Edge) (h : locked es) :
    weight Edge.p es = weight Edge.q es ↔
    weight Edge.p (es.filter Edge.inside) = weight Edge.q (es.filter Edge.inside) := by
  obtain ⟨eq, pos⟩ := outside _ h
  rw [split_weight, split_weight Edge.q, ← eq]
  exact ⟨Nat.eq_of_mul_eq_mul_right pos, fun h' => congrArg (· * _) h'⟩

/-- [OBSTRUCTION] Same-prefix outside probabilities are unchanged. Marginal mixtures differ.
    First-step weights (2,2,4) vs (3,1,4). Second outside weights (3,1,2) over 4. -/
theorem prefix_mixture :
    2*3+2*1+4*2 = 16 ∧ 3*3+1*1+4*2 = 18 ∧ (16 : Nat) ≠ 18 := by decide

theorem cancellation_path :
    let es : List Edge := [⟨true,2,3⟩, ⟨true,3,2⟩, ⟨false,4,4⟩]
    weight Edge.p es = weight Edge.q es ∧ (2 : Nat) ≠ 3 := by decide

section ROC
variable {I : Type}

def mass (p : I → Nat) (a : I → Bool) : List I → Nat
  | [] => 0
  | i :: is => (if a i then p i else 0) + mass p a is

def excess (p q : I → Nat) (u v : Nat) : List I → Nat
  | [] => 0
  | i :: is => (v*p i - u*q i) + excess p q u v is

/-- [PROVED] Every nonnegative rational slope, including vertical and horizontal limits. -/
theorem roc_line (p q : I → Nat) (u v : Nat) (a : I → Bool) (is : List I) :
    v*mass p a is ≤ u*mass q a is + excess p q u v is := by
  induction is with
  | nil => simp [mass, excess]
  | cons i is ih =>
    cases h : a i <;> simp only [mass, excess, h, reduceCtorEq, ↓reduceIte,
      Nat.mul_add, Nat.mul_zero] <;> omega

theorem roc_attained (p q : I → Nat) (u v : Nat) (is : List I) :
    let a := fun i => decide (u*q i < v*p i)
    v*mass p a is = u*mass q a is + excess p q u v is := by
  intro a
  induction is with
  | nil => simp [mass, excess]
  | cons i is ih =>
    by_cases h : u*q i < v*p i
    · have e : a i = true := decide_eq_true h
      simp only [mass, excess, e, ↓reduceIte, Nat.mul_add]
      omega
    · have e : a i = false := decide_eq_false h
      simp only [mass, excess, e, reduceCtorEq, ↓reduceIte, Nat.mul_add, Nat.mul_zero]
      omega
end ROC

/-- [OBSTRUCTION] Local downward rounding can destroy fairness relative to a rounded parent. -/
theorem rounded_parent :
    (1+1 : Nat) ≤ 2*1 ∧ (0 : Nat) ≤ 1 ∧ ¬ (1+1 : Nat) ≤ 2*0 := by decide

/-- [PROVED] A common size-independent fixed overhead and two scaled wire costs. -/
theorem crossover (extra bandwidth oldWire newWire : Nat) (h : newWire ≤ oldWire) :
    extra * bandwidth + newWire < oldWire ↔ extra * bandwidth < oldWire - newWire := by
  omega

/-- [PROVED] Signed interaction in 1/10000 point units using the displayed decimals. -/
theorem interaction : (0 : Int) - (-2667) - 3333 = -666 := by decide

/-- [PROVED] Actual maximum profile. One bit on all seven shared rows frees 3136 bytes. -/
theorem packet :
    (1024 + 2*(1024+4) + 7*(1792+4) + 25*(258+4) + 25*(263+4) +
      14*(263+4+4) : Nat) = 32671 ∧ 7*3584/8 = 3136 ∧ 4*3584/8 < 2048 := by decide


#print axioms Action.debit_iff
#print axioms Action.fold_append
#print axioms Action.tree_lift
#print axioms Action.two_lifts
#print axioms Action.span
#print axioms fiber_on_image
#print axioms Gauge.restore
#print axioms Gauge.normalize_orbit
#print axioms Gauge.protected_iff
#print axioms Gauge.unique_scale
#print axioms enclosed
#print axioms box_sound
#print axioms realize
#print axioms attain
#print axioms box_minimal
#print axioms box_exact
#print axioms energy_sub
#print axioms deletion_breaks_block
#print axioms entrywise_not_spectral
#print axioms grid_iff
#print axioms safe_block
#print axioms split_weight
#print axioms outside
#print axioms trajectory_iff
#print axioms prefix_mixture
#print axioms cancellation_path
#print axioms roc_line
#print axioms roc_attained
#print axioms rounded_parent
#print axioms crossover
#print axioms interaction
#print axioms packet

end CrossProof
```
