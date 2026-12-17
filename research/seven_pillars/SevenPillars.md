# Jubilee AI v2.0 | Seven mathematical contracts for exact continual learning

**Architectural decision.** Make every serving observable a deterministic function of the current authorized data, immutable prior and declared exogenous inputs. Make every cached quantity either an exact representation of that function, a certified approximation with a decision-preserving bound, or disposable. Keep the evidence of what happened in a different, authenticated state. This distinction permits cross-skill *decisions* without freezing yesterday's competitors into today's survivor.

The crucible rates and hardware timings in the brief are input observations. No extrapolation of them is a theorem. This is a mathematical specification with Lean cores, finite CPU tests and a corrected Lean WAL model. It does not claim a deployed Python, CUDA, cryptographic or benchmark fix. The checkout already contains a v2 prototype. The existing own-route, support-split and MW-E5 results are inputs to this proposal.

## Governing theorem | factorization with exact deletion

Fix an installation, policy, immutable Class-W prior, numeric ABI, canonical serializer, external transcript and keyed random tape. Let $X(a)$ be the canonical finite map of survivors in audit state $a$. Include every lawful input needed for cold reproduction. For a deterministic observation $F$,

$$
(\forall a,b,\ X(a)=X(b)\Rightarrow F(a)=F(b))
\quad\Longleftrightarrow\quad
\exists!\ f:\operatorname{im}X\to Y,\quad F=f\circ X .
$$

**Proof.** Define $f(x)=F(a)$ at any preimage. Constancy makes the choice immaterial. Surjectivity onto the image forces uniqueness. Composition proves the reverse implication. For stochastic output apply this pathwise to a counter-based random tape indexed by semantic addresses. Equality in distribution alone does not give pathwise equality.

**Incremental corollary.** Store an immutable per-ID packet $p_i$ and a derived statistic $B(S)=\sum_{i\in S}\phi(p_i)$ in an abelian group. For finite sets $D,A$ of actual removals and fresh additions, use $B'=B-\sum_{D}\phi_i+\sum_A\phi_i$. Each surviving ID has coefficient one and every removed ID zero. The identity holds in every coordinate and under every reduction tree, given adequate intermediate widths. Nonlinear readout $g(S,B)$ is allowed. The group is an implementation of the quotient. It is neither required nor sufficient on its own. A stale winner cache still breaks factorization. An exact cold recomputation also satisfies the theorem.

**Four contracts must be distinguished.**

| Name | Equality | Consequence |
|---|---|---|
| Survivor locality | $p_i(S)=p_i(\{i\})$ | Unaffected packet bytes and own parameters |
| Local scores | $s_i(q,S)=s_i(q,\{i\})$ | No competitor-dependent score for the same survivor |
| Deletion equivalence | $\operatorname{serve}_{hot}(S\setminus D)=\operatorname{serve}_{cold}(S\setminus D)$ | Canonical serving bytes, decisions and replay agree |
| Retention | $R_i(S\cup A)\ge R_i(S)$ for a declared metric | Requires a separate capacity or admission condition |

The v3 counterexample `cross_skill_discrim_breaks_delsha_witness` compares $9/10$ to $1/2$ for one overlap-dependent threshold. It refutes retaining the stale threshold. The coupled decision mode below gives up local **scores** and preserves local **packets** and deletion equivalence. Under the current engine's strict own-route rule keep that mode separate. Never label a changed score as invariant. If `DelSHA` hashes the entire serving table, compare hot and cold on the **same** survivors. Hash equality alone is a computational proxy for bytes. No immutable public audit epoch, tombstone or audit digest is part of the byte comparison.

### Common cost model

$K=10{,}000$ enrolled, $k$ selected for a computation, $n$ reduction leaves, $T$ logical tokens, $d$ residual width, $h$ total KV width per layer, $L$ layers, $f$ MLP width, $V$ vocabulary, $r$ LoRA rank. Unless specified use BF16 storage, eight adapted upper layers, $r=8$, sequence length 4,096, one sequence, no padding or allocator overhead. These are **explicit example dimensions**, not measurements or promises about all model variants.

| Profile | $d$ | $h$ | $L$ | $f$ | $V$ | Nominal BF16 base at exactly named parameter count |
|---|---:|---:|---:|---:|---:|---:|
| 7B | 3,584 | 512 | 28 | 18,944 | 152,064 | 14,000,000,000 B |
| 70B | 8,192 | 1,024 | 80 | 28,672 | 128,256 | 140,000,000,000 B |

All counts below exclude explicitly unspecified index, alignment, replication, training and transport overheads. Big-O is worst case unless qualified. Exact counts are given for named layouts or algorithms. No theorem about latency or accuracy follows from parameter count alone.

---

## 1 | One ledger for retrieval and learned memory

### 1.1 Core theorem and admission functional

Use an owner-scoped immutable key $(installation,owner,skill,revision)$ with one authenticated binding to a payload. A write conflict has a deterministic quarantine outcome. Authorization and uniqueness must be checked over a consistent domain. Use a fresh revision for a new grant. Let $a=(E,C)$ be two grow-only sets of valid bindings and revoked keys. Join by componentwise union. Live records have a unique valid binding and key outside $C$. A signed parent-key revocation can cover all its revisions by explicit policy. Never overload a role string as an identity. Pin the same split, prior and compiler version for all replicas.

For a canonical assignment $z_i\in\{N,P,NP,\bot\}$, define

$$
\pi(a)=(\operatorname{Index}_0(X_N),\operatorname{Compile}_0(X_P)),\qquad
X_j=\{(i,p_i)\in X(a):j\in z_i\}.
$$

Here $\bot$ means refused. The target of the surjection is the **realizable subset** of the product. An arbitrary pair of tables may assign conflicting payloads to one ID. Serving excludes sticky history. Split derived documents, embeddings, token statistics, adapters, calibration, fused weights and derived contexts by provenance. Shared nonlinear training requires an exact sufficient statistic or deterministic retraining. BM25 document frequencies and mean length must be frozen or exactly updated. Deterministic postings, tie order and serialization exclude allocation history. An approximate graph with history-dependent links must be rebuilt or excluded from the canonical observation.

**Proof.** Removal of $D$ changes $C$ to $C\cup D$. Membership in the live set is equivalent to $i\in E,\ i\notin C,\ i\notin D$. This is precisely the cold input. Union is associative, commutative and idempotent. Canonical compilers give both hot/cold and all $K!$ input orders. If admission uses global capacity, optimize over the final set with canonical ties and recompute affected assignments after deletion. Greedy first-fit can violate the theorem. Keep immutable source packets available for any justified reassignment. Protected exact-delete data cannot be promoted into an irrevocable prior.

**Decision law.** Fix workload law, allowed observations for each action, loss in common units, prices $\lambda_b,\lambda_m$ for stored and live bytes, write cost $w$, expected revocation/rebuild liability $u$, read count $R$, per-read compute $c$ and task risk $\ell$. Minimize

$$
J(z)=w(z)+u(z)+\lambda_b B(z)+R\,\mathbb E[\ell(Y,\hat Y_z)+c(z,Q)+\lambda_m M(z,Q)]
$$

over assignments satisfying access control, context, fit, deletion, safety and retention constraints. Infeasible means $+\infty$. On a finite declared action set this is Bayes-optimal by definition of conditional risk and pointwise minimization. Sound bounds can prune a dominated action only if its lower bound exceeds another's upper bound. For independent skills with additive costs set $F=w+u+\lambda_b B$, $U=\mathbb E[\ell+c+\lambda_m M]$. Choose P iff $R(U_N-U_P)>F_P-F_N$, breaking ties to N. Shared context, interference and choice of fusion make this a joint optimization in general. An unrestricted search takes up to $4^K$ evaluations. Even two actions with a global byte budget encode 0–1 knapsack. Independent binary comparisons take $K$ comparisons after cost estimation.

### 1.2 Sharp limits and escape routes

**S1, cue starvation.** Let the *required index* $J$ be uniform on $m$ rules and a query-only retriever choose a list of size $b<m$. Assume a miss prevents success, or charge the separate miss-guess risk. The exact oracle hit rate is $\mathbb E_Q\sum_{j\in\mathrm{top}_b}P(J=j\mid Q)$. Exchange a lower posterior element for a higher one to prove optimality. For success $s$, conditioning on hit/miss gives

$$
I(J;Q)\ge \log m-h_2(s)-s\log b-(1-s)\log(m-b).
$$

Entropy on each side is at most log cardinality. Equality is attained by a uniform list and conditional uniform mass $s$ inside and $1-s$ outside, for $s\ge b/m$. At independence the answer is $b/m$. A constant universal rule has zero information and $100\%$ retrieval. Two independent hidden targets invisible to *both* systems defeat both. A learned system needs some additional permitted signal or a shared computation applicable without identifying $J$. Scalar $I$ alone cannot choose a tier.

**S2, privilege.** If two policy states require opposite actions and the textual observation is identical, a text-only function must fail on one, with equal-prior error at least $1/2$. A protected reference monitor can read the policy bit and enforce it after either tier. Fused weights alone supply no access-control proof.

**S3, context.** Let $u=K_{\rm active}L_{\rm rule}$ extra uncached tokens and $t$ original tokens. A causal full-attention prefill has $t(t+1)/2$ allowed pairs. KV ratio $(t+u)/t$, attention-pair ratio $(t+u)(t+u+1)/(t(t+1))$, decode KV traffic ratio approximately $(t+u)/t$ at the next step. For one MAC counted as two FLOPs, QK and AV add $2Ld\,u(2t+u+1)$ FLOPs excluding softmax. Extra KV is $4Lhu$ bytes. Each additional token costs 57,344 or 327,680 bytes. With 50 rules of length 32 the additions are 91,750,400 or 524,288,000 bytes. A 57.5-fold KV ratio implies less than $57.5^2$ times these prefill pairs, so 31,654-fold requires a different denominator or workload. Fusion removes extra context only if effective matrices are ready for reuse. Charge all merges, switches and extra projections.

**S4, hidden computation.** If $Y$ is parity of $m$ independent fair bits and a single nonadaptive retrieval sees $b<m$ of them selected independently of values, a missing fair bit leaves $Y$ uniform. Error $1/2$ is sharp. A stored parity, full coverage, a procedure computing it or a sufficiently informed model escapes. There is no generic separation from a RAG store allowed to precompute the same answer.

**S5, noise.** For uniform binary truth with conditionally independent reports flipped at rate $\epsilon<1/2$, majority of $j$ reports minimizes error by likelihood ratio. Its exact risk is $\Pr[\mathrm{Bin}(j,\epsilon)>j/2]+\frac12\Pr[=j/2]$, bounded by $\exp[-2j(1/2-\epsilon)^2]$. Use $j=b$ or $N$ in $J$. A retrieval record holding exact signed counts ties the sufficient-statistic learner. Label dependence or adversarial selection invalidates the formula. The reported 17.20 points are benchmark-specific.

### 1.3 Lean and scale

`Seven.hybrid_hot_cold` takes arbitrary functions of the live predicate and proves product equality by functional extensionality. `join_assoc`, `join_comm`, `join_idem`, `sticky`, `total_perm` and `subtract_subset` supply the merge and incremental laws. Full signatures and proofs are in `SevenPillars.lean`. The entropy and workload proofs above are mathematical.

Storage $B_N=\sum_i(\lvert doc_i\rvert+\lvert post_i\rvert+\lvert vector_i\rvert+\lvert meta_i\rvert)$, plus shared vocabulary and structures. At the reported rounded rates 10,000 facts correspond to about 2,400–20,800 KiB versus 7,540,000 KiB at 754 KiB each. These are different packet types from Section 3. Index work for a bag of $m$ tokens is $O(m)$ with expected constant-time counters, plus posting updates. Query scans $\sum_{w\in Q}df(w)$ postings plus ranking, worst case $O(K|Q|+K\log b)$ with a size-$b$ heap. Canonical table sorting is $O(K\log K)$ comparisons or a fixed-key radix pass. A physical rewrite of all survivors on each deletion has linear output cost.

### 1.4 Crucible verification | C01

- [x] Easy one-hop facts can select N at the exact measured crossover. Recall and accuracy remain distinct.
- [x] S1 and S4 have explicit observation lower bounds. S2 uses an independent privileged decision.
- [x] S3 charges prefix work and fusion. S5 charges effective sample size and admits exact retrieval summaries.
- [x] One excision removes all derived occurrences in both tiers by the membership identity. A surviving untracked embedding or training contribution is a failed premise.


## 2 | Router v4, immutable evidence and a reversible discriminant

### 2.1 Whiten first, then specify curvature

Use a frozen, positive-definite $W$ and fixed mean $\mu_W$ on adapter-off features. Let $z=W^{-1/2}(x-\mu_W)$. Fit PPCA to each own training split with center $m_i$, orthonormal frame $U_i$, and covariance $C_i=U_i\operatorname{diag}(v_j)U_i^T+v_\perp(I-U_iU_i^T)$, with $\epsilon\le v_j,v_\perp\le 1-\eta<1$. For the Gaussian LLR against $N(0,I)$,

$$
g_i(z)=\tfrac12\|z\|^2-\tfrac12(z-m_i)^TC_i^{-1}(z-m_i)-\tfrac12\log|C_i|,
\quad \nabla^2g_i=I-C_i^{-1}\preceq-\eta I/(1-\eta).
$$

Equality occurs at a capped eigenvalue. Strict global negative curvature holds iff every $v<1$. In original coordinates the constraint is $\Sigma_i\preceq(1-\eta)W$, **not** a bound by the smallest variance of $W$ in every direction. For $W=\operatorname{diag}(1,1/d)$ a first-direction variance $1/2$ needs no reduction for $\eta\le1/2$. A generalized eigenvalue above the cap really must change for this Gaussian model. Project each eigenvalue onto the interval to minimize squared spectral-coordinate error. For unrestricted symmetric matrices the same result follows by diagonalizing the target, observing that feasible diagonal entries remain in the interval and dropping off-diagonals reduces Frobenius loss. No guarantee of zero clipping for arbitrary data is possible.

A lossless alternative for the fitted positive covariance $D$ is to keep $D$ and score $-\frac12\|z-m\|_{D^{-1}}^2+\frac\beta2\|z\|^2$ with $0\le\beta<1/\lambda_{\max}(D)$. This changes the background comparison. A Student-t likelihood ratio need not be concave at infinity. Neither a rank transform nor a final multiclass decision inherits strict concavity. An indefinite interaction term needs its own Hessian bound.

### 2.2 One statistical gate with calibrated tails

Set a single own nonconformity $A_i$ before calibration. One choice is the maximum of fixed increasing transforms of $-g_i$, normalized orthogonal residual, in-frame angular error and payload mismatch. Freeze representation, template parsing, null reference and transformations on separate data. Omit singular angles or assign a predeclared failure score. Do not discard tokens by mutable document frequency. For a proved nuisance transformation group use a canonical orbit representative only if the intended label and permissions are constant on each orbit. Two differently labelled inputs collapsed by stripping can never be separated afterward.

With $m$ exchangeable in-class calibration examples use

$$
p_i(q)={1+\#\{j:A_i(q_j)\ge A_i(q)\}\over m+1}.
$$

Reject for $p_i\le\alpha$. Conditional on fixed training and exchangeability, the rank among $m+1$ scores is uniform after random tie-breaking, conservative with the displayed ties. Rejection probability is at most $\lfloor(m+1)\alpha\rfloor/(m+1)$. This is invariant to a strictly increasing transform shared by that class's calibration and test examples, including a constant log-determinant bonus. A covariance rescaling that changes within-class ordering need not cancel. If using multiple separate rejection tests use $\sum_j\alpha_j\le\alpha$. Twelve uncorrected tests can have disjoint failure events. Statistical calibration never weakens a mandatory policy veto.

With $m=6$ the minimum p-value is $1/7$. At 5% the deterministic gate rejects **nothing**. Empirical-min rejection alone has probability $1/7$ for continuous scores. Use at least 19 examples to resolve 5%, independent randomized ranks $(\#>+U(\#=+1))/(m+1)$ for exact size under exchangeability, or make an explicit model assumption. For independent normal scalar observations of unknown mean and variance, $(Y_{new}-\bar Y)/(s\sqrt{1+1/m})\sim t_{m-1}$ by independent normal and scaled chi-square variables. This is not a multivariate PPCA guarantee at six samples.

To control false admission, separately rank the **final** maximum acceptance strength against held-out exchangeable null queries with the same frozen bank and selection procedure. The upper-tail null rank gives a level-$\delta$ global test. Recalibrate after bank change using a protected independent split or use fixed summable per-ID budgets. If both tests are required, one cannot infer final recall from the in-class bound alone. To cover true-label exclusion by the entire system calibrate a score including every statistical stage and use set prediction. A singleton winner may still be wrong. For adaptive queries or repeatedly reused validation sets the exchangeability assumption needs a separate argument. Explicit null mimicry identical to the target is indistinguishable.

### 2.3 Real discriminative separation with exact removal

Let integer features $x$ use a fixed lattice with declared bias term if wanted. Per class retain $\Phi_i=(\sum xx^T,\sum x,n_i)=(G_i,b_i,n_i)$ on its own training records. Let $A=\lambda I+\sum G_i$ with $\lambda>0$. At query solve $Av=x$ once and compare $b_i^Tv$. This is the normal equation for multiclass squared loss with one-hot labels and ridge. Class weights, if any, are fixed, rational and included in each packet. A discriminative score can be combined with own gates using an exact tie rule and certified thresholds. Adding its linear form to $g_i$ leaves curvature unchanged. To remove a determinant bonus use the rank gate and a separate ridge winner, never a raw determinant-biased secondary sort.

One class trained on $(2,0)$ and the other on $(0,1)$ with $\lambda=1$ gives raw scores $2,1$ at $(1,1)$ but discriminants $2/5,1/2$. On a test point of class 2 this fixes an error. In fact all $x_1>0$ with $4x_1/5<x_2<2x_1$ reverse. An assignment of class 1 there makes performance worse. For genuine sibling-aware pairwise changes with both labels retained, adding a third example $(0,2)$ changes $A$ from $\operatorname{diag}(5,2)$ to $\operatorname{diag}(5,6)$, reversing the ordering again. Subtraction recovers the original exactly. A softmax denominator applied to fixed scores could never do this.

Compute $G,b$ with exact integers and subtract only actual members. All nonlinear results are epoch-derived, including inverse, calibration, codebooks and cached winners. Recompute them canonically or maintain a proved equivalent exact representation. The quadratic form is not the sum of separately inverted matrices. For strict score locality use a frozen inverse metric and own gates, with the corresponding reduced expressive power.

### 2.4 The sharp remaining impossibility

For survivor acceptance probability $a(x)\in[0,1]$, layer-cake integration gives $|E_P a-E_Q a|\le\mathrm{TV}(P,Q)$. If survivor recall under $Q$ is at least $1-\alpha$, orphan capture under $P$ is at least

$$
[1-\alpha-\mathrm{TV}(P,Q)]_+ .
$$

For $v\le1-\alpha$ use two atoms with $Q(A)=1-\alpha$, $P(A)=1-\alpha-v$. For larger $v$ use disjoint residual atoms with $P(A)=0$, shared outside mass $1-v$ and total TV $v$. This proves worst-case sharpness. For **fixed** laws the optimum is the lower ROC boundary $\inf_{0\le a\le1,\ E_Qa\ge1-\alpha}E_Pa$. Accept highest $dQ/dP$ first, including singular $Q$ mass for free, randomizing at the boundary. Moving accepted mass from a smaller to larger ratio at fixed $P$ cost proves this by exchange, or integrate $(a^*-a)(q-cp)\ge0$. Cosine correlation 0.90 alone implies no TV value.

With $m$ indistinguishable live siblings and exclusive output, $\sum_i\mathrm{recall}_i\le1$. Equal randomization reaches $1/m$ each. No architecture simultaneously guarantees prior singleton recall, new recall and zero orphan capture on such inputs. The optimal remedy for a given loss is the Bayes action minimizing posterior cost, including abstention or clarification. To meet incompatible targets, add authenticated side information, for example owner-bound capabilities verified against the **live** table, allow set-valued output, or refuse the conflicting enrollment. For finite protected probes enforce exact winner constraints on the proposed bank. If each old margin exceeds the worst change of its pairwise differences and every new challenger, its sign persists. Generalization needs coverage, e.g. an $\epsilon$-net and margin greater than the difference's Lipschitz constant times $\epsilon$. An admission test enforced only along one enrollment order can break order invariance. Require a hereditary feasible family or reoptimize canonically with explicit priorities.

### 2.5 Retrieval, digest, Lean and scale

Scan all centered dimensions by signed INT8 GEMM with exact integer accumulators. For zero-points already subtracted in $[-127,127]$, $d\,127^2\le132,128,768$ at $d=8192$, fitting signed 32-bit sums. Widen before squares and score rescaling. Full scan is exact for the declared lattice. For original features and reconstructions $\hat x,\hat y$ with error norms $\delta_x,\delta_y$ the dot error is at most $\|\hat x\|\delta_y+\|\hat y\|\delta_x+\delta_x\delta_y$ by expansion. Propagate through the score, rescore every ambiguous interval exactly, and tie-break by ID. Top-k pruning requires the best excluded upper bound below the kth proven lower bound, including all fallback lanes. Centering does not prove load balance. A full scan removes the one-bucket failure mechanism with a linear worst case.

An unordered digest $D=\sum H_{\rm group}(domain,id,packet)$ in a fixed-size cryptographic group permits one addition or inverse after hashing a changed row. Enforce unique membership on the ledger, domain separation and canonical bytes. Collision resistance needs an explicit multiset-hash assumption. XOR can cancel repeated entries and no finite digest is injective on unbounded inputs. A balanced Merkle replacement touches $\Theta(\log K)$ ancestors, 14 for a padded binary tree at 10,000. Constant group work after hashing a fixed-size row is **not** a constant-time Merkle inclusion proof. Hash only canonical live packets and specify deterministic derived reconstruction. A digest of all changed derived scores would have to read them.

For 17 signed-byte vectors per slot (one mean, 16 directions), 8 bytes of coefficient/scale per vector and 16 metadata bytes, the scan table costs $K(17d+152)$ bytes. It takes $17Kd$ MACs plus scoring. A separate common residual dot is $d$ MACs. Dense whitening costs $d^2$ MACs and $d^2$ coefficients, diagonal costs $d$. Full-scan dot storage can be tiled. Six calibration scores add $6K$ words.

| Cost at 10,000 | 7B | 70B |
|---|---:|---:|
| Scan table bytes | 610,800,000 | 1,394,160,000 |
| Scan MACs/query | 609,280,000 | 1,392,640,000 |
| One full signed 64-bit Gram, bytes if bounded | 102,760,448 | 536,870,912 |

Retaining each dense Gram costs $K$ times the last row. Keep source rows or exact low-rank factors when smaller. Training/removal of $m_i$ rows costs $O(m_i d^2)$ scalar operations, dense refactorization $O(d^3)$ and inference $O(d^2+Kd)$. Rank-$m_i$ Woodbury updates need $O(d^2m_i+dm_i^2+m_i^3)$ field operations. Exact integer and rational costs depend on bit length (Section 4). A frozen lower-dimensional discriminative feature space replaces $d$ only in those terms, with no universal preservation of separation.

`SevenReal.curvature` and `strict_gain` prove the scalar Jensen identity and strict inequality. Sum in an orthonormal eigenbasis with at least one differing coordinate. `Seven.rebuild_any` proves arbitrary nonlinear readout after exact subtraction. `SevenReal.tv_orphan` and `Seven.exclusive_identical` prove the event and two-label boundaries. `SevenReal.ridge_winner_changes` checks the rational reversal.

### 2.6 Crucible verification | C02, C05

| Failure | What the proof establishes | Remaining test |
|---|---|---|
| 79.5× crush, 16/16 directions | Relative covariance cap, no global minimum-eigenvalue multiplier | Inspect generalized eigenvalues |
| 34.2% orthogonal and 76.39% angular OOD | Separate residual and angle enter joint score, final null test controls matched law | Validate shifted and adversarial laws |
| −13.06 pp tight-class bonus | Within-class rank cancels additive constants, ridge ranking omits them | Class imbalance and prior error remain |
| −31.36 pp early cohort | Exact margin gate on declared protected set, impossibility for identical labels | Report cohort BWT and refused enrollments |
| 0/600 paraphrases, 12 tests, six samples | Joint rank proof, exact granularity, orbit condition | Validate nuisance invariance on held-out templates |
| 87.5% mimicry, 82.5% short payloads, 94.67% orphans | ROC limit and extra authenticated signal when required | No text-only guarantee beyond TV |
| 70% cone bucket, ineffective 64-D filter | Deterministic full scan or certified refinement | Throughput needs measurement |


## 3 | Composition as a sum of signed directions

### 3.1 The five axioms and a construction

Fix the space before making a claim. Use flattened edits $v_i$ in a common exact lattice with Frobenius inner product, or outputs at one fixed hidden state. Orthogonality of low-rank factors does not imply orthogonality of their realized outputs. Axioms are permutation invariance, hot deletion equality, $C(S\cup\{v\})=C(S)+v$ when $v$ is orthogonal to every other edit, no reduction of a previous maximum for agreeing edits, and hereditary representability. The strongest useful agreement condition is $\langle v_i,v_j\rangle\ge0$ for every pair. It includes unequal collinear allies. The claim concerns the pre-rounding edit, with exact storage. A low-precision cast can erase an arbitrarily small orthogonal component.

**Universal choice.** $C(S)=\sum_{i\in S}v_i$ guarded per coordinate by $\sum_i|v_{ij}|\le M_j$. The group theorem proves the first two axioms. Orthogonal addition preserves both the vector identity and $\langle v,C\rangle=\|v\|^2$. For each agreeing addition $v$, $\|C+v\|^2=\|C\|^2+2\langle C,v\rangle+\|v\|^2\ge\|C\|^2$ and every old directional response is nondecreasing. A subset reduces every absolute budget. This proves all five. If each constituent need only agree with the current sum, norm monotonicity still holds, individual responses may fall. The axioms do not imply improvement over addition on a downstream task.

**Saturating alternative.** Group nonzero rational vectors into unoriented primitive integer lines $u$, using the gcd after common scaling and a positive first nonzero coordinate. Write $v_i=a_i u$. Maintain multisets for each sign and output

$$
C_{\rm line}=\sum_u u\big(\max(\{a_i:a_i>0\}\cup\{0\})-\max(\{-a_i:a_i<0\}\cup\{0\})\big).
$$

Only new maxima move a line. A new orthogonal nonzero skill creates a distinct line. On a pairwise agreeing family every occupied line has only one orientation and each incremental change is a nonnegative multiple of the added vector. The same inner-product proof applies. The coefficient magnitude is bounded by the sum of magnitudes on its line, hence the same budget works. For $10+7(2.5)$, addition gives 27.5 and line saturation gives 10. A bare maximum lacks an inverse. Retain multiplicities or rebuild on deletion. If absolute output must dominate each positive ally even **in the presence of hostile opposite edits**, any odd, anonymous rule fails on $\{v,-v\}$, since sign reversal fixes that multiset and forces zero. For mixed conflicts specify a priority, veto or separate lanes.

### 3.2 Which other constructions fail

| Operator on a canonical live set | Permutations / hot=cold | Arbitrary orthogonal isolation | Agreement | Subset guard |
|---|---|---|---|---|
| Exact sum | yes / yes | yes | pairwise nonnegative | yes |
| Signed envelope per primitive line | yes / yes with bags | yes | pairwise nonnegative | yes |
| Ridge fit $U(G+\lambda I)^{-1}a$ | yes / yes with recomputation | no in general | no | needs separate solve bounds |
| Coordinate energy clip after fixed orthogonal transform | yes / yes with $(Z,E)$ | no | aligned rays yes | widen squares |
| Coordinate signed envelope | yes / yes with bags | no | aligned rays yes | yes for stored coordinates |

Here $U$ has unit direction columns, $G=U^TU$, $a$ lists desired responses. For orthonormal columns, ridge attenuates each by $1/(1+\lambda)$. For $k$ identical columns it outputs the common direction times $\sum a_i/(k+\lambda)$. Even the pseudoinverse at $\lambda=0$ averages and gives $27.5/8$. An **orthogonal projector on the sum** $UG^+U^T\sum v_i$ instead equals the sum identically. For independent, nearly parallel unit columns with distinct targets, solving $U^Tz=a$ can force $\|z\|\ge|a_i-a_j|/\|u_i-u_j\|$, unbounded under any input magnitude cap. Woodbury is an identity for solving a specified problem. It does not choose the problem.

For $(1,1),(1,-1)$ the desired sum is $(2,0)$. Energy clipping $\operatorname{sgn}Z_j\sqrt{\min(Z_j^2,E_j)}$ with $Z_j=\sum v_{ij}$ and $E_j=\sum v_{ij}^2$ gives $(\sqrt2,0)$, coordinate envelope $(1,0)$. Pull the example back by the inverse of any fixed orthogonal basis. An unnormalized dyadic Hadamard transform also admits a rescaled integer witness. The energy readout is often irrational and needs integer-square-root rounding for deterministic output. A scalar block rule acting on two nonzero orthogonal edits must use factor one to preserve each. No mandatory global cap $B$ can simultaneously preserve $k$ orthogonal norm-$a$ edits if $a\sqrt{k}>B$. This lower bound is attained by the sum. Admit only certified compatible subsets, use separate contexts or relax fidelity.

**Tight overflow guard.** For coordinate values $z_i$, define $P=\sum(z_i)_+$, $N=\sum(-z_i)_+$. All subset sums lie in $[-N,P]$ with both endpoints attained. Thus $P\le2^{w-1}-1,\ N\le2^{w-1}$ is necessary and sufficient for signed $w$-bit sums under arbitrary subsets and orders. `symL1Ok` with $P+N\le2^{w-1}-1$ is simpler and stronger. Compute admission in wider arithmetic. Apply the bound also to intermediates, energy, transform butterflies, scale shifts, products and negation of the minimum integer. With $\sum|z_i|\le M$, $E,Z^2\le M^2$. The bank $[6,6,-6]$ passes a net limit 10 and fails after removal. Neither hereditary guard admits it. At $Q=16$, value 50 maps to 3,276,800. No $2^{20}$ coordinate cutoff follows from int64. With 10,000 such magnitudes the absolute sum is 32,768,000,000 and its square needs wider arithmetic. A vector norm alone does not specify a coordinate.

### 3.3 Plasticity, quantization and safety

For fixed input $X$, $QK^T$ changes by $\Delta QK^T+Q\Delta K^T+\Delta Q\Delta K^T$. The last term can grow quadratically with aligned tasks. Freeze Q and K at that site. With fixed attention $A$, $A(V+\Delta V)(O+\Delta O)$ still contains $A\Delta V\Delta O$. To get **exact linearity**, adapt one factor on a path, or sum parallel branches $A\Delta V_iO+AV\Delta O_i$ from a frozen reference. For a frozen MLP activation $H$, $H\Delta W_{\rm down}$ is linear. An earlier edit changing $X$ or $H$ prevents global superposition. A fused V and O pair simultaneously updated removes the direct QK product only. Use a final head for an independent affine proof. No site alone guarantees memorization at a 25-nat margin.

Balance LoRA factor gauges before quantization. Partition each factor into groups of $g=64$ or 128. For peak $a>0$ choose the smallest representable scale $s=2^e(1+j/4)$, $j=0,1,2,3$, with $127s\ge a$. Here two bits specify the **fraction of a scale**, weights remain signed INT8. Encode zero groups canonically. Reject exponent overflow or promote. RNE gives $q=\mathrm{RNE}(w/s)$, $|sq-w|\le s/2$, $s<1.25a/127$ except at a clamped minimum scale (handle that case with actual $s$). Only $|w|\le s/2$ can vanish. Truncation widens that zone to $|w|<s$. Error norm squared is at most $\sum_g |g|s_g^2/4$. For two factors the product error is bounded by $\|B\|\|\delta A\|+\|\delta B\|\|A\|+\|\delta B\|\|\delta A\|$ in compatible submultiplicative norms. Recheck the final spectral budget. No uniform group guarantees nonzero retention at unbounded dynamic range. Store outliers separately on finer groups or require an explicit bulk-error/zero-count certificate. With per-entry exponents and supported range, every nonzero can be retained. Align dyadic products exactly before one rounding. Unmerge by subtracting the exact shadow, never subtract a rounded BF16 merge from itself.

At decode step $t$, let $N_t(v)$ count active independent vetoes on candidate $v$ computed on the complete certified prefix. Perform the final selection or sampling **only** on $\{v:N_t(v)=0\}$ after every logit processor. Empty set terminates out of band. Induction on $t\le T_{\max}$ proves every emitted transition allowed. A finite logit penalty cannot guarantee this under unbounded logits or positive-temperature full-support sampling. A semantic safety guarantee needs a sound prefix automaton or certified external check. Multi-token decoding, speculative branches and resumed hops must obey the same predicate.

### 3.4 Lean and scale

`orthogonal_unchanged`, `consensus` and `all_subsets_safe` in `Seven` use arbitrary directional functionals and sublist induction. `SevenReal.orthogonal` and `agree` provide the Hilbert identities. `Seven.veto_priority` is the one-step counted exclusion. The interval comparisons and primitive-line construction are paper proofs.

For $m=kr$ independent low-rank columns, forming a dense Gram costs $dm(m+1)/2$ scalar dot MACs, a classical solve $O(m^3)$ field operations, storage $dm+m^2$ field elements plus workspace. At $k=10{,}000,r=8$, $m=80{,}000>d$, unregularized inversion is singular and a full 8-byte Gram alone costs 51.2 GB. Use the $d$-dimensional dual for ridge. For vectors of length $D$, additive readout takes $(k-1)D$ additions, $D$ accumulators plus budgets. A length-$D$ power-of-two FWHT uses $D\log_2D$ additions/subtractions per transform. A primitive-line tree with $l$ lines needs $O(lD+k)$ integer words plus keys and indices, $O(D)$ gcd operations per new direction and $O(\log k)$ coefficient updates once located. Exact line grouping can destroy low-rank efficiency for dense updates.

For $a=8$ upper layers and V, O, down factors, $n_A=ar[(d+h)+2d+(f+d)]$. For groups dividing each factor length, INT8 plus 2 bytes per group gives $K n_A(1+2/g)$ bytes. A merged BF16 matrix set costs $2ad(h+d+f)$ bytes if all three sites are used. This three-site sizing is a capacity example, not the stricter parallel-branch identity above.

| $g=64$ | 7B | 70B |
|---|---:|---:|
| Scalars per skill | 2,162,688 | 3,997,696 |
| 10,000 factor packets, bytes | 22,302,720,000 | 41,226,240,000 |
| One dense BF16 merge, bytes | 1,321,205,760 | 4,966,055,936 |

Dense fusion costs $kar\,d(h+d+f)$ MACs plus accumulation and rounding, temporary exact widths depend on exponent range. Unfused factors cost $kn_A$ MACs per token at these sites. All subsets cannot be premerged economically. A cache of $b$ distinct full merges pays $b$ times the dense row.

### 3.5 Crucible verification | C01, C03, C08

- [x] The −84% orthogonal loss and shrinking 10-unit ally contradict the vector identities for the two admissible operators. They remain possible after nonlinear readout.
- [x] Frozen local QK removes the specific bilinear term. The V/O cross term, upper-layer starvation and confidence margins have separate conditions.
- [x] Group RNE bounds bulk loss, exception storage handles remaining outliers. No universal claim of zero quantization loss.
- [x] Dynamic checked width replaces the arbitrary $2^{20}$ cap. Subset bounds cover negative deletions in both residual and energy banks.
- [x] Last-operation exclusion proves token veto dominance at every step subject to the stated policy oracle.


## 4 | Affine Lemma C++ and reversible sleep

### 4.1 Exact support, rounding and the price of flipping a winner

At a fixed decoded prefix let $h=D_g y+b$ with $D_g=\operatorname{diag}(g)$, $Py=y$, $\|y\|\le R$. For ideal RMSNorm use $P=I,b=0$ and $R=\sqrt d$. For LayerNorm use $P=I-\mathbf1\mathbf1^T/d$ and $R=\sqrt d$ under population variance. Normalization epsilon can make the sphere a limiting supremum. Handle deviations of actual computation below.

For the edit $\delta_i=w_i^Th+c_i$ set $w'_i=w_i-\bar w$ and $c'_i=c_i-\bar c$, where bars are common row averages. Write $u_{ij}=PD_g(w'_i-w'_j)$ and $a_{ij}=(w'_i-w'_j)^Tb+c'_i-c'_j$. Then

$$
B_*=\sup_y\operatorname{osc}(\delta(y))
=\max_{i<j}\{|a_{ij}|+R\|u_{ij}\|_2\}.
$$

Equality is for the entire subspace ball. On any reachable subset this is an upper bound. For one pair apply Cauchy–Schwarz and attain the sign of $a_{ij}$ with $y=\pm Ru_{ij}/\|u_{ij}\|$ for nonzero $u_{ij}$. Zero vector is immediate. Interchange a finite maximum and supremum. Common centering cancels algebraically. The projection applies **after** the gain. LayerNorm with $w_i-w_j=\mathbf1$, $g=\mathbf1$, $b=\mathbf1$, no bias edit gives support $d$ when a bias-free computation gives zero. This proves the missing term can have unbounded relative effect.

A cheaper bound is $2\max_i(|(w'_i)^Tb+c'_i|+R\|PD_gw'_i\|)$, or the sum of the largest two such radii. The mean is convenient, not necessarily the minimum-radius center. For sparse edits include one exact zero row for all unedited logits **before** any centering. If the serving code actually changes every row due to rounding, account for those differences too.

**Floating-point refinement.** Specify the actual program. Let $\tilde h=h+e$ with a proved $\|e\|\le\rho$ and each realized row obey

$$
|\widehat\delta_i-(w_i^T\tilde h+c_i)|\le
\gamma_{m_i}(\|w_i\|(\|D_g\|R+\|b\|+\rho)+|c_i|)+\tau_i=E_i.
$$

Here $m_i$ bounds the rounding depth on a path, $\gamma_m=mu/(1-mu)$ for unit roundoff $u$, $mu<1$, no overflow, with separately proved absolute allowance $\tau_i$ for underflow, input casts, other reductions and additions. For normal RNE multiply-add paths expand each contribution's product of at most $m_i$ factors $(1+\epsilon)$ with $|\epsilon|\le u$. Its deviation is at most $(1+u)^{m_i}-1\le\gamma_{m_i}$. Sum absolute products then apply Cauchy–Schwarz. Alternatively enclose every primitive by outward intervals using the actual reduction graph and subnormal mode. Do not apply a binary64 budget to TF32, BF16, FTZ or unknown tensor-core behavior.

$$
\widehat B\le\max_{i<j}\{|a_{ij}|+R\|u_{ij}\|+\rho\|w_i-w_j\|+E_i+E_j\}.
$$

Use the shared-error difference term only if the **same** $\tilde h$ feeds both. Otherwise budget each independently. If evaluation computes baseline and adapted full logits independently, use the sum of baseline and adapted row budgets for each $i$, including final logit addition. If the hidden state changes through upstream adapters, bound the extra base-head term or recompute the certificate. Centering after an inexact raw GEMM does not remove the raw-row errors. A shared huge common mode can make the ideal pair tiny while both rounding budgets are large. Only the rows that the kernel actually multiplies determine $E_i$.

**Error-free certificate algorithm.**

1. Parse finite binary inputs as exact signed dyadics. Compute each effective row entry and row difference independently by aligned integer product sums. For $BA$, accumulate $\sum_k B_{ik}A_{kj}$ exactly **per entry**. Opposite entries $(1,-1)$ have signed total zero and norm $\sqrt2$. A global residual is no error certificate.
2. Compute $a_{ij}$ and the squared norm of the projected difference directly. With $v=D_g(w_i-w_j)$ the LayerNorm squared norm is $\sum v_k^2-(\sum v_k)^2/d$ in rationals. Avoid cancellation by exact arithmetic or directed intervals at each operation. Gram subtraction is legal only with a lower bound on the subtracted cross term, including its factor two. No $10^{-4}$ switch is sound. Maximize **upper endpoints over all pairs**, never check only an approximate maximizing pair.
3. Compare $\sqrt{s}$ to a nonnegative rational bound by squaring, or enclose it by integer square root after clearing denominators. Upward round the sum of all terms. To test $A+\sqrt B\le C$ require $C\ge A$ and $B\le(C-A)^2$. Unresolved intervals refine or refuse. Add model error before checking the cap. `nextafter` on a final nominal value cannot repair an unbounded earlier cancellation.

**Transfer to probabilities.** For actual finite logit perturbation of range $B$, the log partition increment lies between its extrema by bounding every exponential. Thus any target CE changes by at most $B$. The second derivative of $\log\mathbb E_p e^{t\delta}$ is the tilted variance, at most $B^2/4$ by the midpoint-square bound. Integrating with weight $1-t$ gives $\mathrm{KL}(p\|p')\le B^2/8$, and reversing gives the same bound. The constant is locally sharp for equal mass at two endpoints. If needed the sharp finite-$B$ KL envelope is $\log((e^B-1)/B)-1+B/(e^B-1)$ for $B>0$ and zero at zero. Shift to $[0,B]$, upper-bound the exponential by its chord and maximize $\log(1+m(e^B-1)/B)-m$ in the mean $m$. A two-point law attains it.

For a wrong winner $b$ and target $g$ at gap $\Delta$, flip to a tie requires $\delta_g-\delta_b\ge\Delta$. Strict win requires $>\Delta$ against that winner and all competitors. Minimum unrestricted oscillation to tie the best is exactly $\Delta$ by raising the target alone. With an infinity budget $\|\delta\|_\infty\le c$, the threshold is $2c\ge\Delta$ by opposite endpoint shifts. A fixed $B<10$ cannot repair a 10–25 nat gap. Under a restricted head family, solve the pairwise margin inequalities with the budget, or refuse. A privileged scoped head, an external structured answer or a new support constraint changes the contract. Conditional outside probabilities can stay unchanged by support-only edits, while outside **unconditional** CE changes by $\log(Z'/Z)$. Holding the original mass $p(S)$ fixed while raising a target above every unchanged outside competitor is possible with finite internal logits when $p(S)>\max_{i\notin S}p_i$ (for strict win). Concentrate the mass at the target. Equality permits only a limiting tie unless the support is a singleton. No support trick removes the original global oscillation bound.

### 4.2 Adaptive rational transfer with an explicit risk comparator

Let $G\succ0$ be the identifiable own Gram, $r=X^Ty$, $u=G^{-1}r$ the no-transfer fit, $w=\theta_W$ an immutable prior. A frozen baseline regularizer can be incorporated into $G$ with the comparator declared accordingly. Exclude any record without permission for consolidation. Fix the metric for cosine, for example Euclidean. Let $h=w-u$, $D=h^TGh$, $p=\dim u$. Under the working model $u|\theta\sim N(\theta,\sigma^2G^{-1})$, $\theta|w\sim N(w,\tau^2G^{-1})$, the marginal log likelihood up to constants is $-p\log v/2-D/(2v)$ for $v=\sigma^2+\tau^2$. Differentiation gives $\hat v=\max(\sigma^2,D/p)$ and posterior mean $u+t_0h$ with $t_0=\sigma^2/\hat v$ when $\hat v>0$. For a zero-noise or identical-fit degeneracy choose $t_0=0$. Supply a rational noise estimate, e.g. independent calibration or own residual SSE divided by positive degrees of freedom. It cannot be deduced from $G,r,w$ alone in general. This is a plug-in empirical-Bayes rule, without an unconditional James–Stein domination claim.

**Exact guard.** Set $t=0$ whenever $\langle u,w\rangle\le0$, either vector vanishes, or a prerequisite is missing. Otherwise use $t_0$ or a certified smaller step. This is an exact rational $\lambda^*$ in a convex-combination parameterization. For a Gram-metric penalty $\lambda\|\theta-w\|_G^2$, $\lambda=t/(1-t)$ for $t<1$, and $t=1$ directly returns $w$. The rule does not claim equivalence to a scalar Euclidean ridge on an anisotropic Gram. Exact rational tests can use a shared numerator and denominator. Apply the blend **after** solving to avoid multiplying a common dyadic denominator into every determinant row.

**Optimal empirical guard on this segment.** For protected design $Z$ and targets $y$, let $a=\|Zh\|^2/m$, $b=\langle Zu-y,Zh\rangle/m$. Validation MSE difference is $at^2+2bt$. If $a>0$, the largest nonworsening step in $[0,t_0]$ is $\min(t_0,\max(0,-2b/a))$. The risk minimizer instead clamps $-b/a$ to this interval. If $a=0$ the empirical difference is zero. Intersect bounds over protected sets. Rational inputs suffice. For deployment require additionally $\|tH\|_2\le\kappa$ for the realized matrix change $H$. A rational grid search with exact PSD test $\kappa^2 I-t^2H^TH\succeq0$ gives the largest admissible grid point by monotonicity. Use exact symmetric elimination with zero-pivot consistency, or a conservative Frobenius cap.

**Truth versus estimate.** If “new” means the observed fit, the zero-transfer branch returns the comparator bit for bit, including when the prior opposes it. If it means the unknown true $\theta$, the observed cosine is insufficient. With nondegenerate Gaussian noise all parameter values induce mutually absolutely continuous sample laws. A rule making a nonzero change with positive probability under one also changes under an obtuse truth. For a pointwise loss guarantee take a possible truth equal to the baseline fit at a changed data point and use overlapping observation models (or a discrete noisy experiment with identical observations). A strict improvement for all truths is impossible. For a **certified** set $\|\theta-u\|\le e$ require $u^Tw>e\|w\|$ before transferring. The lower support $u^Tw-e\|w\|$ is attained. This is exactly the maximal authorization region for a ball and the specified sign requirement. Use $t=0$ outside it. A statistical confidence ball gives only its stated confidence.

### 4.3 Quarantine, repeated decisions and solver cost

Fix an ex ante immutable reference $F_0$ for a defined task population. Compare each candidate to it on fresh independent held-out paired examples. For losses bounded in $[0,L_0]$ form $D_j=\ell_{\rm new}-(1+\epsilon)\ell_0-\beta$. Require

$$
\bar D+(2+\epsilon)L_0\sqrt{\log(1/\delta_e)/(2m)}\le0,\qquad
\|F_{\rm new}-F_0\|_2\le\kappa.
$$

The spectral test here applies to the actual linear map, or to a proved global difference Lipschitz bound plus a reference-point offset for nonlinear maps. Bound biases by an augmented constant coordinate. Hoeffding on the displayed bounded differences and a union bound for $\sum_e\delta_e\le\delta$ give the population inequality for all accepted trials with probability at least $1-\delta$. Use exact rational upper radii or outward intervals. For unbounded MSE require a tail model or specify clipping as part of the estimand. Do not select candidates on this holdout without a uniform bound. A fixed comparator avoids ratcheting against a lucky historical peak. A passing margin larger than the statistical radius is sufficient on the observed data. No test both accepts every benign noisy sequence and rejects every harmful one.

An anchor design with nontrivial kernel admits $H=Muv^T$ with $v$ a unit null direction and $u$ unit. All anchor changes vanish, yet the off-anchor gain is $M$. The spectral condition is equivalent to the worst unit-input gain limit and rules out precisely gains above $\kappa$. A relative 665.7× figure alone says nothing about absolute gain for a near-zero baseline. A relative off-anchor guarantee needs a denominator floor or a generalized inequality $H^TH\preceq\epsilon^2 F_0^TF_0$ on the protected domain. Sleep failures leave the prior epoch intact. Intern genuinely identical immutable codecs by canonical bytes, check equality after digest lookup, and reclaim only after the last pin. With $u_c$ different live codecs of sizes $b_j$ and $e$ handles, bytes are $\sum_{j\le u_c} b_j+O(e)$ rather than duplicating a payload per epoch. A stuck reader still prevents reclamation.

**Dixon.** Clear row denominators and divide common contents of each augmented row. For nonsingular integer $A\in\mathbb Z^{p\times p}$ and one RHS $b$, pick a prime $\ell\nmid\det A$ by modular elimination, retaining a modular factorization. Starting at $x_0=0,r_0=b$, compute

$$
y_j=A^{-1}r_j\bmod\ell,\quad r_{j+1}=(r_j-Ay_j)/\ell,\quad
x_{j+1}=x_j+\ell^jy_j .
$$

Then $b-Ax_j=\ell^jr_j$ by substitution. The division is exact. Use $H=\max(1,\|A\|_{\max},\|b\|_\infty)$ and $D=\lceil(\sqrt p H)^p\rceil$. Cramer and Hadamard bound each reduced numerator and denominator by $D$. At $s=\lceil\log_\ell(2D^2+1)\rceil$ digits reconstruction is unique since cross differences are at most $2D^2$ and divisible by $\ell^s$. Continued fractions recover it. Verify $Ax=b$ exactly, allowing early termination. A singular input needs a different problem or declared ridge. Bad primes divide the determinant, so at most $\log_2 D$ distinct bad primes exist, with actual retry work charged.

For one good prime, classical dense work is $O(p^3+s p^2)$ modular/short-integer operations **plus** radix conversion, reconstruction and verification. Each dense $Ay_j$ uses $p^2$ products and $p(p-1)$ additions, and $\|r_{j+1}\|_\infty\le\|r_j\|_\infty/\ell+pH(\ell-1)/\ell$, so these residuals stay short. Memory is $O(p^2)$ short words plus $O(ps\log\ell)$ bits of lifted residues. At 256 a single 64-bit dense matrix occupies 524,288 bytes. For $R_b$ RHSs multiply the lift part by $R_b$. Under usual fast arithmetic with a suitable prime the single-RHS estimate is $\widetilde O(p^3\log(2H))$ bit operations, hiding dimension and arithmetic logarithms. A unit-cost $O(p^3\log\|A\|)$ independent of RHS, prime search, output bits or model is unjustified. Scaling every augmented row by 256 artificially adds $8p$ determinant bits. Content removal cancels that factor when shared. Genuine independent denominator information cannot be discarded.

### 4.4 Lean and model scale

`SevenReal.center_cancel`, `affine`, `eval_pair`, `safe_step`, `step_necessary` and `shrink_optimal` check Hilbert support upper bounds, per-row slack and the quadratic optimization. `Seven.margin_needed`, `no_transfer` and `lift_step` check the gap, sign gate and one residual coordinate. Building the complete numerical interval evaluator, statistical model and modular solver are separate refinement obligations.

For $s$ distinct row types the exact direct pass considers $s(s-1)/2$ pairs, $O(s^2d)$ scalar operations, $O(d)$ temporary space when streamed, or $O(sd)$ for the two-radius bound. For 14 edited rows plus zero it is 105 pairs. Full vocabulary has 11,561,654,016 or 8,224,736,640 pairs. One full 8-byte-per-entry matrix would cost 4,359,979,008 or 8,405,385,216 bytes. Actual exact widths vary. At 10,000 skills store per-skill factors and radii, sum certified individual oscillation bounds by subadditivity for additive edits, or recompute the tighter active union. Shared sleep accumulation is linear in added records and quadratic in fit dimension, not automatically in full model width.

### 4.5 Crucible verification | C05, C06, C08

| Exploit | Exclusion certificate |
|---|---|
| F3.1 global cancellation | Exact independent entry sums and squared norms |
| F3.2 near-pair swap | All-pair upper maximum or a proved enclosing radius |
| F3.3 common-mode inference error | Raw row magnitudes and actual program intervals |
| GPT2, OPT, NeoX bias | Full $a_{ij}$, including normalization and head offsets |
| 10–25 nat lock | Sharp minimum gap and scoped alternatives |
| Peak drawdown, nullspace poison | Fixed reference plus full-domain gain certificate |
| Fixed shrinkage, 6.01× harm | Zero-transfer guard, exact protected-segment loss, conditional population bound |
| Bareiss growth and repeated codec pins | Modular lifting, primitive augmented rows and identity-checked interning |


## 5 | Causal unlearning, eviction and immutable readers

### 5.1 Exact dependency calculus

Index a computation by exogenous turn $u$, hop $j$, logical position $t$, layer $l$, operation and window $W_l$. Include nodes for policy, slot presence and **absence**, lookup competition, random draws, input origin, plan, emitted tokens, attention state, tool outputs and stop decisions. For one fixed execution define a finite causal DAG in execution order. For dynamic execution include branch tests, length changes, rejected alternatives, absence/version dependencies and external returns. Use a sound conservative graph over possible continuations or invalidate and reconstruct after the first changed control decision. An old-path trace alone can miss a newly reachable read.

Edges go from inputs to consumers. An attention node at $t$ reads its local query and the positions $\max(0,t-W_l+1),\ldots,t$ at that layer, with $W_l=\infty$ for full attention. Include lower-layer and residual edges. The next sampled token depends on output logits and policy, and feeds the next embedding even at layer zero. User-authored text is fixed only to the extent specified by the counterfactual. An assistant continuation is regenerated. A user message copied from an old reply may need provenance or an explicit external-input convention.

For changed inputs $D$ let $F(D)$ be reflexive forward reachability. An ancestry label $L(v)$ is the union of direct read keys with predecessor labels. The semilattice is the powerset with union, bottom empty. $F$ is extensive, monotone, idempotent and preserves unions. Indeed every path begins at one seed, and concatenating paths proves idempotence. $F(D)$ is the least forward-closed set containing $D$ by path induction. A node outside it has identical inputs and deterministic code, hence identical value by topological induction. A node inside may still be equal. For arbitrary functions consistent with the graph a bit can be copied along any selected path, so no smaller universal invalidation set is sound from edges alone.

**Two notions of minimality.** For the set of retained or observable nodes $O$ define

$$
t_0^{\rm graph}=\min\{t(v):v\in F(D)\cap O\},\quad
t_0^{\rm value}=\min\{t(v):v\in O,\ value_{hot}(v)\ne value_{cold}(v)\}.
$$

Use the full lexicographic logical time and $+\infty$ for the empty set. Include removed nodes as a distinct absent symbol and align surviving semantic addresses. The graph time is the first **possibly** different retained datum. The value time is the first actually different one, obtainable by proof of equality or shadow replay. With complete dependencies $t_0^{graph}\le t_0^{value}$. For prefix-only reuse the greatest safe prefix ends immediately before the appropriate first point. For noncontiguous reuse the clean complement may be larger. Restrict to required outputs and their ancestors when avoiding dead work. A global route change can force replay from the first query even if that skill was previously unselected.

A Q-only edit does not change its own layer's K,V for an identical layer input. It changes attention outputs and higher-layer K,V. If it changes a token, the new embedding reaches **every** subsequent layer, including frozen layers 0–19. This explains the tomography without equating frozen weights with frozen activations.

### 5.2 Sliding-window impossibility and optimal checkpoints

At a boundary after $T$ consumed tokens a ring of size $r=W-1$ stores positions $[\max(0,T-r),T)$. To resume at cut $c$ it needs $J_c=[\max(0,c-r),c)$ for that layer. Direct reuse requires valid logical tags, the right lineage and every element of $J_c$ still present. Physical modulo order must be inverted first. For $r>0,T>r$ and $0<c<T$, the oldest required position precedes the oldest present one. For $c=0$ the needed interval is empty. A larger ring or a separate archive changes the containment test.

**Sharp information boundary.** Let $R(h)$ be retained observations, $N(h)$ the required earlier state. Exact recovery is possible iff $R(h)=R(h')$ implies $N(h)=N(h')$. This is the governing theorem with a different projection. Take identity token KV, $W=3$, histories 0,1,2,3 and 1,0,2,3. Current rings both store 2,3. At cut 2 they require 0,1 and 1,0. No slicing or deterministic inverse can return both. Fresh queries may distinguish the missing positions. For finite histories the minimum additional fixed-length side information for this cut is $\lceil\log_2\max_z|\{N(h):R(h)=z\}|\rceil$ bits. Distinct states in a fiber need different codes, and indexing each fiber attains the bound with a known decoder. For all cuts replace $N$ by their joint vector.

**Recovery law.** Keep sufficient exogenous inputs plus a clean initial state, or retain valid snapshots containing all layer windows, absolute offset and position encoding state, policy and generator ancestry, RNG address and plan. Use the largest valid checkpoint $b\le c$ and replay the canonical transcript from $b$ to $c$, then regenerate affected endogenous content. If none exists, restart from zero. With missing inputs even a zero restart may be impossible. Never teacher-force the poisoned assistant text. For an unaltered prefix, checkpoints every $B$ tokens cost at most $B-1$ extra forward tokens before the cut. With $M$ stored positive checkpoints and free zero over possible cuts $0,\ldots,T$, the optimal maximum replay distance is $\lceil(T+1)/(M+1)\rceil-1$ when checkpoints are the only free restart points. A forward interval of radius $d$ covers at most $d+1$ cuts per checkpoint. Even spacing attains the covering bound. This models restart-only storage, valid checkpoints and no current-state shortcut. Poisoned checkpoints must be skipped. A bounded window does not bound multi-layer or autoregressive causal depth.

### 5.3 Veto ancestry, left padding and RCU

A turn is a deterministic state machine on the active snapshot, original inputs, counter-based tape and complete execution trace. Keep all contributing ancestors of provisional generator nodes **and** of the veto decision, including overwritten or suppressed candidates. For mid-turn resume validate the epoch, all previously traversed policy gates including hop zero, and the incoming prefix before executing a new hop. A failed check restarts at the earliest dirty ancestor. Evaluate policy at each transition and immediately before external emission. If a final veto can retract earlier text, buffer the entire affected transaction until authorized. An already observed byte or an irreversible tool effect cannot be unobserved. Replay equality applies to a counterfactual trace and future serving. Suppressed histories belong in the protected audit/provenance domain with the declared retention policy.

**Proof.** A clean restart state equals cold by the dependency lemma. At each step identical policy, plan, inputs, tape addresses and kernels yield the same next state, including veto and stop. Induct over steps, including changed lengths. If discarded generator ancestry can influence a later restored decision, two histories with identical stored veto but distinct candidates witness the same nonfactorization as the ring example.

**Padding.** Map the $j$th real token in every row to logical $j$ by exclusive valid-token count. Compact before fixed chunking or use identical logical blocks, positions, RoPE, masks, reductions, tie order, dtype and RNG addresses. Exclude padding before softmax max/sum, and never evaluate all-masked padded rows as real outputs. Finite-bit equality follows by induction on the identical operation DAG. A mask alone preserves real arithmetic at best. Different chunk boundaries change floating-point order and $0\cdot\mathrm{NaN}$ is invalid.

**Linearizable CoW.** A published root contains one epoch, complete ledger projection, router, prior, codecs, model, caches or cache keys, and matching receipt identity. Acquire a read pin atomically with root observation, e.g. under one lock shared with publication. Hold it through all asynchronous device events. Writers build privately, verify and atomically publish one pointer after durable commitment. No mutable aliases into published storage. All sharing is immutable and reference-counted at backing-allocation granularity. Retire only after the last reader, queued DMA and dependent view. Scrub only allocations disjoint from every live byte range. Raw object identity or read-only view flags alone cannot establish disjointness. Conservative ownership tracking may retain an entire shared base. A reader holding one pinned graph sees the root at its acquisition point. A writer cannot change any reachable bytes, proving snapshot isolation. For immediate revocation semantics also serialize final emission against the current tip, revalidate and retry, or drain old readers before acknowledging revocation. Snapshot isolation alone permits earlier readers to finish.

### 5.4 Lean and scale

`Seven.least_dirty` proves least closure by induction on `Dirty`. `dirty_union` proves the semilattice law. `ring_no_inverse` gives the indistinguishability contradiction. `compact_left_pad` checks logical compaction. `cow_scrub` proves preservation under byte-disjoint writes. Dependency completeness, schedule linearization and hardware parity are refinement conditions.

Graph traversal is $O(|V_G|+|E_G|)$ time and space in an explicit DAG. A dense $K$-bit ancestry mask costs $\lceil K/64\rceil=157$ 64-bit words per node, 1,256 bytes, and a union costs 157 word ORs. Sparse indices or interval edges can be smaller. KV storage per sequence at boundary $T$ is $4\sum_l h_l\min(T,W_l-1)$ bytes for BF16, with $T$ in a full layer. At 4,096 full positions this is 234,881,024 or 1,342,177,280 bytes. Full-copy checkpoints sum the boundary formula over checkpoint times. A fixed-window snapshot every $B$ positions has at most $\lfloor T/B\rfloor$ positive copies. Immutable page sharing charges only distinct pages plus references. Extra RCU bytes are the union of still-reachable old allocations outside the current root. Without a reader-age bound there is no finite three-slot guarantee without writer blocking. Full replay attention between $b$ and $T$ costs $4d\sum_l\sum_{i=b+1}^T\min(i,W_l)$ FLOPs for QK and AV, plus projection and MLP work.

### 5.5 Crucible verification | C04, C06, C08

- [x] Q-only downstream contamination and turn-3 frozen-trunk contamination follow from distinct causal edges.
- [x] Gemma-style eviction rejects invalid prefixes by interval containment. Checkpoints or a clean zero replay supply lost information.
- [x] Hop-zero safety, post-veto ancestry, assistant regeneration and policy rechecks prevent the named resume divergences under the transition contract.
- [x] Logical chunk equivalence rules out left-pad drift. Allocation-level disjointness and a single pinned root rule out canary alias writes and torn-epoch receipts.


## 6 | Authenticated history, evidence and byte identity

### 6.1 Correcting the Lean high-water-mark theorem

**Counterexample to the former rule.** Let `state.bin` contain a valid epoch-1 image with a live skill, `epoch.hwm` say 2 and `wal.log` be absent. The old function returned `validState`. Its stale-WAL theorem assumed the snapshot corrupt and did not cover this case. Requiring a MAC on the HWM alone also fails. Replay the entire previously authentic epoch-1 disk, including its MAC. The recovered input is identical to a legitimate crash at epoch 1. An algorithm that recovers that legitimate state cannot distinguish the rollback. No forgery is needed.

**Root of freshness.** Use an independent linearizable, rollback-resistant slot holding the committed triple or its binding commitment, e.g. a trusted witness with compare-and-swap and non-equivocation. Its absence or loss of freshness is a refusal to serve. Genesis is separately provisioned. For public domain $D$ binding schema, installation, algorithm and key generation, define the following using unambiguous encodings.

$$
h_e=H(D,\text{frame},e,h_{e-1},\mathrm{txid},\mathrm{length},\mathrm{event}),\qquad
T_e=(D,e,H(D,\text{tip},e,h_e,\mathrm{checkpointRef},\mathrm{manifestRef})).
$$

The checkpoint reference commits its complete state, epoch, prior chain tip and interpretation. Manifest references cover every otherwise external dependency, including active Z-Grams, tier, codecs, model and evidence state. They may be fixed references to immutable blobs or derived by the committed log. No full-state hash recomputation per delta is necessary. MAC the canonical $T_e$ under an isolated root HMAC key. A commit binds exactly one transition including an excision or evidence debit. A checkpoint replacement can itself be a new epoch event. A hash of the logical image represented by these references means a **verified replay commitment**, not an unchecked digest field inside a file.

1. A single writer or CAS winner extends the trusted predecessor. Write and durably synchronize the required blobs, framed segment and a prepared authenticated tip in an alternate slot. Retain the previous recoverable generation, including directory durability where required.
2. Advance the independent pointer atomically from $T_{e-1}$ to $T_e$. This is the commit linearization point. Only then acknowledge or reveal. Readers must select that exact tip. Competing writers cannot both succeed.
3. Validate the current authenticated triple and reconstruct a checkpoint plus exactly the committed chain. Verify all required lengths, predecessor links, schema, transaction/epoch binding, blobs and deterministic transition preconditions. Recompute the terminal commitment. A validated equivalent full image can be used instead. Ignore only bytes outside the committed extent. If no complete matching path exists, return unavailable. Garbage collect old generations only after durability and pin requirements.

**Theorem.** Condition on an honest transition function, non-rewindable independent pointer, correct validation, MAC unforgeability and binding hashes on the encountered encodings. A successful recovery returns exactly the committed state. Both candidates must equal the current triple. A different decoded state would require distinct bound inputs with the same commitment, a forged authentication, a verifier/transition violation or a failed trust anchor. Hence a rolled-back valid state, missing snapshot, one-bit change, deleted tail or stale valid log can only be repaired from another exact copy or cause refusal. Sticky revocation then excludes resurrection. Corruption of irrelevant uncommitted bytes does not invalidate an intact committed route. Rollback protection is a safety statement, not availability, physical erasure or legal compliance. No unconditional “HMAC forgery only” theorem exists for this threat model.

**Actual Lean change.** In the engine proof suite, the module `JubileeAlgebraicArmor.lean` changes `recoverAtomicHWM` itself. Its signature now takes a schema domain, digest function, independent optional tip and disk. `recovered_tip_exact` proves that every successful candidate is valid and matches both the external anchor and authenticated HWM. `recover_committed_only` uses binding at the committed payload. `stale_valid_snapshot_rejected` covers the missing case. `missing_anchor_rejected` rejects implicit rollback to genesis. `hwm_crash_dichotomy_exact` proves the exact answer at six cuts, including a durable but uncommitted prepared frame. The historical witness now demonstrates simultaneous rollback of the anchor and old authenticated disk. The Lean abstraction takes validated frame/MAC flags and a fully replayed candidate as inputs. It proves selection, not the cryptography, filesystem, external service or correctness of the Python implementation. This is a breaking Lean API change.

**Cost.** Let $d_j$ include all event and blob bytes newly written, $a$ fixed header and witness bytes, $S_i$ checkpoint bytes, and $T$ transitions. Logical bytes written are $\sum_j(d_j+a)+\sum_i S_i$ up to declared alignment and copies. Trigger a new checkpoint when accumulated delta volume pays for it, e.g. for bounded changes and checkpoint size at most constant times previous size plus current delta volume, trigger after at least the preceding checkpoint size in deltas. Then $\sum_i S_i=O(S_0+\sum_j d_j)$ by charging disjoint intervals. A single giant consolidation must pay its own output size. Store immutable chunks and reference changed chunks only. $O(1)$ amortized fixed-size writes per bounded event is compatible with $O(K)$ checkpoints every $\Theta(K)$ equal-sized updates, not a rewrite of all history on every event. Full replay costs at least the bytes it verifies. Cold audit state grows with sticky history, even at fixed live $K$.

### 6.2 Evidence theorem under finite precision and interruption

Index attempts by a durable global or root-specific counter. Before seeing any outcome commit the hypothesis, sampling frame, conditional null, predictable stake, proof domain, stop rule, slot number and error allocation. A trusted reveal service releases a verifiable draw only after a unique, nonrewindable reservation. A deterministic VRF must be inaccessible before commitment, with no choice among precomputed seeds. Verifiability does not imply statistical independence. The null must hold **conditional on all available past information**, including retries, side channels and sampling without replacement. Under a computational pseudorandomness model state the distinguishing advantage separately.

Let $X_j\in\{0,1\}$, $\Pr(X_j=1\mid\mathcal F_{j-1})\le1/2$ and predictable $0\le\lambda_j\le1$. Start with $W_0=1$. The ideal multiplier is $1+\lambda_j(2X_j-1)$. Require realized capital

$$
0\le \widehat W_j\le\widehat W_{j-1}(1+\lambda_j(2X_j-1)).
$$

Conditional expectation gives a nonnegative supermartingale. On exception after reveal, either finish that identical reserved draw before another draw, or forfeit its branch wealth to zero. A free skip, even with an incremented counter, can selectively ignore losses. A durable reservation, single-spend settlement and deterministic replay prevent a crash from erasing a losing multiplier. A successful outcome must also be durably settled before external acceptance. If retries selectively retain only wins, the effective win probability can be one despite a fair coin.

**Three numerical realizations.**

- With integer capital $C_0=M$, rational stake $a/b$ in $[0,1]$, set $C'=\lfloor C(b\pm a)/b\rfloor$ in wide integers. Accept at $q_{\rm num} C\ge q_{\rm den}M$ for $q=q_{\rm num}/q_{\rm den}>0$. A conservative saturation cap at or above the threshold is safe. Too small a lattice can lose all power.
- With binary64 directed operations compute $f_\pm=\operatorname{RD}(1\pm\lambda)$ and $W'=\operatorname{RD}(W f_\pm)$ for the exact declared binary stake. Finite nonnegative directed round-down keeps the inequality. Test using an upward-rounded threshold, or compare exact dyadics by integer cross-products. Disallow unproved fast-math, unexpected rounding modes or invalid inputs. Never convert a NaN to an accepted state.
- For log capital use $L'=\operatorname{RD}(L+\underline{\log1p}(\pm\lambda))$ with a proved lower endpoint for the exact real function. Handle a zero factor by $-\infty$. Then $\exp L'$ obeys the same inequality. Compare to an upper endpoint for $\log(1/q)$. A math library call followed by one arbitrary decrement is insufficient without a proved error bound. Rounding down just the logarithm after rounded-to-nearest `1+λ` is too late.

The reported $\lambda=1.5\cdot10^{-16}$ gives nominal rounded factors $1+2^{-52}$ and $1-2^{-53}$. At $p=0.4$ the expected increment in the multiplier is $0.2\,2^{-53}>0$. The corresponding log drift is positive too. The directed inequality excludes this construction pointwise.

**Ville and families.** Stop when wealth first reaches $1/q$ or at $n$. Iterated conditioning gives stopped expectation at most one. The crossing event through $n$ contributes at least its probability divided by $q$. Take increasing limits. This bound is attained by a one-step e-value paying $1/q$ on an event of probability $q$ and zero otherwise, in the general e-value class. For multiple branch claims allocate predictable $q_b$ with pathwise sum at most $q$ and apply the conditional bound at launch plus a union bound. Resetting full capital on every hypothesis or treating a false-discovery-rate procedure as FWER is invalid. A global test martingale alone is not automatically strong FWER for individual claims.

### 6.3 Raw-bit identity, release authentication and role ownership

**Codec domain.** Choose a closed set of values, versioned type tags, canonical unsigned lengths and a unique parser. Encode a tensor by dtype tree, rank, all extents, declared logical layout semantics and length-delimited raw element bits in fixed logical order. Preserve source integer width, signedness, floating format and byte order. Structured dtypes include ordered field names, offsets, itemsize, recursively encoded field types, subarray shapes and any supported alignment/titles. Reject unmodeled metadata, pointers, objects, overlapping fields and unspecified padding or explicitly specify padding bytes as data. Do not coerce rank-zero tensors to contiguous length-one vectors before recording rank. If view identity or strides matter, encode the permitted storage descriptor too. Forensic raw-bit identity retains signed zero and NaN payloads even if executable numeric domains reject nonfinite values. A logical tensor codec intentionally identifies physically distinct equal logical layouts.

Use distinct scalar, string, byte, list, tuple, map and tensor tags. Canonical maps sort encoded keys and reject duplicates. Require complete consumption, canonical encodings, checked lengths and no unknown fields. Structural induction gives $\mathrm{decode}(\mathrm{encode}(x))=x$. Therefore the codec is injective and bijective onto its image. No fixed SHA digest is bijective on this domain. Include KV layer, dtype, absolute positions, masks and actual bytes with no float64 downcast. Arrays 42 and [42] differ at rank. Structured float and integer fields differ at the scalar tag even if both containers report `|V16`.

**Receipts.** Require Ed25519 verification over a domain-separated canonical receipt using a pinned public key, signed manifest digest, installation, run challenge, version, model and code identities, all stage results, required negative checks, counts and tip. Use a reviewed strict verifier with canonical encodings, key validation and explicit revocation policy. Exact positive allowlist equals observed identity set, with no duplicate or missing IDs, unknown stages, wrong types, abstentions or nonfinite values. Require the signed manifest's expected identities to match actual resolved import origins, loaded native modules (including `.pyd`), dependency versions and measured bytes in a controlled loader. Prevent check-to-use replacement and arbitrary import hooks. A signed file beside unmeasured executable code is insufficient. Signature validity authenticates an assertion, not its truth. External challenge freshness and trusted measurement remain assumptions. An offline verifier with the symmetric signing secret can mint tags. A public-key-only verifier lacks the signing capability under the signature assumption.

**Identity and policy.** Sign the complete typed enrollment, including privilege, tier, authorized owner, method, all active statistics, dependencies and codec. Reject reserved metadata keys and bind one canonical interpretation. An excision acts only on an authorized key or explicitly named owning parent. A nonexistent `ghost` can create a tombstone for that ID but cannot affect another ID whose role string happens to be `ghost`. Use separate typed role namespaces. For privileged syntax accept a small positive ASCII grammar on the entire decoded command, reject malformed encodings, noncanonical forms, combining marks, controls, bidi overrides and ambiguous parses there. Ordinary multilingual payload remains untrusted data, never reparsed as policy. Apply the token monitor after canonical token decoding across boundaries. This closes parser bypasses for the declared grammar. No Unicode normalization or regex proves general semantic harmlessness.

### 6.4 Lean and scale

`SevenReal.conservative_bet` checks the conditional binary expectation with lower endpoint outcomes. `Seven.ville_tree` proves for a finite tree of probability-weighted integer capital that $q_{\rm threshold}\cdot\mathrm{hitMass}\le\mathrm{rootCapital}$. Use a common denominator for finite rational trees. `directed_bet` checks one integer step. `codec_injective` derives injectivity from round-trip, and `ghost_isolated` proves distinct-ID preservation. The complete decoder and Ed25519 verification are assumptions, not verified implementations.

A digest, epoch, evidence capital and current tip require constant words at fixed security and wealth precision. For example 32-byte domain, 8-byte epoch, 32-byte commitment and 32-byte MAC occupy 104 raw bytes, excluding the independent witness and framing. With 10,000 32-byte packet digests alone, the digest list is 320,000 bytes at either scale. Hashing $B$ bytes takes $\Theta(B)$ input work, including the entire KV or code image if unchunked. For 4,096 full-context positions that KV copy costs the bytes in Section 5. One Ed25519 signature is 64 bytes. Prehashing changes the signed message and must be specified. Evidence updates use $O(1)$ bounded-width operations per slot or increasing bit complexity with arbitrary precision.

### 6.5 Crucible verification | C06, C07

| Failure | Necessary check |
|---|---|
| F5.4, stale valid state and absent WAL | Both branches require exact anchored triple |
| HWM rollback, missing snapshot, flipped or deleted tail | Independent freshness, full committed extent and fail-closed recovery |
| Metadata overrides, active Z-Gram laundering | Closed schema and complete transitive commitment |
| Quadratic CONSOLIDATE | Immutable chunks and byte-amortized checkpoint schedule |
| VRF free retries and 0.900 FWER | Precommitted slots, no selective abandonment, branch budgets |
| Tiny-stake positive drift | Pathwise lower wealth arithmetic including factors and threshold |
| Rank, structured dtype, KV downcast | Injective type and raw-bit framing |
| Ghost role collision, regex bypass | Ownership-keyed removals, privileged grammar and token automaton |
| Optional signature, NEG_06, native shadowing | Mandatory asymmetric verification and measured positive loader allowlist |


## 7 | Exact reductions on silicon

### 7.1 Arithmetic contract and two 40-byte layouts

Let $1\le n\le127$ count **original** finite binary32 summands per element. Decode each raw word with sign $s$, exponent field $e$ and fraction $f$ to the signed integer in units $2^{-149}$,

$$
x=(-1)^s\begin{cases}f&e=0,\\(2^{23}+f)2^{e-1}&1\le e\le254.\end{cases}
$$

Maximum magnitude $M=(2^{24}-1)2^{253}<2^{277}$. Reject exponent 255 on device. Preserve negative zero iff every original word is negative zero. Exact cancellation returns positive zero. Choose a declared overflow result for final RNE, here signed infinity with an optional separate failure flag for a finite-only consumer. Untagged partial FP32 sums are not original leaves.

**Layout A, literal high-bit tag.** Use magnitude radix widths $(55,56,56,56,56)$, apply the sign to each digit, then store the first digit in low 63-bit two's complement and the all-negative-zero flag in bit 63 of the first word. There are 279 magnitude positions, enough for each original value. For each subtree decode the low payload with explicit sign extension, add as signed integers, and AND the tags. Add the other four signed words. Repack with unsigned masks. For every tree,

$$
|S_0|\le127(2^{55}-1)<2^{62},\qquad
|S_i|\le127(2^{56}-1)<2^{63}.
$$

Endpoint normalization by Euclidean division passes a carry of magnitude at most 127 by induction. Even $127\cdot2^{56}+127<2^{63}$. Leave the highest word signed and wide. Weighted evaluation of digits is additive, tag AND is associative and commutative, and carry propagation preserves the integer. Thus **127** is safe with one tag bit and five words. Keeping a full 56-bit first magnitude digit gives the direct conservative bound 63 for a signed 63-bit payload. The spare bits are created by changing the radix. Plain int64 SUM of high-bit tags is wrong, for example two set tags do not sum to a set tag. Use a custom merge.

**Layout B, plain signed SUM.** To avoid any custom collective operator, use balanced widths $(50,57,57,57,57)$, with remainders $d_i\in[-2^{w_i-1},2^{w_i-1}-1]$ from $d_i=((x+2^{w_i-1})\bmod 2^{w_i})-2^{w_i-1}$, then $x\gets(x-d_i)/2^{w_i}$. Four low digits represent a centered remainder of magnitude less than $2^{221}$ because the four widths total 221 and the geometric sum of their half-radices is below one full product. Therefore the final digit magnitude is at most $M/2^{221}+1=2^{56}-2^{32}+1<2^{56}$. Pack $128d_0+\mathbf1[\mathrm{word}\ne-0]$ and transmit the other four signed digits unchanged. For a subtree the first sum is $128S_0+c$, $0\le c\le127$, so floor division by 128 recovers $S_0$ and Euclidean remainder recovers $c$. Use negative zero exactly when $c=0$.

$$
|128S_0+c|\le127\cdot2^{56}+127<2^{63},\qquad
|S_i|\le127\cdot2^{56}<2^{63}.
$$

This packs a count rather than a sign bit and works with ordinary exact signed addition. Normalize using the matching mixed radices. C or CUDA division of negative integers toward zero must be corrected to Euclidean quotient/remainder. At 128 the count field can alias a digit, so reject or use another encoding. In both layouts large shifted significands must be split by safe masked shifts, never left-shift a signed term into overflow. Balanced endpoint normalization may use $S_i+\mathrm{carry}+2^{w_i-1}$ only after checking width. Simpler unsigned-remainder propagation needs no half-radix addition. The wire is precisely five 64-bit words per element before protocol headers. No sixth per-element synchronization or zero mask.

**Single final rounding.** For nonzero sum $X$ take its magnitude, set $j=\max(0,\operatorname{bitlength}(|X|)-24)$ and write $|X|=q2^j+r$. Increment $q$ iff $2r>2^j$ or $2r=2^j$ and $q$ is odd. Renormalize carry and encode with the original sign. Use multiword leading-bit, guard and sticky operations, never an intermediate FP64 approximation. This handles subnormals exactly. For other output formats round directly to that lattice to avoid double rounding.

### 7.2 FP64 tier and the sharp power-of-two frontier

Assume exact widening of finite binary inputs, IEEE binary64 addition with no FTZ, no mixed-precision reassociation outside the chosen tree, no local pre-rounding and correct final conversion. Let $u$ be the largest common power-of-two lattice unit of all nonzero leaves and $z_i=x_i/u\in\mathbb Z$ (here $x_i$ are real inputs). For a given addition tree all intermediate sums are exact iff each node's nonzero integer total $s$ satisfies

$$
\operatorname{bitlength}(|s|)-\nu_2(|s|)\le53
$$

and the exponent is in range. This is the exact significand criterion and follows by tree induction. Every subset can occur at a node in some binary tree. Thus the analogous all-subset condition is necessary and sufficient for all trees to have **exact intermediates**. It is stronger than correct final rounding. The latter holds exactly when the computed root lies in the target RNE cell of the exact answer, with ties assigned by parity and the signed-zero convention separately enforced. A certified interval contained in one cell also suffices. An ambiguous interval requires refinement or exact replay.

A cheap sufficient test is $\max(\sum z_i^+,\sum z_i^-)\le2^{53}$ where $z_i^-=\max(-z_i,0)$. It bounds every partial magnitude. For a range-only guarantee let $p$ be input significand precision and $R_x=\max|x_i|/\min_{x_i\ne0}|x_i|$. The spacing at the smallest magnitude divides each larger magnitude for one IEEE format including subnormals. The smallest value spans at most $2^p-1$ such units. Hence

$$
(1+(n-1)R_x)(2^p-1)\le2^{53}
$$

suffices by bounding the total absolute integer mass, counting one smallest leaf separately. The simpler $nR_x(2^p-1)\le2^{53}$ suffices too. For $n=127$, $p=24$ this includes $R_x\le2^{22}$. For BF16 $p=8$ it includes $2^{28}$ and even $2^{38}$. The same $2^{28}$ claim holds for FP16 $p=11$. The all-zero case is handled by the sign rule. A certified bound on the leaf type or actual trailing bits matters. BF16 residuals computed and retained in FP32 may have 24 significant bits.

**Counterexample within the proposed range.** Add eight copies of $2^{27}$, then $1+2^{-23}$, then eight copies of $-2^{27}$ in that order. At $2^{30}$ binary64 spacing is $2^{-22}$. RNE loses the half-ulp. Exact binary32 answer `0x3f800001` becomes `0x3f800000` after cancellation. The range is below $2^{27}$.

**Sharpness among power-of-two thresholds at 127.** Let $a=2^{24}-1$ and $b=2-2^{-23}=a/2^{23}$. Sum 65 copies of $a$, then $b$, then 61 copies of $-a$. After 65 terms the magnitude is just above $2^{30}$, so $b$ rounds into that large sum as 2 by ties-to-even. The exact remaining value is $4a+b=2^{26}-2-2^{-23}$, immediately below a binary32 midpoint. FP64 instead gives the midpoint $2^{26}-2$, rounding up to $2^{26}$. Raw binary32 words are `0x4c7fffff` versus `0x4c800000`. All inputs are binary32 and $R_x=2^{23}$. Thus $2^{22}$ is the **largest universally safe power-of-two range threshold** at this leaf cap. This does not assert the optimal arbitrary real threshold.

**Sign caveat for 8 bytes.** An exact IEEE sum under RNE returns negative zero on an all-negative-zero tree if initialized from an actual leaf or negative-zero identity and no signed-zero optimizations alter semantics. A collective starting from positive zero can lose it. Require signed-zero preservation end to end, a contract normalizing both zeros, or extra metadata. A verified 8-byte protocol cannot silently add an unpriced mask or range collective. The static bound or trusted input certificate must be available before taking that route. A speculative root with unknown range needs an actual fallback protocol.

### 7.3 Execution plan, verification and scale

**One local kernel.** Preallocate outputs and a device status word, initialize as part of the graph or write one status per block for an outer consumer. Specialize on shapes and strides. A warp or block owns a contiguous tile of output elements. For each element stream original words, decode with integer instructions, fold into five register values with Layout A or B, propagate carries once and emit the rounded raw word. A sequential per-element loop with adjacent lanes reading adjacent elements is sufficient. A cooperative variant uses a fixed shuffle tree. For invalid inputs set a device status via atomic OR and prohibit downstream use until checked. No host reads, dynamic allocations, Python callbacks, `.item()` or data-dependent host launch decisions in the captured path. Device synchronization inside a cooperative algorithm is still communication. This specifies a kernel. It does not certify compiler lowering, register spills or latency.

**Distributed case.** Layout B allows per-rank packing, one five-word SUM collective and a final decode stage. Layout A needs a custom reduction. One local kernel does not magically implement an inter-device collective. A true single distributed kernel additionally needs device-side transport, ordering, progress and failure detection. A rank holding multiple leaves must contribute the exact aggregate of those leaves including its count, within the global bound. If $n=10{,}000$ use a wider protocol, e.g. six signed magnitude digits of 47 bits (282 positions) with an AND tag in the first, since $10{,}000(2^{47}-1)<2^{61}$ and carries fit. Another option is the existing MW-E5 adaptive interval-and-replay reducer. A 10,000-skill **catalogue** alone does not imply 10,000 simultaneous leaves. Never round partial groups of 127 and call the result exact.

`Seven.low_guard`, `other_guard` and `packed_count` prove the signed word inequalities and Euclidean count recovery. `binary32_safe`, `bf16_safe` and `lost_bit` are arithmetic cores. `verify.py` implements both mixed-radix layouts with an independent unbounded direct sum. The finite CPU run checks 4,184 layout reductions, explicit signed-zero, boundary, cancellation and tie cases and the two binary32 counterexamples. It is not a Lean proof of IEEE instructions or a CUDA measurement.

For $N=Td$ elements, binary32 local reads are $4nN$ bytes, outputs $4N$ bytes and the simple per-element fold requires $5(n-1)$ digit additions plus tag work and normalization. Local register state is constant per element. A materialized 5-word summary costs $40N$ bytes. At $T=4096$ per residual tensor,

| Logical one-way summary | 7B | 70B |
|---|---:|---:|
| BF16, $2N$ | 29,360,128 B | 67,108,864 B |
| FP64, $8N$ | 117,440,512 B | 268,435,456 B |
| Five limbs, $40N$ | 587,202,560 B | 1,342,177,280 B |
| Six words, $48N$ | 704,643,072 B | 1,610,612,736 B |

A ring all-reduce over $P$ ranks with divisible equal blocks sends $2(P-1)/P$ times the summary size per rank, with equal receives, excluding headers and extra status checks. Multiply by actual calls per layer and number of layers. The 40-byte tier is 20× BF16 and 5× FP64 by payload. Moving from 48 to 40 saves one sixth. No speedup, graph compatibility or 70B latency follows from these ratios.

### 7.4 Crucible verification | C08

- [x] The local kernel specifies one dispatch and zero host synchronization in the hot path. Confirm launch counts and dynamic behavior in a device trace before making a runtime claim.
- [x] Layout A removes the sixth word by a custom tag merge. Layout B supplies plain signed SUM and an exact zero-count field. Both have a proved 127-leaf bound.
- [x] The proposed universal FP32 ratio is refuted. Use certified lattice bounds or MW-E5 refinement. A measured 0/65,536 difference rate is not a universal certificate.
- [x] The reported 43.4× slowdown and 1.43× FP64 overhead remain measurements for their original configurations. No new silicon run was made.

---

## Verification guide and source notes

In this research companion the two Lean modules are the authoritative theorem signatures. They contain complete proofs for the named cores. Run the commands below from the repository root. For the last command use a Lake environment with matching Mathlib 4.36.0 dependencies.

```powershell
lean -DwarningAsError=true lean\JubileeAlgebraicArmor.lean
lean -DwarningAsError=true research\seven_pillars\SevenPillars.lean
python -B research\seven_pillars\verify.py
lake --log-level=error env lean -DwarningAsError=true research\seven_pillars\Analysis.lean
```

`#print axioms` audits distinguish standard Lean foundations from any new assumptions. Theorems quantify over their displayed inputs. In particular, the certificate budget, conditional null, authenticated state, graph completeness and primitive arithmetic must be established by an implementation. The checklists describe mathematical exclusion under those premises. They do not mark the original hostile workloads as rerun.

**Local provenance.** The proof and design inputs include `Track2OwnRouteV3Verified.lean`, `JubileeAlgebraicArmor.lean` and the silicon reducer in the v2 engine, the Problem 3 own-route Bayes analysis, the Problem 4 support-split results and the Problem 5 adaptive protocol. The supplied brief is the source of the crucible rates. They were not independently reproduced here.

**External references for scope and assumptions.** Angelopoulos, Foygel Barber and Bates, *Theoretical Foundations of Conformal Prediction*, arXiv 2411.11824. Howard, Ramdas, McAuliffe and Sekhon, *Time-uniform Chernoff bounds via nonnegative supermartingales*, arXiv 1808.03204. See the Dixon lifting analysis in *Solving Sparse Rational Linear Systems* and the output-sensitive lifting literature. Matetic et al., *ROTE*, USENIX Security 2017, for the distinction between integrity and rollback protection. RFC 2104 for HMAC and RFC 8032 for Ed25519. NVIDIA, *CUDA Programming Guide*, floating-point computation appendix, for device arithmetic conditions. These references supply background. The counterexamples, bounds and implementation obligations are explicit above.

## Appendix | Selected exact Lean signatures by pillar

The declarations below are extracted from the checked source, omitting only the proof bodies. Shared variables are as declared in each module. In particular, `I : Type` is an arbitrary ID or state type and `E` is a real inner-product space. Refer to the three source modules for every auxiliary definition and full proof.

### Pillar 1

`SevenPillars.lean`

```lean
theorem survivor_factorization {X Y : Type} (view : I → X) (out : I → Y)
    (sectionOf : X → I) (realized : ∀ x, view (sectionOf x) = x) :
    (∀ a b, view a = view b → out a = out b) ↔
    ∃ f : X → Y, (∀ i, out i = f (view i)) ∧
      ∀ g : X → Y, (∀ i, out i = g (view i)) → g = f

theorem hybrid_hot_cold {R P : Type} (rag : (I → Prop) → R) (param : (I → Prop) → P)
    (a : Audit I) (s : I → Prop) :
    project rag param (kill a s) = project rag param (cold a s)

theorem admission_crossover (fixedN fixedP readsN readsP : Int) :
    fixedP + readsP < fixedN + readsN ↔ fixedP - fixedN < readsN - readsP
```

### Pillar 2

`SevenPillars.lean`

```lean
theorem rebuild_any {Y : Type} (read : Int → Y) (f : I → Int) (del : I → Bool)
    {xs ys : List I} (p : xs.Perm ys) :
    read (total f xs - total f (xs.filter del)) =
    read (total f (ys.filter (fun i => !(del i))))
```

`Analysis.lean`

```lean
theorem strict_gain (v m x y t : ℝ) (hv : 0 < v) (hu : v < 1)
    (ht : 0 < t) (hl : t < 1) (diff : x ≠ y) :
    t*quad v m x + (1-t)*quad v m y < quad v m (t*x + (1-t)*y)

theorem tv_orphan (leak keep tv α : ℝ) (event : |keep-leak| ≤ tv)
    (h : 1 - α ≤ keep) : 1 - α - tv ≤ leak
```

### Pillar 3

`SevenPillars.lean`

```lean
theorem all_subsets_safe (f : I → Int) {xs ys : List I} {m : Nat}
    (sub : ys.Sublist xs) (ok : budget f xs ≤ m) :
    budget f ys ≤ m ∧ (total f ys).natAbs ≤ m

theorem orthogonal_unchanged (f : I → Int) (xs : List I) (i : I)
    (orth : ∀ j ∈ xs, f j = 0) : total f (i :: xs) = f i

theorem consensus (f : I → Int) (xs : List I) (i : I)
    (allies : ∀ j ∈ xs, 0 ≤ f j) : f i ≤ total f (i :: xs)
```

`Analysis.lean`

```lean
theorem agree (u v : E) (h : 0 ≤ ⟪u,v⟫) : ‖u‖^2 ≤ ‖u+v‖^2
```

### Pillar 4

`Analysis.lean`

```lean
theorem eval_pair (u y : E) (c R x z a b common ea eb : ℝ)
    (h : ‖y‖ ≤ R) (ideal : a-b = ⟪u,y⟫ + c)
    (ha : |x - (a + common)| ≤ ea) (hb : |z - (b + common)| ≤ eb) :
    |x-z| ≤ R * ‖u‖ + |c| + ea + eb

theorem shrink_optimal (a b t : ℝ) (ha : 0 < a) :
    a*(-b/a)^2 + 2*b*(-b/a) ≤ a*t^2 + 2*b*t

theorem step_necessary (a b t : ℝ) (ht : 0 < t) (h : a*t^2 + 2*b*t ≤ 0) :
    a*t + 2*b ≤ 0
```

`SevenPillars.lean`

```lean
theorem lift_step (b ax p r ay radix next : Int)
    (inv : b - ax = p * r) (digit : r - ay = radix * next) :
    b - (ax + p * ay) = (p * radix) * next

theorem margin_needed (bad good db dg b : Int)
    (cap : dg - db ≤ b) (flip : bad + db ≤ good + dg) : bad - good ≤ b
```

### Pillar 5

`SevenPillars.lean`

```lean
theorem least_dirty {edge : I → I → Prop} {root closed : I → Prop}
    (seeds : ∀ i, root i → closed i)
    (forward : ∀ i j, closed i → edge i j → closed j)
    {i : I} (h : Dirty edge root i) : closed i

theorem first_dirty_prefix (dirty : Nat → Prop) (t : Nat) (atCut : dirty t)
    (before : ∀ j, j < t → ¬ dirty j) (c : Nat) :
    (∀ j, j < c → ¬ dirty j) ↔ c ≤ t

theorem oldest_evicted (T c r : Nat) (hr : 0 < r) (overflow : r < T)
    (earlier : c < T) (positive : 0 < c) :
    c - r < T - r ∧ c - r < c

theorem ring_no_inverse {Obs Out : Type} (ring : I → Obs) (need : I → Out)
    (x y : I) (same : ring x = ring y) (diff : need x ≠ need y) :
    ¬ ∃ recover : Obs → Out, ∀ z, recover (ring z) = need z

theorem cow_scrub (live retired : I → Prop) (before after : I → Nat)
    (disjoint : ∀ i, live i → ¬ retired i)
    (writes : ∀ i, ¬ retired i → after i = before i) :
    ∀ i, live i → after i = before i
```

### Pillar 6

`JubileeAlgebraicArmor.lean`

```lean
theorem recovered_tip_exact {α : Type} (dom : Nat) (hash : α → Nat)
    (a : Option CommitTip) (d : HWMDiskState α) (s : WALImage α)
    (h : recoverAtomicHWM dom hash a d = some s) :
    s.validDigest = true ∧ a = some (tipOf dom hash s) ∧
      d.hwm = some ⟨tipOf dom hash s, true⟩

theorem recover_committed_only {α : Type} (dom : Nat) (hash : α → Nat)
    (d : HWMDiskState α) (c s : WALImage α) (hc : c.validDigest = true)
    (binding : ∀ x, hash x = hash c.payload → x = c.payload)
    (h : recoverAtomicHWM dom hash (some (tipOf dom hash c)) d = some s) :
    s = c
```

`SevenPillars.lean`

```lean
theorem ville_tree (q : Nat) (t : BetTree) (hf : t.fair) : q * t.hit q ≤ t.cap

theorem codec_injective {Y : Type} (enc : I → Y) (dec : Y → Option I)
    (rt : ∀ i, dec (enc i) = some i) {a b : I} (h : enc a = enc b) : a = b
```

`Analysis.lean`

```lean
theorem conservative_bet (w p u d l : ℝ)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : p ≤ 1/2) (hl : 0 ≤ l)
    (hu : u ≤ w*(1+l)) (hd : d ≤ w*(1-l)) :
    p*u + (1-p)*d ≤ w
```

### Pillar 7

`SevenPillars.lean`

```lean
theorem low_guard (s : Int) (lo : -(127 * (2^55 - 1)) ≤ s)
    (hi : s ≤ 127 * (2^55 - 1)) : -(2^62) < s ∧ s < 2^62

theorem other_guard (s carry : Int) (lo : -(127 * 2^56) ≤ s) (hi : s ≤ 127 * 2^56)
    (cl : -127 ≤ carry) (ch : carry ≤ 127) :
    -(2^63) < s + carry ∧ s + carry < 2^63

theorem packed_count (s c : Int) (lo : -(127 * 2^49) ≤ s) (hi : s ≤ 127 * 2^49)
    (cl : 0 ≤ c) (ch : c ≤ 127) :
    -(2^63) < 128*s+c ∧ 128*s+c < 2^63 ∧
    (128*s+c) / 128 = s ∧ (128*s+c) % 128 = c

theorem sharp_range_midpoint :
    let a : Nat := 2^24 - 1
    let b := a
    let exact := (65*a - 61*a)*2^23 + b
    let middle := (2^26-2)*2^23
    65*a > 2^30 ∧ exact + 1 = middle ∧
      (65*a - 61*a + 2)*2^23 = middle ∧
      (2^26-4)*2^23 < exact ∧ ((2^26-4)/4)%2 = 1
```
