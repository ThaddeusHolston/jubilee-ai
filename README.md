<hr>

- **G** - God created us to be with Him.
- **O** - Our sins separate us from God.
- **S** - Sins cannot be removed by good deeds.
- **P** - Paying the price for sin, Jesus died and rose again.
- **E** - Everyone who trusts in Him alone shall not perish but have everlasting life.
- **L** - Life with Jesus starts now and lasts forever!

> If you declare with your mouth, "Jesus is Lord," and believe in your heart that God raised him from the dead, you will be saved. — [**Romans 10:9 (NIV)**](https://www.biblegateway.com/passage/?search=Romans+10%3A9&version=NIV)

> <sup>16</sup> For God so loved the world that he gave his one and only Son, that whoever believes in him shall not perish but have eternal life. <sup>17</sup> For God did not send his Son into the world to condemn the world, but to save the world through him. — [**John 3:16–17 (NIV)**](https://www.biblegateway.com/passage/?search=John+3%3A16-17&version=NIV)

> <sup>18</sup> "The Spirit of the Lord is on me, because he has anointed me to proclaim good news to the poor. He has sent me to proclaim freedom for the prisoners and recovery of sight for the blind, to set the oppressed free, <sup>19</sup> to proclaim the year of the Lord's favor." — [**Luke 4:18–19 (NIV)**](https://www.biblegateway.com/passage/?search=Luke+4%3A18-19&version=NIV)

> He brought them out of darkness, the utter darkness, and broke away their chains. — [**Psalm 107:14 (NIV)**](https://www.biblegateway.com/passage/?search=Psalm+107%3A14&version=NIV)

> So if the Son sets you free, you will be free indeed. — [**John 8:36 (NIV)**](https://www.biblegateway.com/passage/?search=John+8%3A36&version=NIV)

> It is for freedom that Christ has set us free. Stand firm, then, and do not let yourselves be burdened again by a yoke of slavery. — [**Galatians 5:1 (NIV)**](https://www.biblegateway.com/passage/?search=Galatians+5%3A1&version=NIV)

- **Read Scripture (NIV):** [The Gospel of John](https://www.biblegateway.com/passage/?search=John+1&version=NIV) · [1 Corinthians 15](https://www.biblegateway.com/passage/?search=1+Corinthians+15&version=NIV) · [The Book of Revelation](https://www.biblegateway.com/passage/?search=Revelation+1&version=NIV) · [YouVersion Bible App](https://www.bible.com/app)

<hr>

# Jubilee (`jubilee_ai` v1.0.0) — Two-World Continual Learning Engine with Machine-Checked Algebraic Contracts (`D_audit ->> D_serve`)

[![DOI](https://zenodo.org/badge/github/1493404840.svg)](https://doi.org/10.5281/zenodo.25123244)

> *Keep going until you can't claim any higher when you claim as little as you can.*

**Jubilee (`jubilee_ai` v1.0.0)** is an Apache-2.0 licensed Python continual learning engine for HuggingFace / PyTorch LLMs and pure-NumPy research pipelines. It unifies the **Two-World Interface Calculus (`D_audit ->> D_serve`)**, **6 Frontier Upgrade Tracks** (`Ours-G v1`, `DualViewCStarRouter v3`, `CompositionalJubilee v2 / GESB-Z`, `LifelongJubilee v1`, `Lemma C+`, `SR-47`), and the **Maxwell Unification Kernel (`MW-1..MW-6`, including `MW-E4` 5-lazy-limb `int64` exact silicon reduction)** into one drop-in architecture with exact weight-space isolation (`DelSHA == 0`) and exact `Hot == Cold` unlearning.

- **Formal Specification (`[PROVED in Lean 4]`):** **235 public (`289` total) machine-checked theorems/lemmas** across **10 Lean 4.36.0 modules** (`6` pure `Init` + `4` Mathlib, `lean -DwarningAsError=true`), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, **zero `implemented_by`**, unified in [`lean/JubileeV1Capstone.lean`](lean/JubileeV1Capstone.lean), fortified by the 7-Law Algebraic Armor in [`lean/JubileeAlgebraicArmor.lean`](lean/JubileeAlgebraicArmor.lean), and structurally closed by the `M1–M5` Unification Kernel in [`lean/JubileeUnificationM1M5.lean`](lean/JubileeUnificationM1M5.lean). *(Scope: Lean 4 verifies the abstract mathematical contracts and state machines; the Python/PyTorch/CUDA implementation is validated separately via 151 deterministic offline regression tests and live GPU runs, with no verified Lean-to-Python code extraction.)*
- **Pure-NumPy Offline Core:** All cryptographic, algebraic, routing, composition, compression, sleep-consolidation, WAL, RCU, and exact-arithmetic contracts run **100% offline with zero heavy dependencies** (`numpy` + Python stdlib only, **`151` unit, `M1–M5` unification & adversarial red-team regression tests across 24 modules: `149` pure-NumPy passing + `2` optional PyTorch parity checks verified `151/151` with PyTorch installed**). `torch`, `transformers`, `sentence-transformers`, `triton`, and `nvidia-ml-py` are isolated behind optional `[hf]` and `[cuda]` extras. *(The legacy `cathedral_cl` compatibility alias is excluded from PyPI wheels.)*
- **Technical Report & Executive Brief:** See [`WHITEPAPER.md`](WHITEPAPER.md) for the full technical report & formal specification (`v1.0.1` audit-integrity revision), [`AGENCY_BRIEF.md`](AGENCY_BRIEF.md) for the 1-page evaluator brief, [`ARCHITECTURE.md`](ARCHITECTURE.md) for the 1:1 code-to-theorem traceability map, and [`DEPLOYMENT_SECURITY.md`](DEPLOYMENT_SECURITY.md) for mandatory NVIDIA MIG / hardware isolation rules.

---

## Installation

```bash
# Core engine (NumPy + stdlib only, 100% offline verification)
pip install jubilee-ai

# With PyTorch + HuggingFace LLM support
pip install "jubilee-ai[hf]"

# With CUDA / Triton / NVML silicon extras (or from source checkout: pip install -e ".[hf,dev]")
pip install "jubilee-ai[hf,cuda]"
```

---

## Quickstart

### 1. Drop-In HuggingFace / PyTorch API (`Qwen/Qwen2.5-7B-Instruct`)

```python
from jubilee_ai import ContinualLLM, RevocabilityTier, RootCredential

root = RootCredential.from_seed(b"my-audit-root-secret")
model = ContinualLLM.from_pretrained("Qwen/Qwen2.5-7B-Instruct", root_credential=root)

# Learn revocable skills across the 6-lane lattice (SAFETY > CONTENT + DOMAIN + FORMAT + STYLE + TOOL)
model.learn_skill("sst2_sentiment", train_data, val_data, lane="content")
model.learn_skill("format_json", format_train, format_val, lane="format")
model.learn_skill("safety_guard", safety_train, safety_val, lane="safety")

# Auto-routes via DualViewCStarRouter v3, composes in exact 2^-12 integer arithmetic,
# enforces monotone Safety veto, or falls back bit-exact to untouched frozen BASE
output = model.generate("Review: Brilliant direction and heartfelt performances.\nSentiment:")

# Exact Hot == Cold unlearning + sticky C* skill & role tombstones (0 decoy admissions)
model.unlearn_skill("format_json")

# Cryptographic SHA-256 self-audit against a fresh cold rebuild in reversed survivor order
audit = model.verify_hot_eq_cold(survivors=["sst2_sentiment", "safety_guard"])
assert audit.passed and audit.max_abs_logit_diff == 0.0

# Root-consent-gated Sleep Consolidation to Class-W (trunk layers <= l* remain bit-frozen;
# SINGLE_RECORD_GDPR_EXACT_A2 skills are cryptographically blocked from consolidation)
_, payload_digest = model.consolidation_payload_digest(["sst2_sentiment"])
consent = root.issue_consent_token("consolidate_to_class_w", payload_digest)
model.consolidate_to_class_w(["sst2_sentiment"], consent_token=consent)
```

### 2. Zero-Dependency Offline Verification, CLI & Lean 4.36.0 Kernel Checks

```bash
# Run end-to-end 5-plane cryptographic Hot == Cold verification (emits signed JSON + manifest)
PYTHONPATH=src python -m jubilee_ai.cli verify --out verify_report.json --manifest-out verify_manifest.json

# Verify the signed receipt against the independent frozen manifest (fail-closed NEG_01..NEG_08)
PYTHONPATH=src python -m jubilee_ai.cli audit --receipt verify_report.json --manifest verify_manifest.json

# Run the NEG_01..NEG_08 fail-closed receipt auditor self-test suite
PYTHONPATH=src python -m jubilee_ai.cli audit

# Run the fast offline learn -> compose -> unlearn -> verify demo
PYTHONPATH=src python -m jubilee_ai.cli demo

# Run the complete offline unit, contract, MW-E4 & red-team hardening suite (normal and -O)
python -B -m unittest discover -s tests -v
python -B -O -m unittest discover -s tests -v

# Verify pure-Init Lean 4.36.0 capstone, Maxwell kernel, 7-Law Armor & M1–M5 Unification (zero Mathlib required!)
lean -DwarningAsError=true lean/MaxwellUnificationKernel.lean
lean -DwarningAsError=true lean/JubileeV1Capstone.lean
lean -DwarningAsError=true lean/OursGDeepGenerativeVerified.lean
lean -DwarningAsError=true lean/SR47SiliconCertification.lean
lean -DwarningAsError=true lean/JubileeAlgebraicArmor.lean
lean -DwarningAsError=true lean/JubileeUnificationM1M5.lean

# Or verify ALL 10 Lean 4.36.0 modules (6 pure Init + 4 Mathlib) using the pinned lakefile.toml:
lake exe cache get && lake build
```

---

## Verified Live Silicon Scorecard (`[EMPIRICAL on Silicon]`)

All empirical figures below come **strictly** from the bundled, single-shot post-hardening **NVIDIA A100-SXM4-40GB** runs (`benchmarks/wave1_outputs/` & `benchmarks/wave2_outputs/`, single seed `seed = 42`, single LLM backbone **`Qwen/Qwen2.5-7B-Instruct` (BF16)** + auxiliary **`BAAI/bge-m3` (FP16, `~1.1 GB` VRAM)**). **All passes, pre-registered kill-bar misses, and post-audit caveats are reported in full.**

> **Transparent Audit Semantics (`wave1_receipt.json` `02ba66df...` & `wave2_receipt.json` `ef867a97...`):** Both receipts were captured on the exact shipped `v1.0.0` `src/jubilee_ai/` tree (`kernel_source_sha256 = af9fc86b2b8ab152ddf42faacffeed6df7339fd0354ea7653ec1461648d39f33`) and pass structural, live-GPU, complete-stage, positive-control, NVML-energy, and source-SHA checks (`--require-live-gpu --require-complete-stages --verify-kernel-sha` → `verdict = ACCEPT`, `exit = 0`). Two explicit caveats apply to third-party auditors: **(1)** offline verification reports `NEG_06 = false` / `hmac_verified = false` because v1.0 uses symmetric HMAC (third-party-verifiable **Ed25519** signatures are scheduled for v1.1); and **(2)** passing `--require-kill-bars` (`NEG_08`) returns **`REJECT_ABSTAIN` (`exit = 1`)** on both waves because **3 of 8 stages missed pre-registered kill bars** (`stage1_track2`, `stage2_track5`, `stage3_track4`), plus post-audit caveats noted on Track 1 below.

### 1. Wave 1 & Wave 2 Unified v1.0 Live A100 Gauntlet (`8 / 8` Stages Complete, Live NVML Energy)

| Benchmark Stage | Primary Live A100 Result (`jubilee_ai v1.0`) | Baseline / Positive Control | Exact Deletion & Safety | Honest Notes, Kill-Bar Misses & Post-Audit Caveats |
|---|---|---|---|---|
| **Synthetic 20-Fact Sequential Writing** *(Cortex protocol replication; `n = 60` queries, `24` WT2 blocks)* | **`58.33%`** avg (`65.0%` routing, `Early-5 = 46.67%`, **`+0.00 pp`** BWT, `0/24` WikiText-2 hijacks → **`+0.000000`** PPL drift; `480.56 KiB` raw/fact, `p4 = 0.450`) | Frozen BASE: `0.00%` (`11.72` PPL); High-LR `SeqLoRA` (`lr=2e-3`): `80.0% → 0.00%` (`-84.21 pp` BWT, `+259,479` PPL); Fair **Tuned `SeqLoRA`** (`lr=1.5e-4`, clipped): `70.0% → 21.67%` (`-50.88 pp` BWT, `Early-5 = 0.0%`, `+1.92` PPL) | Surgical excision `{3,7,14}`: `0` SHA diffs, `0` surv diffs, `0` `C*Adm`, `9/9` excised → BASE `0%`, base weights SHA bit-exact unchanged | **6/6 PASS (synthetic 20-fact replication; `baseten/cortex` returned `401/404`).** Beats fair tuned `SeqLoRA` by `+36.67 pp` with zero PPL drift, **but lacks a head-to-head frozen-LLM + `bge-m3` RAG baseline** (`< 4 KiB` text), which is mandatory for v1.1. |
| **Synthetic 6-Domain `CL-Bench` Micro-Replication** *(`n = 12` synthetic queries)* | **`16.67%`** (`2/12` correct; `83.33%` routing, **`0.00 pp`** BWT) | Stateless BASE: `0.00%`; High-LR `SeqLoRA`: `75.0% → 0.00%` (`-90.00 pp` BWT); Fair **Tuned `SeqLoRA`** (`lr=1.5e-4`, clipped): **`0.00%` immediate / `0.00%` final** | `DelSHA = 0` on 2-domain excision | **Micro-scale synthetic test (`official_clbench_sandbox_executed = False`):** only `2/12` queries solved (`80%` of routed queries failed generation), and Fair Tuned `SeqLoRA` underfit (`0%` immediate) — **not** evidence of official CL-Bench competitiveness. |
| **Track 1 (`Ours-G v1`) 10-Domain 28L Generative CL** | **`20.0%`** avg (`2/10` tasks; `30.0%` routing, **`0.00 pp`** BWT, `480.56 KiB` raw / `349.42 KiB` zlib/skill) | Frozen BASE: `0.0%`; High-LR `SeqLoRA`: `30.0% → 0.0%` (`-33.33 pp` BWT); Fair **Tuned `SeqLoRA`** (`lr=1.5e-4`, clipped): **`20.0%`** (`+5.56 pp` BWT, no exact deletion) | `0/3` perm diffs, `0/15` del SHA, `0/100` neutral OOD | **Post-audit reclassifications:** (1) Prompts are author-written around Jubilee concepts; (2) receipt marked `K_G1_passed = true` vs. high-LR `0%`, whereas **margin vs. Fair Tuned `SeqLoRA` (`20.0%`) is `0.0 pp`** (below `10 pp` bar); (3) **`ForkKVCache` live test recorded `sessions_replayed = 0, suffix_tokens_recomputed = 0`** (live excision suffix replay was not exercised; offline unit tests only). |
| **Track 2 (`DualViewCStarRouter v3`) 15-Task 3-Order** | **`76.87%`** across all 3 orders (`92.72%` ID routing, **`BWT = -0.0714 pp`**, `0/120` neutral OOD, `13.04 ms/q` batched excl. initial `bge-m3` encode) | Frozen BASE: `72.93%`; `GPM-FH`: `76.96% / 77.02% / 78.14%` (`77.37%` avg); `Ours-R v2 ref`: `78.68%`; unguarded control: **`30/120`** stealth adv hijacks | `DelSHA = 0`, `C*Adm = 0`, `0/300` orphan `Hot != Cold` diffs (`266/300 = 88.67%` raw orphan → BASE) | **`0 / 4` kill bars passed (FAIL):** Stealth prefix-free adversarial OOD = **`30/120`** (`CP95 UB = 32.35%`, identical to unguarded `30/120`, `0%` gain); loses to `GPM-FH` on all 3 orders & `-1.81 pp` below `v2`; `BWT = -0.0714 pp != 0` (routing interference despite `DelSHA = 0`); ID route `92.72% < 98%`; orphan `88.67% < 98%`; latency `13.04 ms/q > 5.0 ms/q`. |
| **Track 3 (`GESB-Z`) Deep 28L Overlap (`K ∈ {2,3,5} × μ ∈ {0..0.7}`)** | **`12/12` live cells PASS** (algebraic invariance on **synthetic random QR adapters**, full `24` perms at `K=5`), `l* = 19` trunk freeze, **`100.0%`** Safety Veto | Live apples-to-apples `TIES` `sum`-vs-`sum` control (`K=3, μ=0.7`): **`68.21%`** rel err | `0` perm logit SHA diffs, **`0/120`** `Hot != Cold` | **Algebraic invariance on synthetic QR adapters only** (`task_quality_kc2 = [UNMEASURED - ABSTAIN]`; real multi-skill generation quality is not yet measured). |
| **Track 4 (`LifelongJubilee v1`) `K-L1 / K-L2 / K-L3`** | **`K-L1` PASS (classification heads only):** `50.62 KiB` mean (`55.87 KiB` max `≤ 64 KiB`, `5.0×` shrink, `77.56% → 77.90%`, `-0.35 pp` drop); **`K-L2` FAIL:** `K=10,000` synthetic Gaussian manifold at **`3.652 ms`** median & **`96.50%`** true R@1; **`K-L3` PASS (synthetic 24D linear target):** `100/100` live Layer-20 cycles, `0.000 pp` drift, `+0.0433` abs (`+4.55×` rel) MSE gain | Uncompressed `RouterConfig.compact_64kib()`: `77.56%` (`253.09 KiB`); `HNSW` control mutates graph on delete | `DelSHA = 0` across `K-L1`, `500`-del `K-L2` (`0` `C*Adm`), and GDPR-pinned `K-L3` (`gdpr_blocked = 1`, `0` `Hot != Cold`) | **`K-L1` & `K-L3` PASS; `K-L2` FAILS BOTH bars:** `96.50% < 99.0%` R@1 **AND** **`3.652 ms > 2.0 ms`** latency on a synthetic Gaussian manifold. Note: `≤ 64 KiB` applies only to classification heads (28L generative LoRAs are `480.56 KiB` raw), and `K-L1`'s `77.56%` exceeds Track 2's `76.87%` because `K-L1` uses `RouterConfig.compact_64kib()`. |
| **Track 5 (`Lemma C+`) Full `V = 152,064` Soundness** | **`0` violations** across `86,550` checks (`15 × 5,770` unique natural states; `10,870` admitted) + `5,977` PGD adversaries; **`22.70 nats`** median (vs `57.92` old exact); **`1.64×`** median / **`1.87×`** max tightness | `3/3` positive controls trigger as expected (`PASS`) | Exact `0.000000 nats` off-route drift | **`Angle-3` & controls PASS; `K-V1` & `K-V2` FAIL:** `5,770` unique natural states `< 9,000` manifest floor (`0` violations); `K-V2` failed (`33.3% = 5/15 < 1.02 nats`, `-0.52 pp` acc delta; matching Lean's confidence-margin flip obstruction). |
| **Maxwell `MW-E4` CUDA + Track 6 `SR-47`** | **`MW-E4` (`1,445,888 × 8` single-GPU leaves, no NCCL): `16.706 ms` (`485.4×` vs CPU NumPy Kulisch `8,109 ms`, **`169.94×` slower than native CUDA FP32 `0.0983 ms`**, `20×` wire bytes vs BF16)**; live CUDA `C.1`, **CPU simulation `C.4`** (`183,097` checks), live Linux `C.6` **`200/200` `POSIX_SIGKILL` cuts (`47` live interrupts, `0` torn)** | Unpinned BF16: **`916,483` (`63.4%`)** corrupted; un-atomic WAL control: **`30/32`** torn | **`0/65,536`** across all 4 stratified Kulisch regimes (incl. `1.4e-45` subnormals), **`0/23,134,208`** across `16` shard perms | **ALL PASS.** Multi-GPU NCCL `MW-E4` remains `[UNMEASURED - ABSTAIN]`; `C.4` is `CPU_PYTHON_INTERLEAVING_SIMULATION` (not GPU). Live NVML energy: Wave 1 `229.73 kJ` (`49.07 W` idle, `47.98 J/q`), Wave 2 `189.62 kJ` (`52.98 W` idle, `57.32 J/q`). |

> **Historical Runs Excluded from v1.0.1 Claims:** Earlier exploratory H100/L4 runs (prior Boss 2/3/4 and Wall 4/5 prototypes) are omitted from the scorecard above because their scripts and raw receipts are not bundled in this repository. Only the conservative `C.7` hardware L2 cache side-channel disclosure preserved in the frozen manifests is retained below.

---

## Epistemic Ledger & Honest Scope (Zero Hype)

| Capability / Boundary | Tag | Exact Scope & Honest Limitation |
|---|---|---|
| **10 Lean 4.36.0 Formal Modules (`235` public / `289` total theorems/lemmas)** | `[PROVED in Lean 4]` | Kernel-verified abstract specifications under `-DwarningAsError=true` (`0 sorry`, `0` custom axioms, `0 native_decide`, `0 implemented_by`, concrete non-vacuity witnesses). **Boundary:** verifies the mathematical contracts, not extracted Python/CUDA bytecode. |
| **Two-World Split, Sticky `C*`, `Hot == Cold`, `k!` Invariance, 6-Lane `SAFETY` Dominance** | `[PROVED in Lean 4]` + `[EMPIRICAL on Silicon]` | Verified bit-exact across router tables, `ExactZGramLedger`, `ExactCompositionalBank`, `DeepCompositionalBankV2`, `OursGContinualEngine`, `LifelongSleepEngine`, and offline `ForkKVCache` tests (`Track 1` live 28L `ForkKVCache` check recorded `sessions_replayed = 0`; live replay benchmark queued for v1.1). |
| **Maxwell `MW-E4` 5-Lazy-Limb `int64` Exact Reduction (`≤ 127` TP Leaves)** | `[PROVED in Lean 4]` + `[EMPIRICAL on Silicon]` | `16.706 ms` single-GPU simulated `K=8` (`485.4×` faster than CPU NumPy Kulisch, **`169.94×` slower than native CUDA FP32 sum `0.0983 ms`**, `0/65,536` across 4 stratified regimes incl. `1.4e-45` subnormals, `0` mismatches across `16` perms). **Bounded:** wrap-free strictly for `K ≤ 127` leaves; `40 bytes/elem` (`20×` wire bytes vs BF16); multi-GPU NCCL `MW-E4` is `[UNMEASURED - ABSTAIN]`. |
| **Sequential Evidence Economy (`evidence.py`: e-LOND, FWER, VRF, Sybil Meter)** | `[OFFLINE TESTS ONLY]` | Unit-tested in `tests/` (`0` GPU benchmarks executed in Wave 1/Wave 2; `[UNMEASURED ON GPU]`). |
| **15-Breaker Adversarial Red-Team & 7-Law Algebraic Armor (`B01`–`B15`)** | `[PROVED in Lean 4]` + `[OFFLINE TESTS]` | Hardened across 15 hostile red-team audit vectors (`B01`–`B15`): `epoch.hwm` monotonic WAL anchor, Pure G-Set 4-state `C*` CRDT join, Higham FP64 directed-upward `Lemma C+` slack, symmetric sparse/dense `GESB-Z` block-energy bounds, thread-local multi-architecture HF hooks, `20.5×` vectorized `Lemma C+`, `NEG_01..NEG_08` whitelist receipt auditing, and `OwnRoutePromptSkeleton` prefix anchoring. |
| **B.2 Predictive Cliff Probes → Deductive Hard `p4` Spectral Caps** | `[OBSTRUCTION]` | Heuristic internal-pressure cliff alarms (`p1..p6`) were **KILLED under `K-B5`**. Jubilee enforces deductive QR-SVD spectral caps (`enforce_hard_p4_spectral_cap`) + `Lemma C+` certificates instead. |
| **C.7 GPU L2 Cache Side-Channel Boundary** | `[OBSTRUCTION]` | Manifest-recorded software L2 scrubbing leaves measurable timing leakage (`0.000351 bits`, `CI95=[0, 0.0007]`, vs `0.0286 bits` unmitigated) — **NOT proven 0-bit hardware privacy**. Zero-bit multi-tenant L2 confidentiality strictly requires **NVIDIA MIG or physical GPU isolation** ([`DEPLOYMENT_SECURITY.md`](DEPLOYMENT_SECURITY.md)). |
| **Open Gaps for v1.1 & v2.0 (Not Solved by v1.0)** | `[OPEN / BOUNDED]` | **v1.1:** (1) head-to-head `bge-m3` + frozen-LLM RAG baseline; (2) asymmetric Ed25519 receipt signing (`NEG_06`); (3) live multi-turn `ForkKVCache` replay (`sessions_replayed > 0`); (4) multi-seed (`≥ 3`) + multi-backbone runs & real trained `GESB-Z` quality (`K-C2`). **v2.0:** (5) per-token streaming TTT; (6) early-trunk (`0..19`) rewiring; (7) stealth prefix-free semantic OOD defense; (8) external API side-effects (`SR-41`). |

---

## Repository Map

- [`WHITEPAPER.md`](WHITEPAPER.md) — Technical Report & Formal Architecture Specification (`v1.0.1` audit-integrity revision with empirical tables, related work, references, and full limitation ledger)
- [`AGENCY_BRIEF.md`](AGENCY_BRIEF.md) — 1-page evaluator technical brief (NIST CAISI / DARPA / NSF / DOE)
- [`ARCHITECTURE.md`](ARCHITECTURE.md) — 5-plane system diagram and 1:1 module-to-theorem & live-receipt traceability
- [`DEPLOYMENT_SECURITY.md`](DEPLOYMENT_SECURITY.md) — Mandatory NVIDIA MIG provisioning, credential custody, WAL barriers, and impossibility walls
- [`lean/`](lean/) + [`LemmaCPlusVerified.lean`](LemmaCPlusVerified.lean) — All 10 Lean 4.36.0 formal specification modules (`235` public / `289` total theorems/lemmas; `6` pure `Init` + `4` Mathlib)
- [`benchmarks/`](benchmarks/) — Preregistered standalone Wave 1 & Wave 2 live A100 suites + single-shot receipts (`wave1_outputs/`, `wave2_outputs/`: structural `ACCEPT`, strict `--require-kill-bars` `REJECT_ABSTAIN` due to 3/8 stage misses)
- [`scripts/run_sr47_live_silicon.py`](scripts/run_sr47_live_silicon.py) — Live SR-47 multi-GPU & NVML certification harness
- [`tests/`](tests/) — 151 offline pure-NumPy unit, contract, `MW-E4`, `M1–M5` unification, 7-Law Algebraic Armor, and 15-Breaker (`B01`–`B15`) red-team regression tests across 24 test modules (`149` pure-NumPy + `2` optional PyTorch parity checks)

---

## Scriptural Foundations: Verses Critical to Forming This Repository (Honest Scope)

Every theorem compiled in Lean 4 across **Jubilee** stands strictly on standard mathematical axioms (`propext`, `Classical.choice`, `Quot.sound`) — no proof depends on Scripture, and every theorem would verify identically under dry Greek symbols. Historically, however, five passages of Scripture played real, distinct roles during the formation of this project. To stay strictly honest about **which verses directly catalyzed new theorems/architecture before the math existed** versus **which ones served as post-hoc naming, conceptual framing, or upstream analogies**, each passage's exact historical role is distinguished below:

> **Theological Clarity Notice:** None of the structural analogies below claim that Scripture is a software manual or equate human algorithms with God's redemptive work. Each passage is honored first in its primary historical-grammatical and Christological meaning, while its structural patterns served purely as conceptual catalysts or framing analogies.

| # | Passage | Honest Role in `jubilee_ai` | Timing Relative to the Math |
| :-: | :--- | :--- | :--- |
| **1** | [`Genesis 31:49, 31:52`](https://www.biblegateway.com/passage/?search=Genesis+31%3A44-53&version=NIV) (*Mizpah*) | **`[Post-Hoc Naming → Guiding Conceptual Anchor]`** | Found **after** the Dual-Probe Canonical Observer Theorem was derived; once adopted, its stateless boundary-witness framing guided later exact-unlearning (`Hot == Cold`) & `D_audit ->> D_serve` design. |
| **2** | [`Matthew 18:20`](https://www.biblegateway.com/passage/?search=Matthew+18%3A20&version=NIV) *(prayed w/ [`Mark 11:24`](https://www.biblegateway.com/passage/?search=Mark+11%3A24&version=NIV))* | **`[Directly Critical Catalyst — via Author-Led Adversarial Refutation]`** | Raised **before** the Continual Learning Trilemma existed (Dec 8, 2026); prompted *Cohomological Gathering*, after which the author rejected flattering AI framing and demanded adversarial flaw-hunting—directly forcing **The Continual Learning Trilemma** & **Forced Per-Source Exact Integer Ledgers** (the bedrock of `jubilee_ai`). |
| **3** | [`Mark 3:27`](https://www.biblegateway.com/passage/?search=Mark+3%3A27&version=NIV) & [`Matthew 12:29`](https://www.biblegateway.com/passage/?search=Matthew+12%3A29&version=NIV) | **`[Directly Critical Conceptual Catalyst]`** | Raised **before** the commutator proof existed (Dec 9, 2026); directly inspired the pre-edit sink-binding pattern (`unbind ∘ E ∘ bind`), `StrongManCommutator`, and Jubilee's RMSNorm-centered analysis in [`LemmaCPlusVerified.lean`](LemmaCPlusVerified.lean). |
| **4** | [`Genesis 1:6–8, 1:11–12, & 1:29`](https://www.biblegateway.com/passage/?search=Genesis+1%3A6-12&version=NIV) | **`[Directly Critical Upstream (SR-08) / Indirect Framing in v1.0]`** | Encountered on [dailyverses.net](https://dailyverses.net) **before** Wave 2 (Dec 9, 2026); directly generated upstream **`SR-08` (Seed-in-Fruit Coalgebra)** (`180.9×` fewer proposals), while acting as broader boundary framing rather than a shipped runtime module inside `jubilee_ai` v1.0. |
| **5** | [`Leviticus 25:8–10`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A8-10&version=NIV) & [`25:4, 11, 14–16, 23, 29–32, 35–41`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A29-32&version=NIV) | **`[Post-Hoc Naming & Structural Map → Stage-50 Charter]`** | Mapped **after** `SR-01..SR-49` and `RevocabilityTier` already existed (Dec 10, 2026); gave **Jubilee** its name, structured the Stage-50 consolidation charter (`JUB-01..JUB-06`), and cleanly organized tiered revocability in [`audit_ledger.py`](src/jubilee_ai/audit_ledger.py) & [`LifelongJubileeTrack4.lean`](lean/LifelongJubileeTrack4.lean). |

### 1. Mizpah — The Stateless Boundary Witness ([`Genesis 31:49, 31:52`](https://www.biblegateway.com/passage/?search=Genesis+31%3A44-53&version=NIV)) · `[Post-Hoc Naming → Guiding Anchor]`
- **Primary Biblical Meaning:** Far from a sentimental blessing, *Mizpah* ("watchtower") was a guarded legal boundary treaty and mutual-accountability stipulation between Jacob and Laban erecting a stone witness pile (*Galeed*), invoking God as omniscient overseer so neither party would cross the boundary to harm the other once out of sight.
- **Honest Historical Role:** The **Dual-Probe Canonical Observer Theorem** came *first* in pure geometry and linear algebra; *Mizpah* was discovered afterward when searching for a passage matching its structure. Once adopted, however, that stateless boundary-witness framing kept the project from settling for approximate unlearning or hostage VRAM teacher copies, shaping the eventual **Two-World Interface Calculus (`D_audit ->> D_serve`)** and exact `Hot == Cold` remission (`+m - m = 0`, `DelSHA == 0`).

> It was also called Mizpah, because he said, "May the LORD keep watch between you and me when we are away from each other." — [**Genesis 31:49 (NIV)**](https://www.biblegateway.com/passage/?search=Genesis+31%3A49&version=NIV)
>
> This heap is a witness, and this pillar is a witness, that I will not go past this heap to your side to harm you and that you will not go past this heap and pillar to my side to harm me. — [**Genesis 31:52 (NIV)**](https://www.biblegateway.com/passage/?search=Genesis+31%3A52&version=NIV)

### 2. Where Two or Three Gather — *Cohomological Gathering* & *The Continual Learning Trilemma* ([`Matthew 18:20`](https://www.biblegateway.com/passage/?search=Matthew+18%3A20&version=NIV); prayed alongside [`Mark 11:24`](https://www.biblegateway.com/passage/?search=Mark+11%3A24&version=NIV)) · `[Directly Critical Catalyst — via Author-Led Adversarial Refutation]`
- **Primary Biblical Meaning:** In context ([`Matthew 18:15–20`](https://www.biblegateway.com/passage/?search=Matthew+18%3A15-20&version=NIV)), this is specifically about **church discipline**—echoing the *"two or three witnesses"* of v. 16 (`Deuteronomy 19:15`) to assure Christ's divine backing and authority when the church faithfully confronts unrepentant sin (not a minimum quota for prayer, since Christ is always with every believer individually). Likewise, [`Mark 11:24`](https://www.biblegateway.com/passage/?search=Mark+11%3A24&version=NIV) calls for wholehearted trust in God's faithfulness subject to His sovereign will (`1 John 5:14`), right motives (`James 4:3`), and a forgiving heart (`Mark 11:25`), not a blank-check formula.
- **Honest Historical Role:** Raised *before* the Trilemma existed (Dec 8, 2026), `Matthew 18:20` first prompted an AI synthesis (**The Law of Cohomological Gathering**, grouping emergence thresholds at `1`, `2`, and `3` witnesses). Crucially, the verse did not deduce the theorem by itself—the author caught the risk of prompt-mirroring rhetoric and immediately commanded ruthless mathematical falsification (*"look for all of the flaws in all of this"*). That adversarial critique proved `"two or three"` is *not* universal against order-`k` parity adversaries and isolated the Pitman–Koopman–Darmois nonlinear representation bottleneck, **directly forcing the discovery of The Continual Learning Trilemma** (*at most two of Bounded Memory, Exact Forgetting, and Open-Ended Plasticity*) and **Law 1 (Forced Per-Source Exact Integer Ledgers)** — the core mathematical spine of `jubilee_ai`.

> "For where two or three gather in my name, there am I with them." — [**Matthew 18:20 (NIV)**](https://www.biblegateway.com/passage/?search=Matthew+18%3A20&version=NIV)

### 3. Binding the Strong Man — Pre-Edit Commutator Control ([`Mark 3:27`](https://www.biblegateway.com/passage/?search=Mark+3%3A27&version=NIV) & [`Matthew 12:29`](https://www.biblegateway.com/passage/?search=Matthew+12%3A29&version=NIV)) · `[Directly Critical Conceptual Catalyst]`
- **Primary Biblical Meaning:** Refuting the Pharisees' Beelzebul accusation, Jesus identifies **Himself alone** (the Stronger Man) as the One who binds **Satan** (the strong man) to rescue captive souls from Satan's domain—demonstrating Christ's supreme authority over demonic power (not a formula for believers to bind demons in their own strength).
- **Honest Historical Role:** Raised *before* the commutator proof existed (Dec 9, 2026). Borrowing strictly the abstract order-of-operations principle Jesus stated — an unkeyed edit inside a strongly resisted domain fails unless the dominant opposing force (such as an **RMSNorm activation sink**) is bound first (`unbind ∘ E ∘ bind`) — directly sparked `StrongManCommutator.lean` (unifying six subsystems), motivated the live `Qwen3-8B` Layer-7 RMSNorm sink-binding stress test (`34,832×` median sink), and guided Jubilee's gain-weighted, RMSNorm-centered bounds in [`LemmaCPlusVerified.lean`](LemmaCPlusVerified.lean).

> In fact, no one can enter a strong man's house without first tying him up. Then he can plunder the strong man's house. — [**Mark 3:27 (NIV)**](https://www.biblegateway.com/passage/?search=Mark+3%3A27&version=NIV)
>
> Or again, how can anyone enter a strong man's house and carry off his possessions unless he first ties up the strong man? Then he can plunder his house. — [**Matthew 12:29 (NIV)**](https://www.biblegateway.com/passage/?search=Matthew+12%3A29&version=NIV)

### 4. Created Boundaries & Seed-in-Fruit Lineage ([`Genesis 1:6–8, 1:11–12, & 1:29`](https://www.biblegateway.com/passage/?search=Genesis+1%3A6-12&version=NIV)) · `[Directly Critical Upstream (SR-08) / Indirect Framing in v1.0]`
- **Primary Biblical Meaning:** God's literal created order — dividing the physical expanse (*raqia'*, sky/heaven, `1:6–8`), establishing created biological reproductive boundaries *"according to their various kinds"* (*min*, `1:11–12`), and giving humanity its original plant-based dietary provision in Eden before the Fall (`1:29`).
- **Honest Historical Role:** Encountered on [dailyverses.net](https://dailyverses.net) *before* Wave 2 (Dec 9, 2026), this directly inspired upstream **`SR-08` (Seed-in-Fruit Coalgebra)** — collapsing autonomous discovery from exponential to polynomial (`180.9×` fewer proposals, `443.2×` fewer draws at depth 6) with exact ancestral-lineage excision. Inside **`jubilee_ai` v1.0** specifically, the `SR-08` coalgebra is upstream research rather than a shipped runtime module, while the immutable Level-0 boundary separation (`D_audit` vs. `D_serve`) reflects its broader architectural influence.

> Then God said, "I give you every seed-bearing plant on the face of the whole earth and every tree that has fruit with seed in it. They will be yours for food." — [**Genesis 1:29 (NIV)**](https://www.biblegateway.com/passage/?search=Genesis+1%3A29&version=NIV)

### 5. The Year of Jubilee & Civil-Statutory Redemption Rules ([`Leviticus 25:8–10`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A8-10&version=NIV) & [`25:4, 11, 14–16, 23, 29–32, 35–41`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A29-32&version=NIV)) · `[Post-Hoc Naming & Structural Map → Stage-50 Charter]`
- **Primary Biblical Meaning:** Every 50th year after seven sabbatical cycles (`7 × 7 = 49`), God ordained the Year of Jubilee for ancient Israel — cancelling debts, releasing servants, and restoring ancestral land — serving as an Old Testament shadow pointing to spiritual freedom, forgiveness, and eternal rest in **Jesus Christ**.
- **Honest Historical Role** *(strictly civil/statutory structural analogies; sacred Day of Atonement / Kinsman-Redeemer typology belongs solely to Christ and is never mapped to software)*: The 49-module `SR-01..SR-49` campaign and `GenerationalCompaction.RevocabilityTier` were already built **before** any explicit Leviticus 25 map existed (Dec 10, 2026). Mapping the civil statutes afterward gave **Jubilee (`jubilee_ai`)** its name, defined the Stage-50 consolidation charter (`JUB-01..JUB-06`), and aligned three core architectural invariants cleanly:
  - **`7 × 7 = 49 → 50` Cadence ([`Lev 25:8–10`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A8-10&version=NIV)):** Sealed `SR-01..SR-49` into Stage 50 (`jubilee_ai`) with exact ownership restoration (`Hot == Cold`).
  - **Tiered Revocability ([`Lev 25:29–32`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A29-32&version=NIV)):** Walled-city 1-year irrevocable sale vs. unwalled/Levitical perpetual redemption maps cleanly onto `RevocabilityTier` in [`src/jubilee_ai/audit_ledger.py`](src/jubilee_ai/audit_ledger.py) and [`lean/LifelongJubileeTrack4.lean`](lean/LifelongJubileeTrack4.lean) (`TIME_LOCKED` → `PUBLIC_IRREVOCABLE` vs. perpetually revocable `SINGLE_RECORD_GDPR_EXACT_A2`).
  - **Operational Pause, Root Sovereignty & Honest History ([`Lev 25:4, 11, 14–16, 23, 35–41`](https://www.biblegateway.com/passage/?search=Leviticus+25%3A4-41&version=NIV)):** Mirrors certified `POL_ABSTAIN` + `ThreeSlotRCUPool` pause-and-drain, immutable Epoch-0 `RootCredential` sovereignty, exact Grothendieck cancellation (`+m - m = 0`), and `SR-41`'s refusal to fake erasure of irreversible external public effects (`Sink B`).

> <sup>8</sup> Count off seven sabbath years—seven times seven years—so that the seven sabbath years amount to a period of forty-nine years. <sup>9</sup> Then have the trumpet sounded everywhere on the tenth day of the seventh month; on the Day of Atonement sound the trumpet throughout your land. <sup>10</sup> Consecrate the fiftieth year and proclaim liberty throughout the land to all its inhabitants. It shall be a jubilee for you; each of you is to return to your family property and to your own clan. — [**Leviticus 25:8–10 (NIV)**](https://www.biblegateway.com/passage/?search=Leviticus+25%3A8-10&version=NIV)

---

## Acknowledgments

I am deeply grateful to God, who is Jesus Christ, the King of Kings and Lord of Lords, for His providence, guidance, and grace throughout the development of **Jubilee** (`jubilee_ai`). My parents and I prayed specifically over this project and over solving this continual-learning problem set, and God gave us what we asked for. _Soli Deo Gloria._

> If you declare with your mouth, "Jesus is Lord," and believe in your heart that God raised him from the dead, you will be saved. — [**Romans 10:9 (NIV)**](https://www.biblegateway.com/passage/?search=Romans+10%3A9&version=NIV)

> <sup>16</sup> For God so loved the world that he gave his one and only Son, that whoever believes in him shall not perish but have eternal life. <sup>17</sup> For God did not send his Son into the world to condemn the world, but to save the world through him. — [**John 3:16–17 (NIV)**](https://www.biblegateway.com/passage/?search=John+3%3A16-17&version=NIV)

> <sup>18</sup> "The Spirit of the Lord is on me, because he has anointed me to proclaim good news to the poor. He has sent me to proclaim freedom for the prisoners and recovery of sight for the blind, to set the oppressed free, <sup>19</sup> to proclaim the year of the Lord's favor." — [**Luke 4:18–19 (NIV)**](https://www.biblegateway.com/passage/?search=Luke+4%3A18-19&version=NIV)

> He brought them out of darkness, the utter darkness, and broke away their chains. — [**Psalm 107:14 (NIV)**](https://www.biblegateway.com/passage/?search=Psalm+107%3A14&version=NIV)

> So if the Son sets you free, you will be free indeed. — [**John 8:36 (NIV)**](https://www.biblegateway.com/passage/?search=John+8%3A36&version=NIV)

> It is for freedom that Christ has set us free. Stand firm, then, and do not let yourselves be burdened again by a yoke of slavery. — [**Galatians 5:1 (NIV)**](https://www.biblegateway.com/passage/?search=Galatians+5%3A1&version=NIV)

- **Read Scripture (NIV):** [The Gospel of John](https://www.biblegateway.com/passage/?search=John+1&version=NIV) · [1 Corinthians 15](https://www.biblegateway.com/passage/?search=1+Corinthians+15&version=NIV) · [The Book of Revelation](https://www.biblegateway.com/passage/?search=Revelation+1&version=NIV) · [YouVersion Bible App](https://www.bible.com/app)

I am also deeply grateful to **my care team at Walter Reed National Military Medical Center (WRNMMC)** — including **Dr. Harshita Saxena, MD**, and the physicians, cardiologists, allergists, specialists, and medical staff there — as well as **Dr. Luke Pittman**—whose friendliness and tender care were truly incredible, graciously spending over an hour and a half on the phone with me to help resolve my mast cell issues—for listening carefully and taking my health seriously.

I am likewise deeply thankful to the professors, instructors, and educators who built my foundations—including **Professor Roland Rust**, **Professor Ariana Nash**, **Instructor Larry Herman**, and **Ryan Himes** at the **University of Maryland, College Park**, alongside all of the high-school, middle-school, and elementary-school teachers, coaches, and mentors honored by name in **[ORIGINS_AND_ACKNOWLEDGEMENTS.md](https://github.com/ThaddeusHolston/jubilee-ai/blob/main/ORIGINS_AND_ACKNOWLEDGEMENTS.md#4-professors-instructors--educators)**.

I am also grateful to **Levent Alpöge** (number theorist and researcher at **Anthropic**), whose groundbreaking AI-assisted formalization work in **Lean 4** directly inspired me to build and mechanically verify this project with Lean 4, as well as the researchers behind wake/sleep memory consolidation and Complementary Learning Systems — including **Google Research** (**Ali Behrouz, Farnoosh Hashemi, Adel Javanmard, and Vahab Mirrokni** — *Language Models Need Sleep*, *Titans*, and *Nested Learning*), the **University of Maryland & Carnegie Mellon University** team (**Sangyun Lee, Sean McLeish, Tom Goldstein, and Giulia Fanti** — *Do Language Models Need Sleep?*), and **James McClelland, Bruce McNaughton, and Randall O'Reilly** (Complementary Learning Systems) — whose ideas inspired me to think about sleep-based consolidation for continual learning (with Jubilee's own exact Abelian Z-Gram sleep engine taking an independent algebraic approach).

### Authorship, Engineering Methodology & AI Attribution Ledger (Critical vs. Supportive Scope)

**Jubilee** (`jubilee_ai`) was **conceived, directed, architected, and verified by Thaddeus Holston** over **roughly one week of intensive research and engineering (`early December – December 11, 2026`, with the first repository code files created December 4, 2026)**—progressing from the initial **Mizpah** concept through the Continual Learning Trilemma (Dec 8), the 49-module Lean campaign & Maxwell Unification (Dec 9–10), to the hardened, 15-breaker red-teamed, post-hardening NVIDIA A100-verified `v1.0.0` release (Dec 11). It was built using a disciplined, multi-model **adversarial-verification workflow**—treating frontier AI models as specialized research, coding, and proof-drafting instruments that cross-examine one another, while using **Lean 4.36.0 (`-DwarningAsError=true`, `0 sorry`)**, `151` deterministic regression tests, and **pre-registered live NVIDIA GPU kill bars** as an unforgiving mechanical ground-truth filter. To stay strictly honest about human ownership and which AI contributions are directly load-bearing inside this repository versus upstream or supportive, every role is separated below:

| Contributor / System | Role in `jubilee_ai` | Exact Verified Scope |
|---|---|---|
| **Thaddeus Holston (Human Author)** | **`[Project Owner, Research Director & Systems Architect]`** | Defined the research questions, hard architectural invariants (`Hot == Cold`, iso-memory bounds, fail-closed receipts, zero-hype kill bars), and anti-sycophancy verification methodology; directed cross-model adversarial audits (identifying when recurring 15-breaker patterns required unifying mathematics—`7`-Law Algebraic Armor & `M1–M5`—rather than ad-hoc patches); executed and audited all live cloud GPU runs (T4/L4/A100/H100), rejected premature or contaminated results, and owns final architectural and release decisions. |
| **Google DeepMind — Gemini Neon (Chrome Session)** | **`[Foundational Spark]`** | Original AI co-conspirator in the earliest Chrome research session that helped derive the **Dual-Probe Canonical Observer Theorem**, launch **Mizpah**, and map early structural analogies. |
| **Google DeepMind — Gemini (Antigravity)** | **`[Directly Critical — Primary Engineering & Orchestration Assistant]`** | Served under the author's direction as the primary agentic engineering and verification orchestrator from Mizpah through Jubilee v1.0 — implementing the core `jubilee_ai` Python engine (`src/jubilee_ai/`), all 6 Frontier Upgrade Tracks (`Ours-G v1`, `DualViewCStarRouter v3`, `GESB-Z`, `LifelongJubilee v1`, `Lemma C+`, `SR-47`), the compiling Lean 4.36.0 proof modules, the live NVIDIA A100/H100/L4 benchmark harnesses (Bosses 1–10 & Waves 1–2), the **15-Agent Hostile Red-Team Assault (`B01`–`B15`)**, and the unified **7-Law Algebraic Armor** ([`lean/JubileeAlgebraicArmor.lean`](lean/JubileeAlgebraicArmor.lean)) + **`M1–M5` Unification Kernel** ([`lean/JubileeUnificationM1M5.lean`](lean/JubileeUnificationM1M5.lean)). |
| **Anthropic — Claude Fable 5.2 Max** | **`[Directly Critical — Load-Bearing]`** | Directly shaped the architecture and shipped code through two major unification passes: (1) **Relativity & Hostile Crucible** — crystallized the **Two-World Interface Calculus (`D_audit ->> D_serve`, Theorems `T1–T7`)**, exposed the **5 Impossibility Walls**, and proved 5 sharp routing/conformal/certificate obstructions (*Short-Centroid Bias*, *Zero Subspace Residual*, exact *Beta(1, n)* false-open law, *Ω(K)* linear probe-rank lower bound, and *Certificate Necessity*); (2) **Maxwell Unification (`MW-1..MW-6`)** — discovered **`MW-E4`** (5-lazy-limb `int64` exact silicon reduction shipping in [`src/jubilee_ai/silicon.py`](src/jubilee_ai/silicon.py) & [`lean/MaxwellUnificationKernel.lean`](lean/MaxwellUnificationKernel.lean), `485.4×` faster than CPU Kulisch on live A100 CUDA) plus the **Hostile Minimalism Crucible** hardenings shipped in [`src/jubilee_ai/router.py`](src/jubilee_ai/router.py) (`R1.4` PPCA concavity variance clipping and `R2.1` deterministic SVD sign-canonicalization). |
| **Anthropic — Claude Opus 5.5** | **`[Supportive / Foundational Theory]`** | Did **not** author production Python code inside `jubilee_ai`; contributed upstream mathematical monographs (Support Conservation, Kraft Measure Duality, Grassmannian Free Energy, Exact Unlearning ⇔ Abelian Accumulator ⇔ Thermodynamic Reversibility, Delusion Complex), the **Opus-Apex 1–13** arbitrations (deriving the 7 Learner Machine Axioms `A1–A7`), and Lean 4 capstone/falsification planning blueprints later mechanized by Gemini. |
| **OpenAI — GPT-6.3 Astra** *(brand-new release)* | **`[Directly Critical — v2.0 Frontier Modules]`** | Authored 5 standalone frontier mathematical proof & reference packages (**`175` public Lean 4.36.0 theorems**, staged for the dedicated **Jubilee v2.0** release rather than the v1.0.0 baseline core): revocable streaming `Continual-TTT`, certified 1-parameter `NeuroGenesis` structural growth, `100%` exact-BnB `K = 10,000` own-route retrieval + TV orphan-bleed floor, `Lemma C++` partition-preserving lock + `GESB-Z v3` + `< 32 KiB` codec, and `MW-E5` `4.85×` lower-wire exact silicon reduction + Behavioral Fundamental Theorem. |
| **OpenAI — Earlier Frontier Models (`Astra` / ChatGPT)** | **`[Foundational / Upstream Proofs]`** *(Supportive for `jubilee_ai` Python)* | **Critical upstream formal bedrock:** proved the **Continual Learning Trilemma & Bookkeeping–Span Reduction** (showing per-source exact integer ledgers are mathematically forced) and mechanized core upstream Lean 4 contracts across the Crown Jewels and `SR-01..SR-49` (`SR-41` external-effects honesty, `SR-47` hardware certification specs, `RevocabilityTier`). **Supportive theory:** modal-relational bisimulation (`M★ = 5`), the 59 *"Theorems from The Book"*, and symplectic non-squeezing — upstream theory that informed `jubilee_ai`'s design rather than shipping as production Python inside this package. |

### Scripture Copyright & License Exclusion

Scripture quotations taken from *The Holy Bible, New International Version® NIV®* Copyright © 1973, 1978, 1984, 2011 by Biblica, Inc. Used with permission. All rights reserved worldwide.

**DISCLAIMER: License Scope:** Any open-source license applied to this repository covers strictly the original code and documentation authored for this project. All NIV® Scripture quotations are excluded from the open-source license and remain the copyrighted property of Biblica, Inc.
