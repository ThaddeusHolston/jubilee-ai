# AGENTS.md — Jubilee AI (`jubilee_ai` v1.0.0)

Repository instructions for autonomous coding agents working in `boss6_open_source_engine` (`jubilee-ai`). Follow these commands, invariants, and verification gates strictly before declaring any change complete.

---

## 1. Project Overview

**Jubilee (`jubilee_ai` v1.0.0)** is an MIT-licensed, formally verified continual learning engine built on the **Two-World Interface Calculus (`D_audit ->> D_serve`)**, **6 Frontier Tracks**, and the **Maxwell Unification Kernel (`MW-1..MW-6`)**.

- **Pure-NumPy Core:** Everything in `src/jubilee_ai/` MUST import and pass its offline contract tests with **only `numpy>=1.24.0` + Python stdlib** (Python `3.10–3.14`). Keep `torch`, `transformers`, `sentence-transformers`, `triton`, and `nvidia-ml-py` strictly lazy-imported inside functions/methods behind optional `[hf]` / `[cuda]` extras.
- **Formal Proofs:** 10 Lean 4.36.0 modules (`235` public / `289` total theorems/lemmas; `6` pure `Init` + `4` Mathlib) with zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `implemented_by`.
- **Legacy Alias Isolation:** `src/cathedral_cl/` is a source-checkout compatibility alias and MUST remain excluded from PyPI wheels (`pyproject.toml` `[tool.setuptools.packages.find]`).

---

## 2. Repository Map

| Path | Ownership & Responsibility |
|---|---|
| `src/jubilee_ai/_guards.py` | Shared `M1`/`M3` primitives: `canonical_signed_zero`, `require_strict_int`, `require_finite_float`, `require_finite_array`, `kleene_all_pass`, `encode_typed_tlv`, `sha256_typed_tlv` |
| `src/jubilee_ai/audit_ledger.py` | Plane 1 (`D_audit`): `TwoWorldLedger` (+ `O(1)` incremental `CATHDEL1` WAL & `typed_audit_digest`), `CStarTwoPhaseSemilattice` (unconditional 3-replica associative Pure G-Set `join`), `AtomicWALStore` (commit + recovery anti-rollback), `RootCredential` HMAC, `RevocabilityTier`, `HomeostaticFuelAccount` |
| `src/jubilee_ai/router.py` | Plane 2: `DualViewCStarRouter v3`, `FrozenHViewProjector`, `CenteredTangentPPCAModel`, `OwnRoutePromptSkeleton`, `fail_closed_role_parse`, 6-lane `SkillLane`, `HierarchicalPQCodebookIndex` & `FrozenCodebookBucketIndex` |
| `src/jubilee_ai/data_plane.py` | Plane 3: `ConvexResidualHead`, `Lemma C+` (`compute_lemma_c_plus_cert`, `fit_lemma_c_plus_residual_head`), `ImmutableClassWBasisCodec` (`<= 64 KiB`), `ExactZGramLedger` (Bareiss + RNE), `ExactCompositionalBank`, `DeepCompositionalBankV2` (`GESB-Z`), `ExactQuantized28LayerLoRASidecar` |
| `src/jubilee_ai/kleisli.py` | Multi-hop: `KleisliMultiHopEngine`, `HopSkill`, `ChainTrace` (canonical tie-breaking, cycle guard, ancestor suffix replay) |
| `src/jubilee_ai/evidence.py` | Plane 4: `EvidenceGate` (e-LOND / V2 branch FWER), `RootSybilMeter`, `VRFBlindedDrawOracle` |
| `src/jubilee_ai/silicon.py` | Plane 5: **`MW-E4` 5-lazy-limb `int64` reduction** (`mw_e4_reduce_5lazy_{np,torch,dist}`), 320-bit Kulisch TBIK, pinned GEMM/RMSNorm/Attention, `ForkKVCache`, `ThreeSlotRCUPool`, `NvmlEnergyMonitor`, `audit_silicon_receipt`, `audit_signed_receipt_envelope` (`NEG_01..NEG_08`) |
| `src/jubilee_ai/hf_wrapper.py` | Unified API: `ContinualLLM`, `HuggingFaceBackend`, `SyntheticDemoBackend`, `PinnedCausalTransformerBackend`, `HuggingFaceGatedLoRAManager`, `OursGContinualEngine`, `LifelongSleepEngine`, `resolve_distinct_verbalizer_token_ids` |
| `src/jubilee_ai/cli.py` | CLI entrypoint (`jubilee` / `jubilee-ai`): `verify`, `audit`, `demo` |
| `lean/` + `LemmaCPlusVerified.lean` | 10 Lean 4.36.0 proof modules (6 pure `Init` incl. `JubileeAlgebraicArmor.lean` & `JubileeUnificationM1M5.lean`, 4 Mathlib-backed) |
| `tests/` | 151 offline unit, contract, `MW-E4`, `M1–M5` unification, 7-Law Algebraic Armor, and 15-Breaker (`B01`–`B15`) red-team regression tests across 24 modules (`149` pure-NumPy + `2` optional PyTorch parity checks) |
| `benchmarks/` | Preregistered live-GPU harnesses + signed A100 receipts (`wave1_outputs/`, `wave2_outputs/`) |
| `README.md`, `ARCHITECTURE.md`, `WHITEPAPER.md`, `AGENCY_BRIEF.md`, `DEPLOYMENT_SECURITY.md` | Release documentation, traceability map, whitepaper, agency brief, and NVIDIA MIG isolation guide |

---

## 3. Essential Commands

Run all commands from the package root (`boss6_open_source_engine/`).

```bash
# Full offline test suite (151 tests across 24 modules: 149 pure-NumPy + 2 optional PyTorch; zero GPU/network)
python -B -m unittest discover -s tests -v

# Fast targeted suites (run first when iterating)
python -B -m unittest tests.test_maxwell_mw_e4 tests.test_unification_m1_m5 tests.test_adversarial_redteam_hardening tests.test_algebraic_armor_b01_b13_b15 tests.test_breaker12_empirical_and_receipt_fixes -v
python -B -m unittest tests.test_sr47_certification_and_release tests.test_hot_eq_cold_contracts -v

# Syntax check after edits
python -B -m py_compile src/jubilee_ai/*.py

# CLI self-tests & live A100 receipt audits (must exit 0 with verdict ACCEPT)
PYTHONPATH=src python -m jubilee_ai.cli audit
PYTHONPATH=src python -m jubilee_ai.cli verify
PYTHONPATH=src python -m jubilee_ai.cli demo
PYTHONPATH=src python -m jubilee_ai.cli audit --receipt benchmarks/wave1_outputs/wave1_receipt.json --manifest benchmarks/wave1_outputs/wave1_manifest.json --require-live-gpu --require-complete-stages --verify-kernel-sha
PYTHONPATH=src python -m jubilee_ai.cli audit --receipt benchmarks/wave2_outputs/wave2_receipt.json --manifest benchmarks/wave2_outputs/wave2_manifest.json --require-live-gpu --require-complete-stages --verify-kernel-sha

# Pure-Init Lean 4.36.0 verification (zero Mathlib required!)
lean -DwarningAsError=true lean/MaxwellUnificationKernel.lean
lean -DwarningAsError=true lean/JubileeV1Capstone.lean
lean -DwarningAsError=true lean/OursGDeepGenerativeVerified.lean
lean -DwarningAsError=true lean/SR47SiliconCertification.lean
lean -DwarningAsError=true lean/JubileeAlgebraicArmor.lean
lean -DwarningAsError=true lean/JubileeUnificationM1M5.lean

# Build & validate PEP 517 release artifacts
python -m build --sdist --wheel --outdir dist
twine check --strict dist/*
```

*(Note: The 4 Mathlib-backed Lean files — `LemmaCPlusVerified.lean`, `lean/Track2OwnRouteV3Verified.lean`, `lean/Track3NonOrthogonalComposition.lean`, `lean/LifelongJubileeTrack4.lean` — must be checked via `lake env lean -DwarningAsError=true <file>` inside a Lean 4.36.0 + Mathlib Lake workspace.)*

---

## 4. Non-Negotiable Architectural Invariants (Automatic Reject If Broken)

1. **Two-World Split (`D_audit ->> D_serve`):** Never leak tombstones, excised skill IDs, or `RootCredential.secret_key` into `D_serve` manifests, slot payloads, or inference workers. Sticky `C*` tombstones are strictly monotonic (`remove-wins`).
2. **Strict Own-Route Locality (`DelSHA == 0`, `Hot == Cold`, `k!` Order Invariance):** Enrolling or excising any revocable skill MUST NOT refit or perturb any surviving skill. Cross-task statistical transfer may enter **only** via immutable Epoch-0 Class-W prior shrinkage (`Shrink`), never mutable cross-revocable coupling (Wall 4).
3. **6-Lane Safety Dominance & Cancellative Veto Counting:** `SAFETY` unconditionally overrides `CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, and `TOOL`. Overlapping safety vetoes MUST be tracked with cancellative $(\mathbb{N}, +)$ counts, never a single boolean OR.
4. **Exact Integer Accumulation Before Single RNE Rounding:** Preserve exact integer lattices in Bareiss Z-Gram (`2^-8`), `ExactCompositionalBank` / `GESB-Z` (`2^-12` / `2^-16`), and `MW-E4` 5-lazy-limb `int64` (`K <= 127` wrap-safety guard). Reject `NaN`/`Inf` and `int64` overflows fail-closed (`ValueError`) — never allow silent `NaN -> INT64_MIN` casts.
5. **Prompt-7 Cross-Track Guards:**
   - Trunk layers `0..l*` (`l* = 19` on 28L `Qwen2.5-7B`) remain bit-frozen during deep LoRA / `GESB-Z` updates.
   - Routing feature extraction ALWAYS executes with all adapter/LoRA hooks closed on untouched frozen `BASE`.
   - `SINGLE_RECORD_GDPR_EXACT_A2` skills are cryptographically blocked from `LifelongSleepEngine` consolidation into Class-W.
6. **Fail-Closed Discipline & Deductive Constraints:**
   - Ambiguous/conflicting role parses (including arrow syntax `->`/`=>`/`→`), OOD queries, forged consent tokens, unframed/rollback WAL commits (`new_epoch < committed_epoch`), and `ABSTAIN_TOKEN`/bool-smuggled live receipts MUST fail closed.
   - Do **not** add heuristic predictive cliff probes (`K-B5` refutation); enforce deductive `p4` QR-SVD spectral caps and `Lemma C+` certificates.

---

## 5. Known Gotchas & Hard-Won Pitfalls

- **BPE Leading-Space Verbalizer Collapse:** Tokenizing `" 1".." 5"` on Qwen/Llama BPE collapses all classes onto the space token ID (`220`). Always resolve verbalizers through `resolve_distinct_verbalizer_token_ids()`.
- **`transformers` v4 vs v5 `DynamicCache`:** `transformers >= 5.x` stores KV tensors in `cache.layers[i].keys/.values` rather than `key_cache/value_cache`. Always use `_hf_past_to_numpy_layers()` / `_numpy_layers_to_hf_past()`.
- **Trunk Freeze Dtype Consistency:** `LifelongSleepEngine.verify_trunk_bit_frozen()` casts to `np.float64` before hashing so `float32` and `float64` callers hash identically.
- **Gauge-Unbalanced LoRA Quantization:** `compile_p4_certified_quantized_lora_module()` applies Frobenius gauge balancing `(B/s) @ (s*A) == B @ A` before dyadic `int8` quantization; preserve this step when touching LoRA compilation.
- **Release Hygiene Test Assertions:** `tests/test_sr47_certification_and_release.py::test_release_hygiene_mit_license_pyproject_v1_mig_guide_and_ci` asserts exact contents of `LICENSE`, `pyproject.toml`, `DEPLOYMENT_SECURITY.md`, and `.github/workflows/ci.yml`.
- **License & Scripture Notice:** Never alter or delete the MIT License or the Biblica NIV Scripture copyright exclusion in `LICENSE` or `README.md`.

---

## 6. Epistemic Honesty & PR Verification Checklist

- Tag claims accurately: `[PROVED in Lean 4]`, `[EMPIRICAL on Silicon]`, `[OBSTRUCTION]`, `[DESIGN SPEC]`, or `[UNMEASURED - ABSTAIN]`.
- **Never** fabricate GPU latency, accuracy, or NVML energy numbers; emit `ABSTAIN_TOKEN` (`"[UNMEASURED - ABSTAIN]"`) when unmeasured.
- **Never** claim `0`-bit software-only GPU L2 confidentiality (`C.7` requires NVIDIA MIG or physical GPU isolation).
- **Never** commit personal paths (`C:\Users\...`), API keys, tokens, or `.env` files.
- Before finishing any code change:
  1. Run targeted unit tests + full `python -B -m unittest discover -s tests -v` (`0` failures).
  2. Re-compile any modified `.lean` file with `-DwarningAsError=true` and confirm `#print axioms` contains zero `sorryAx` and zero custom axioms.
  3. Confirm zero unintended edits outside `boss6_open_source_engine/`.
