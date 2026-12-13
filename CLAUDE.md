# CLAUDE.md

@AGENTS.md

---

## Claude Code Operating Rules for Jubilee AI (`jubilee_ai`)

Read `AGENTS.md` above as the canonical engineering contract. When working in this repository with Claude Code, apply these workflow disciplines:

### 1. Read Before Editing (Large-Module Context Efficiency)
- Several core modules are large (`hf_wrapper.py` ~206 KB, `data_plane.py` ~175 KB, `router.py` ~130 KB, `silicon.py` ~115 KB). Use targeted symbol search / line-range reads instead of loading entire files unnecessarily.
- Always check `src/jubilee_ai/__init__.py` (`__all__`) whenever adding, renaming, or removing a public class or function.
- Never import `torch`, `transformers`, `triton`, or `pynvml` at module top level in `src/jubilee_ai/` — keep core imports 100% pure NumPy + stdlib.

### 2. Edit & Verification Loop
1. **Tight loop first:** After editing a module, run `python -B -m py_compile <file>` and the matching targeted test module:
   - `silicon.py` → `tests.test_maxwell_mw_e4`, `tests.test_silicon_rcu_wal_kulisch`, `tests.test_sr47_certification_and_release`
   - `router.py` → `tests.test_track2_own_route_v3`, `tests.test_cstar_anti_shadowing`
   - `data_plane.py` → `tests.test_exact_composition`, `tests.test_track3_non_orthogonal_composition`, `tests.test_lemma_c_plus`, `tests.test_track4_lifelong_10k_sleep100`
   - `hf_wrapper.py` → `tests.test_ours_g_track1`, `tests.test_end_to_end_lifecycle`, `tests.test_track4_lifelong_10k_sleep100`
   - `audit_ledger.py` / security changes → `tests.test_adversarial_redteam_hardening`, `tests.test_breaker12_empirical_and_receipt_fixes`, `tests.test_hot_eq_cold_contracts`
2. **Full gate before finishing:** Run `python -B -m unittest discover -s tests -v` (`151` tests across 24 modules: `149` pure-NumPy + `2` optional PyTorch) and verify `0` failures and `0` regressions.
3. **Receipt regression check:** Whenever modifying `audit_silicon_receipt` or `audit_signed_receipt_envelope`, re-verify the self-test suite and BOTH post-hardening single-shot live A100 receipts exit `0` (`verdict = ACCEPT`):
   ```bash
   PYTHONPATH=src python -m jubilee_ai.cli audit
   PYTHONPATH=src python -m jubilee_ai.cli audit --receipt benchmarks/wave1_outputs/wave1_receipt.json --manifest benchmarks/wave1_outputs/wave1_manifest.json --require-live-gpu --require-complete-stages --verify-kernel-sha
   PYTHONPATH=src python -m jubilee_ai.cli audit --receipt benchmarks/wave2_outputs/wave2_receipt.json --manifest benchmarks/wave2_outputs/wave2_manifest.json --require-live-gpu --require-complete-stages --verify-kernel-sha
   ```

### 3. Lean 4.36.0 Proof Discipline
- Treat `-DwarningAsError=true` as mandatory on every `.lean` edit.
- Keep `lean/MaxwellUnificationKernel.lean`, `lean/JubileeV1Capstone.lean`, `lean/OursGDeepGenerativeVerified.lean`, `lean/SR47SiliconCertification.lean`, `lean/JubileeAlgebraicArmor.lean`, and `lean/JubileeUnificationM1M5.lean` **100% pure `Init`** (zero Mathlib imports) so any contributor can kernel-verify them with a single `lean -DwarningAsError=true <file>` call.
- Never introduce `sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, `unsafe`, or `partial` in any `.lean` file. Always audit `#print axioms` after edits.
- When proving a new master theorem, verify non-vacuity by constructing an explicit concrete witness instantiation.

### 4. Strict Security, Privacy & Epistemic Boundaries
- **No Unsolicited Network / GPU Runs:** Never launch Modal/cloud GPU runs, download models, or install packages without explicit user approval.
- **No Speculative Claims:** Report exact measured numbers from tool output only. If a live GPU / multi-GPU metric has not been executed on current code, label it `[UNMEASURED - ABSTAIN]`.
- **No Secrets or Local Machine Paths:** Never write absolute user paths (`C:\Users\...`), API keys, or tokens into tracked files, tests, or receipts.
- **Preserve Legal & Personal Notices:** Keep `LICENSE` strictly MIT with the Biblica NIV exclusion intact, and preserve the `Acknowledgments` and `Scripture Copyright & License Exclusion` sections of `README.md` verbatim.
