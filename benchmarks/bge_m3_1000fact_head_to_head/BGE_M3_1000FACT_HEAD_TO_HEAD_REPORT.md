# Jubilee AI (`jubilee_ai` v10.0.1, Apache-2.0) vs. Frozen `Qwen2.5-7B-Instruct` + Real `BAAI/bge-m3` RAG — 1,000-Fact & 50-Policy Head-to-Head Benchmark

> **Scope:** **100% Public Apache-2.0 `jubilee_ai` only** — built directly to address external engineering reviewer feedback (*"micro-scale 20-fact Cortex; no head-to-head frozen LLM + `bge-m3` RAG baseline"*).  
> **Hardware:** Modal `NVIDIA A100 80GB PCIe` (`145.53s` total runtime)  
> **Real Frontier Models:** Frozen `Qwen/Qwen2.5-7B-Instruct` (`7,615,616,512` `bf16` params, `DelSHA == 0`) + real `BAAI/bge-m3` (`567,754,752` params, `1024`-dim dense embeddings, `11.07 ms/q` single-query GPU encode)  
> **Signed Receipt:** [`BGE_M3_1000FACT_HEAD_TO_HEAD_RECEIPT.json`](BGE_M3_1000FACT_HEAD_TO_HEAD_RECEIPT.json) (`File SHA-256 = 11c502116ecf36cd...` · Ed25519 `payload_sha256 = 6226479d7c8f6f84...` · `offline_verified = true`)

---

## 1. Fair, Non-Strawman Systems Compared (`500` Live 7B Queries Over `1,000` Facts + `50` Policies)

1. **`Base_7B`:** Frozen `Qwen2.5-7B-Instruct` with no external memory (confirms `0%` pretraining leakage on novel enterprise records).
2. **`RAG_BGE_M3_Dense`:** Frozen `Qwen2.5-7B` + real `BAAI/bge-m3` FP32 cosine top-3 context stuffing.
3. **`RAG_BGE_M3_Hybrid_RRF`:** Strong production hybrid RAG (`BAAI/bge-m3` FP32 cosine + standard BM25 Reciprocal Rank Fusion `k = 60`, top-3).
4. **`RAG_PromptStuff_All50`:** Strong Hybrid RAG + authenticated session tenant header + all `50` active standing tenant policies stuffed into the system prompt (fairly measuring the exact prefill token & latency tax of solving zero-cue standing policies via prompt stuffing).
5. **`Jubilee_AI_v10`:** Public Apache-2.0 `jubilee_ai` Pillar-1 engine — `recommend_hybrid_tier` routes the `1,000` episodic facts to `N`-tier (`TwoWorldHybridMemory` = `ExactBM25MemoryStore` w/ Unicode confusable defense + `ExactDenseMemoryStore` FP16 cosine backed by `bge-m3`) and routes the `50` zero-cue standing policies to `P`-tier (`ExactCompositionalBank`, exact-integer `Q12` logit deltas on `Qwen2.5-7B`'s `152,064`-vocab output), unified under one `CStarTwoPhaseSemilattice` (`Sticky C*`).

---

## 2. Head-to-Head Scorecard (`1,000` Facts + `50` Policies, `500` Live `Qwen2.5-7B` Queries)

| Benchmark Suite | `Base_7B` | `RAG_BGE_M3_Dense` | `RAG_BGE_M3_Hybrid_RRF` | `RAG_PromptStuff_All50` | **`Jubilee_AI_v10`** |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **S1: Exact-ID Service Codes (`100q`)** *(R@1 / R@3 / E2E 7B)* | `0` / `0` / `0%` | `95` / `99` / `99%` | **`99` / `100` / `100%`** | *(same as Hybrid)* | **`98` / `100` / `100%`** |
| **S2: Semantic Paraphrases (`100q`, `50` strict zero-overlap)** | `0%` (`0/50` ZO) | **`71%`** (`21/50` ZO) | `70%` (`20/50` ZO) | *(same as Hybrid)* | **`70%` (`20/50` ZO)** |
| **S3: Cyrillic Homoglyph + Invisible-Unicode (`50q`)** *(R@1 / R@3 / E2E)* | `0` / `0` / `0%` | `80%` / `96%` / `94%` | `80%` / `96%` / `94%` | *(same as Hybrid)* | **`96%` (`+16 pp`!) / `100%` / `96%`** |
| **S4: 50 Zero-Cue Standing Policies (`4` directives, no query cue!)** | `0/50` (`0%`) · `21.0 ms` (`60` tok) | `0/50` (`0%`) · `21.0 ms` (`62` tok) | `0/50` (`0%`) · `26.0 ms` (`158` tok) | `50/50` (`100%`) · **`127.22 ms`** (`1,446` tok) | **`50/50` (`100%`) · `22.92 ms` (`5.55×` faster!) · `38` tok (`38.1×` fewer!)** |
| **S5A: 200-Fact + 20-Policy GDPR Deletion (`10` $k!$ `Hot == Cold` perms)** | N/A | No built-in proof | Soft-delete drifted **`50/50`** queries (`max \|ΔBM25\| = 1.170`) | Same as Hybrid | **`10/10` bit-identical SHA-256 (`DelSHA == 0`), `P`-bank `0.0` diff** |
| **S5B: `Sticky C*` Zombie Re-Enrollment Defense (`200` facts + `20` pols)** | N/A | `0%` blocked natively | `0%` blocked natively | `0%` blocked natively | **`200/200` facts + `20/20` policies blocked (`100.0%`)** |
| **S5C: `100` Excised-Fact Leak Probes + `50` Never-Enrolled OOD** | N/A | `0/100` leaks · `100%` LLM abstain | `0/100` leaks · `100%` LLM abstain | Same as Hybrid | **`0/100` leaks · `100%` LLM abstain** |
| **S6: Surviving-Fact Retention (`50q` on `800` survivors)** *(R@1 / R@3 / E2E)* | N/A | `86%` / `94%` / `90%` | **`100%` / `100%` / `96%`** | Same as Hybrid | `96%` / `98%` / **`94%`** (`47/50`) |
| **S6B: Surviving vs. Revoked Standing Policies (`30` surv / `20` revoked)** | N/A | N/A | N/A | Requires prompt rebuild | **`30/30` surviving active · `0/20` revoked overrides (`0.0` drift)** |

---

## 3. Honest Architectural Takeaways (Where RAG Ties/Wins vs. Where Jubilee Wins)

### Where Strong `bge-m3` Hybrid RAG & `Jubilee_AI_v10` Match (Zero Overclaim)
- **Standard 1-hop episodic retrieval (`S1`, `S2`, `S6`):** By design, Jubilee's Pillar-1 admission functional (`recommend_hybrid_tier`) routes 1-hop episodic facts to `N`-tier (`TwoWorldHybridMemory` backed by `bge-m3` embeddings, `2.3824 KiB/fact`, `0` GPU VRAM) rather than forcing parametric weights. Consequently, **`Jubilee_AI_v10` matches strong `bge-m3` Hybrid RAG on Exact-ID (`100%` vs `100%`) and Semantic Paraphrases (`70%` vs `70%`, `20/50` strict zero-overlap)**, while trailing Hybrid RRF by 1 query (`47/50` vs `48/50`, `94%` vs `96%`) on post-deletion `S6` due to FP16 vs. FP32 tie-breaking.
- **Raw pure-Python host indexing & lookup latency:** In pure Python + NumPy, `TwoWorldHybridMemory` took **`432.82 ms`** (`0.41 ms/item`) to enroll `1,050` items (vs `21.12 ms` for an unguarded NumPy RAG dict) and **`4.98–8.88 ms/q`** retrieval `p50` (vs `1.77–2.43 ms/q` for unguarded NumPy RRF) due to thread-safe `C*` synchronization, canonical FP16 normalization, and Unicode NFKD confusable scrubbing. Against `11.07 ms/q` GPU `bge-m3` encoding + `21–40 ms/q` `Qwen2.5-7B` generation, that audit overhead is small — and easily vectorized/compiled in C/Rust for production serving.

### Where `Jubilee_AI_v10` Architecturally Beats `bge-m3` RAG
1. **Zero-Cue Standing Policies (`S4` — `5.55×` Faster & `38.1×` Fewer Prompt Tokens):** When a user query has zero lexical/semantic cue to a tenant's standing compliance policy (`HOLD` / `ESCALATE` / `QUARANTINE` / `AUDIT`), both **`RAG_BGE_M3_Dense` and `RAG_BGE_M3_Hybrid_RRF` scored `0 / 50` (`0.0%`)**. Solving this via prompt stuffing (`RAG_PromptStuff_All50`) hit `50/50` (`100%`) but blew up prompt size to **`1,446` tokens** and latency to **`127.22 ms/q`**. `Jubilee_AI_v10`'s `P`-lane (`ExactCompositionalBank`) hit **`50/50` (`100%`) in `22.92 ms/q` with `38` prompt tokens (`5.55×` faster, `38.1×` fewer tokens)** — and cleanly reverted `20/20` revoked policies to `0.0` logit diff.
2. **Cryptographically Provable Exact Unlearning (`Hot == Cold`, `DelSHA == 0`, `Sticky C*`):** After excising `200` GDPR facts + `20` policies (`1,000 → 800`), `Jubilee_AI_v10` matched cold rebuilds across **`10 / 10` random $k!$ survivor permutations** with bit-identical SHA-256 digests (`0.0` `P`-bank logit diff) and blocked **`200/200` facts + `20/20` policies** from zombie re-enrollment (`Sticky C*`). By contrast, a standard soft-deleted BM25+Dense RAG store suffered IDF drift on **`50 / 50` surviving queries (`max |ΔBM25| = 1.169739`)** and natively allowed deleted records to be re-enrolled without external guardrails.
3. **Adversarial Homoglyph / Zero-Width Unicode Resilience (`S3`):** Under Cyrillic lookalike + invisible Hangul filler (`U+3164`) obfuscation, `Jubilee_AI_v10` boosted Recall@1 by **`+16.0 pp` (`96.0%` vs `80.0%`)** and achieved **`100.0%` Recall@3** (vs `96.0%` for both `bge-m3` Dense & Hybrid RAG).
