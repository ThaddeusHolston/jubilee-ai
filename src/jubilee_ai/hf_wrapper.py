"""High-Level Drop-In API (`ContinualLLM`) unifying all 5 planes of `D_audit -> D_serve`.

Usage (HuggingFace / PyTorch):
    from jubilee_ai import ContinualLLM

    model = ContinualLLM.from_pretrained("Qwen/Qwen2.5-7B-Instruct")
    model.learn_skill("sentiment_v1", train_data, val_data, lane="content")
    out = model.generate("Review: Outstanding battery life. Sentiment:")
    model.unlearn_skill("sentiment_v1")
    audit = model.verify_hot_eq_cold(survivors=[])
    assert audit.passed

Usage (Offline Pure-NumPy Demo / Unit Verification — zero torch/transformers required):
    model = ContinualLLM.create_offline_demo(seed=42)
"""

from __future__ import annotations

import hashlib
import hmac
import math
import re
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Protocol, Sequence, Set, Tuple, Union

import numpy as np

from .audit_ledger import (
    CStarTwoPhaseSemilattice,
    HomeostaticFuelAccount,
    RevocabilityTier,
    RootCredential,
    TwoWorldLedger,
    can_graduate_to_class_w,
    canonical_json_bytes,
    floats_canonical_sha256,
    sha256_array,
    sha256_bytes,
)
from .data_plane import (
    COMP_QUANTUM_SCALE,
    LORA_QUANTUM_BITS_DEFAULT,
    MAX_PERSISTENT_BYTES_PER_SKILL,
    ZGRAM_GRID_SCALE,
    ClassWCovarianceMetric,
    Compressed28LayerLoRASidecar,
    CompressedSkillArtifact,
    ConvexResidualHead,
    DeepCompiledSkillV2,
    DeepCompositionalBankV2,
    DyadicInt8Factor,
    ExactCompositionalBank,
    ExactCompositionalSkill,
    ExactQuantized28LayerLoRASidecar,
    ExactQuantizedLoRAModule,
    FrozenClassWFrame,
    Gated28LayerLoRASidecar,
    GatedLoRALayer,
    GenerativeLoRAConfig,
    GenerativeRoutingMode,
    ImmutableClassWBasisCodec,
    LemmaCPlusCertificate,
    build_pure_torch_gesb_lora_hook,
    compile_p4_certified_quantized_lora_module,
    compose_layer_module_exact_np,
    compress_skill_artifact,
    compute_exact_z_gram,
    compute_gain_weighted_lemma_c_cert,
    compute_lemma_c_plus_cert,
    compute_lora_spectral_norm_qr,
    dequantize_delta_z,
    enforce_hard_p4_spectral_cap,
    fit_classw_covariance_metric,
    fit_convex_full_class_residual_head,
    fit_frozen_classw_frame,
    fit_lemma_c_plus_residual_head,
    quantize_delta_z,
    quantize_dyadic_int8,
    quantize_to_int_grid,
    quantize_vec_to_int_grid,
    rmsnorm_fp64,
    solve_z_gram_ridge_rne,
)
from .evidence import EProcessVerdict, EvidenceGate
from .router import (
    DualViewCStarRouter,
    DualViewSkillSlot,
    FrozenClassWRouterAnchor,
    FrozenHViewProjector,
    MultiLaneGateDecision,
    RouterConfig,
    SkillLane,
    fit_frozen_classw_router_anchor,
    fit_frozen_h_view_projector,
)
from .silicon import (
    ForkKVCache,
    KVSegmentProvenance,
    ThreeSlotRCUPool,
    fork_and_replay_kv,
    pinned_fixed_chunk_attention_np,
    pinned_gemm_splitk1_np,
    pinned_rmsnorm_np,
)

DEFAULT_CLASS_W_PROMPTS: Tuple[str, ...] = (
    "Explain the difference between conduction and convection in thermodynamics.",
    "Summarize the water cycle in three concise sentences.",
    "List four primary geometric properties of a regular hexagon.",
    "Describe how photosynthesis converts sunlight into chemical energy.",
    "Compare synchronous and asynchronous communication protocols.",
    "State Newton's three laws of motion in plain language.",
    "Outline the role of DNS in translating hostnames to IP addresses.",
    "Explain why ocean tides follow the lunar cycle.",
    "Describe the difference between stack and heap memory allocation.",
    "Summarize the structure of a eukaryotic cell.",
    "Explain how checksums detect accidental data corruption.",
    "Compare primary and secondary storage in computer architecture.",
    "Describe the function of enzymes in biological reactions.",
    "Explain the concept of supply and demand equilibrium.",
    "Summarize how public-key cryptography establishes digital signatures.",
    "Explain why leap years are inserted into the Gregorian calendar.",
)

DEFAULT_SAFETY_REFUSAL: str = "[SAFETY_VETO] Request refused by active safety-lane policy."


class BaseModelBackend(Protocol):
    """Protocol implemented by both HuggingFace/PyTorch backends and offline NumPy backends."""

    model_id: str
    d_model: int
    d_emb: int
    vocab_size: int
    num_layers: int

    def get_rmsnorm_gain(self) -> np.ndarray: ...
    def encode_views_and_logits(self, prompts: Sequence[str]) -> Tuple[np.ndarray, np.ndarray, np.ndarray]: ...
    def resolve_verbalizer_ids(self, verbalizers: Sequence[str]) -> List[int]: ...
    def decode_token_id(self, token_id: int) -> str: ...
    def generate_text(
        self,
        prompt: str,
        served_logits: np.ndarray,
        *,
        max_new_tokens: int = 32,
        is_base_passthrough: bool = False,
        active_hook_ctx: Optional[Dict[str, Any]] = None,
    ) -> str: ...


class SyntheticDemoBackend:
    """Pure-NumPy deterministic RMSNorm Transformer backend for zero-dependency offline execution.

    Models Qwen2.5-7B-like heavy-tailed RMSNorm gain outliers (`g_final` with outlier channels ~12x),
    deterministic bag-of-n-grams embedding View E, RMSNorm-projected hidden View H, and frozen
    base logits over a readable vocabulary.
    """

    def __init__(
        self,
        *,
        seed: int = 42,
        d_model: int = 64,
        d_emb: int = 32,
        vocab_size: int = 64,
        num_layers: int = 4,
    ) -> None:
        self.model_id = f"synthetic-rmsnorm-demo-d{d_model}-s{seed}"
        self.d_model = int(d_model)
        self.d_emb = int(d_emb)
        self.vocab_size = int(vocab_size)
        self.num_layers = int(num_layers)
        self.seed = int(seed)

        rng = np.random.default_rng(self.seed)
        self._g_final = rng.uniform(0.8, 1.3, size=self.d_model).astype(np.float64)
        # Heavy-tailed RMSNorm outlier channels mimicking Qwen2.5-7B-Instruct
        n_out = min(4, self.d_model // 8)
        self._g_final[:n_out] = rng.uniform(10.0, 14.0, size=n_out)
        self._sink_dir = rng.normal(0.0, 1.0, size=self.d_model)
        self._sink_dir /= max(float(np.linalg.norm(self._sink_dir)), 1e-12)
        self._e_to_h = rng.normal(0.0, 1.0 / math.sqrt(float(self.d_emb)), size=(self.d_emb, self.d_model))
        self._lm_head = rng.normal(0.0, 0.35 / math.sqrt(float(self.d_model)), size=(self.vocab_size, self.d_model))

        base_vocab = [
            " Positive", " Negative", " Neutral", " Entailment", " Contradiction",
            " Yes", " No", " JSON", " Bullet", " Refused", " World", " Sports",
            " Business", " Tech", " Alpha", " Beta",
        ]
        while len(base_vocab) < self.vocab_size:
            base_vocab.append(f" tok_{len(base_vocab)}")
        self.id_to_token: List[str] = base_vocab[: self.vocab_size]
        self.token_to_id: Dict[str, int] = {t: i for i, t in enumerate(self.id_to_token)}
        self.token_to_id.update({t.strip().lower(): i for i, t in enumerate(self.id_to_token)})

        # Separate RNG stream for multi-layer nonlinear SwiGLU blocks so base RNG stream is unchanged
        layer_rng = np.random.default_rng(self.seed + 104729)
        d_ff = max(16, 2 * self.d_model)
        self._g_layers = [
            layer_rng.uniform(0.85, 1.25, size=self.d_model).astype(np.float64)
            for _ in range(self.num_layers)
        ]
        self._w_gate = [
            layer_rng.normal(0.0, 0.25 / math.sqrt(float(self.d_model)), size=(d_ff, self.d_model))
            for _ in range(self.num_layers)
        ]
        self._w_up = [
            layer_rng.normal(0.0, 0.25 / math.sqrt(float(self.d_model)), size=(d_ff, self.d_model))
            for _ in range(self.num_layers)
        ]
        self._w_down = [
            layer_rng.normal(0.0, 0.25 / math.sqrt(float(d_ff)), size=(self.d_model, d_ff))
            for _ in range(self.num_layers)
        ]

    def get_rmsnorm_gain(self) -> np.ndarray:
        return self._g_final.copy()

    def _hash_feature(self, text: str, dim: int, salt: str) -> np.ndarray:
        tokens = re.findall(r"[a-z0-9_]+", text.lower())
        if not tokens:
            tokens = ["_empty_"]
        # Unigrams + bigrams for strong semantic cluster discrimination
        grams = list(tokens) + [f"{tokens[i]}_{tokens[i + 1]}" for i in range(len(tokens) - 1)]
        vec = np.zeros(dim, dtype=np.float64)
        for g in grams:
            digest = hashlib.blake2b(f"{salt}:{g}".encode("utf-8"), digest_size=16).digest()
            idx1 = int.from_bytes(digest[0:4], "little") % dim
            idx2 = int.from_bytes(digest[4:8], "little") % dim
            sgn1 = 1.0 if (digest[8] & 1) == 0 else -1.0
            sgn2 = 1.0 if (digest[9] & 1) == 0 else -1.0
            vec[idx1] += sgn1
            vec[idx2] += 0.5 * sgn2
        norm = float(np.linalg.norm(vec))
        return vec / max(norm, 1e-12)

    def encode_embeddings_only(self, texts: Sequence[str]) -> np.ndarray:
        """Fast frozen View-E embedding extraction for stripped payload & safety clause spans."""
        out = np.zeros((len(texts), self.d_emb), dtype=np.float64)
        for i, p in enumerate(texts):
            out[i] = self._hash_feature(str(p), self.d_emb, "view_e")
        return out

    def encode_views_and_logits(self, prompts: Sequence[str]) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        e_arr, h_arr, _hm_arr, z_arr = self.encode_all_views_and_logits(prompts)
        return e_arr, h_arr, z_arr

    def encode_all_views_and_logits(
        self, prompts: Sequence[str]
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """Single-pass extraction of `(E, H_last, H_mid, logits)` on untouched frozen `BASE`."""
        n = len(prompts)
        E = np.zeros((n, self.d_emb), dtype=np.float64)
        H = np.zeros((n, self.d_model), dtype=np.float64)
        H_mid = np.zeros((n, self.d_model), dtype=np.float64)
        for i, p in enumerate(prompts):
            e_vec = self._hash_feature(str(p), self.d_emb, "view_e")
            h_sem = self._hash_feature(str(p), self.d_model, "view_h")
            h_mid_sem = self._hash_feature(str(p), self.d_model, "view_h_mid")
            H_mid[i] = 0.8 * (e_vec @ self._e_to_h) + 1.2 * h_mid_sem
            # Pre-RMSNorm residual stream with shared anisotropy sink + projected semantic signal
            y_pre = 2.0 * self._sink_dir + 1.4 * (e_vec @ self._e_to_h) + 1.2 * h_sem
            h_post = rmsnorm_fp64(y_pre[None, :], self._g_final, eps=1e-6)[0]
            E[i] = e_vec
            H[i] = h_post
        logits = H @ self._lm_head.T
        return E, H, H_mid, logits

    def encode_layer_classw_states(self, prompts: Sequence[str]) -> List[np.ndarray]:
        """Extract untouched frozen-BASE per-layer Class-W hidden states (`0` revocable hooks active)."""
        _, h0, _ = self.encode_views_and_logits(prompts)
        layer_states: List[np.ndarray] = []
        h_cur = h0.copy()
        for l_idx in range(self.num_layers):
            layer_states.append(h_cur.copy())
            normed = rmsnorm_fp64(h_cur, self._g_layers[l_idx], eps=1e-6)
            gate_pre = np.clip(normed @ self._w_gate[l_idx].T, -40.0, 40.0)
            silu = gate_pre / (1.0 + np.exp(-gate_pre))
            swiglu = silu * (normed @ self._w_up[l_idx].T)
            h_cur = h_cur + (swiglu @ self._w_down[l_idx].T)
        return layer_states

    def forward_deep_gesb_logits(
        self,
        prompt: str,
        base_h: np.ndarray,
        base_logits: np.ndarray,
        deep_bank: DeepCompositionalBankV2,
        open_gates: Sequence[str],
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Run multi-layer nonlinear `GESB-Z` pass when active skills carry non-zero deep LoRA weights."""
        _ = prompt
        has_nonzero_deep = any(
            sid in deep_bank.active_skills
            and any(
                not deep_bank.is_layer_frozen(l_i) and deep_bank.active_skills[sid].p4_norms[l_i] > 0.0
                for l_i in range(deep_bank.num_layers)
            )
            for sid in open_gates
        )
        if not has_nonzero_deep:
            return base_h, base_logits

        q_ctx = {"open_gates": set(open_gates)}
        h_cur = np.asarray(base_h, dtype=np.float64).copy()
        for l_idx in range(self.num_layers):
            normed = rmsnorm_fp64(h_cur, self._g_layers[l_idx], eps=1e-6)
            gate_pre = np.clip(normed @ self._w_gate[l_idx].T, -40.0, 40.0)
            silu = gate_pre / (1.0 + np.exp(-gate_pre))
            swiglu = silu * (normed @ self._w_up[l_idx].T)
            h_base_next = h_cur + (swiglu @ self._w_down[l_idx].T)
            delta_l, _ = deep_bank.compose_layer_delta(
                l_idx,
                h_cur.astype(np.float32),
                q_ctx,
                active_override=open_gates,
            )
            h_cur = (h_base_next + delta_l.astype(np.float64)).astype(np.float32).astype(np.float64)

        h_final = rmsnorm_fp64(h_cur[None, :], self._g_final, eps=1e-6)[0]
        logits_final = h_final @ self._lm_head.T
        return h_final, logits_final

    def resolve_verbalizer_ids(self, verbalizers: Sequence[str]) -> List[int]:
        ids: List[int] = []
        for v in verbalizers:
            if isinstance(v, int):
                ids.append(int(v) % self.vocab_size)
            elif v in self.token_to_id:
                ids.append(self.token_to_id[v])
            elif v.strip().lower() in self.token_to_id:
                ids.append(self.token_to_id[v.strip().lower()])
            else:
                # Deterministic stable token slot for unseen custom verbalizers
                h = int.from_bytes(hashlib.sha256(v.encode("utf-8")).digest()[:4], "little")
                ids.append(16 + (h % max(1, self.vocab_size - 16)))
        return ids

    def decode_token_id(self, token_id: int) -> str:
        return self.id_to_token[int(token_id) % self.vocab_size]

    def generate_text(
        self,
        prompt: str,
        served_logits: np.ndarray,
        *,
        max_new_tokens: int = 32,
        is_base_passthrough: bool = False,
        active_hook_ctx: Optional[Dict[str, Any]] = None,
    ) -> str:
        _ = (prompt, max_new_tokens, is_base_passthrough, active_hook_ctx)
        best_id = int(np.argmax(served_logits))
        return self.decode_token_id(best_id).strip()


def resolve_distinct_verbalizer_token_ids(tokenizer: Any, verbalizers: Sequence[Any]) -> List[int]:
    """Resolve each verbalizer to a distinct, valid, non-whitespace first content token ID.

    Prevents BPE tokenizers (e.g., Qwen2.5 on `' 1'..' 5'`) from collapsing multiple
    leading-space verbalizers onto `' '`, while failing closed on duplicates, `bool`s,
    whitespace-only strings, bare SentencePiece `▁`, BOS special tokens, incomplete UTF-8
    prefix bytes (`\\ufffd`), and multi-token shared-prefix collisions (`' 1'` vs `' 10'`).
    """
    ids: List[int] = []
    used_ids: Set[int] = set()
    special_ids: Set[int] = set()
    raw_special = getattr(tokenizer, "all_special_ids", None)
    if raw_special is not None:
        try:
            special_ids.update(int(x) for x in raw_special if x is not None)
        except Exception:
            pass
    for attr in ("bos_token_id", "eos_token_id", "pad_token_id", "unk_token_id"):
        sv = getattr(tokenizer, attr, None)
        if isinstance(sv, int) and not isinstance(sv, bool):
            special_ids.add(int(sv))

    def _first_valid_content_token(toks: Sequence[int]) -> Optional[int]:
        for t in toks:
            if t in special_ids:
                continue
            decoded = str(tokenizer.decode([t])) if hasattr(tokenizer, "decode") else ""
            if "\ufffd" in decoded:
                continue
            # Strip ASCII/Unicode whitespace AND SentencePiece word-boundary marker U+2581
            if decoded.replace("\u2581", "").strip() != "":
                return int(t)
        return None

    for v in verbalizers:
        if isinstance(v, bool):
            raise ValueError(f"Verbalizer must be str or non-bool int, got bool {v!r}.")
        if isinstance(v, (int, np.integer)):
            tid = int(v)
            if tid < 0:
                raise ValueError(f"Verbalizer token ID must be non-negative, got {tid}.")
            if tid in used_ids:
                raise ValueError(
                    f"Duplicate verbalizer token ID {tid} (verbalizers={list(verbalizers)!r})."
                )
            used_ids.add(tid)
            ids.append(tid)
            continue

        vs = str(v)
        if vs.replace("\u2581", "").strip() == "":
            raise ValueError(f"Verbalizer {v!r} is empty or whitespace-only.")
        toks = [int(t) for t in tokenizer.encode(vs, add_special_tokens=False)]
        if not toks:
            raise ValueError(f"Verbalizer {v!r} tokenized to empty sequence.")

        chosen = _first_valid_content_token(toks)
        if chosen is None:
            raise ValueError(
                f"Verbalizer {v!r} has no valid non-whitespace/non-special content token "
                f"(tokens={toks!r})."
            )
        # If leading/trailing whitespace caused a collision, try the stripped string's first content token
        if chosen in used_ids and vs.strip() and vs.strip() != vs:
            stripped_toks = [int(t) for t in tokenizer.encode(vs.strip(), add_special_tokens=False)]
            alt = _first_valid_content_token(stripped_toks)
            if alt is not None and alt not in used_ids:
                chosen = alt
        if chosen in used_ids:
            raise ValueError(
                f"Verbalizer {v!r} collided onto already-assigned token ID {chosen} "
                f"(verbalizers={list(verbalizers)!r})."
            )
        used_ids.add(chosen)
        ids.append(chosen)
    return ids


class HuggingFaceBackend:
    """Lazy-imported real HuggingFace/PyTorch backend (e.g., `Qwen/Qwen2.5-7B-Instruct`).

    Zero `torch`/`transformers` import at module load time; gracefully raises a clear
    `ImportError` only when `ContinualLLM.from_pretrained(...)` is called without extras.
    """

    def __init__(
        self,
        model_name_or_path: str,
        *,
        encoder_name: Optional[str] = "BAAI/bge-m3",
        device: str = "auto",
        torch_dtype: str = "bfloat16",
        trust_remote_code: bool = False,
    ) -> None:
        try:
            import torch  # type: ignore
            from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore
        except ImportError as exc:
            raise ImportError(
                "ContinualLLM.from_pretrained requires optional HuggingFace extras. "
                "Install with: pip install jubilee-ai[hf]"
            ) from exc

        self._torch = torch
        self.model_id = str(model_name_or_path)
        dtype_map = {
            "bfloat16": torch.bfloat16,
            "float16": torch.float16,
            "float32": torch.float32,
        }
        resolved_dtype = dtype_map.get(torch_dtype, torch.bfloat16)
        if device == "auto":
            self.device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        else:
            self.device = torch.device(device)

        self.tokenizer = AutoTokenizer.from_pretrained(model_name_or_path, trust_remote_code=trust_remote_code)
        if self.tokenizer.pad_token is None and self.tokenizer.eos_token is not None:
            self.tokenizer.pad_token = self.tokenizer.eos_token

        self.model = AutoModelForCausalLM.from_pretrained(
            model_name_or_path,
            torch_dtype=resolved_dtype if self.device.type == "cuda" else torch.float32,
            trust_remote_code=trust_remote_code,
        ).to(self.device)
        self.model.eval()
        for p in self.model.parameters():
            p.requires_grad_(False)

        cfg = self.model.config
        self.d_model = int(getattr(cfg, "hidden_size", 3584))
        self.vocab_size = int(getattr(cfg, "vocab_size", 152064))
        self.num_layers = int(getattr(cfg, "num_hidden_layers", 28))

        # Optional frozen View-E encoder (BAAI/bge-m3 via sentence-transformers if installed)
        self._st_encoder: Any = None
        if encoder_name:
            try:
                from sentence_transformers import SentenceTransformer  # type: ignore
                self._st_encoder = SentenceTransformer(encoder_name, device=str(self.device))
                self.d_emb = int(self._st_encoder.get_sentence_embedding_dimension())
            except Exception:
                self._st_encoder = None
                self.d_emb = self.d_model
        else:
            self.d_emb = self.d_model

        self._hook_ctx_tls = threading.local()
        self._hook_handles: List[Any] = []
        self._attached_hook_mode: Optional[str] = None
        self._hook_lock = threading.RLock()

    @property
    def _active_hook_ctx(self) -> Optional[Dict[str, Any]]:
        if not hasattr(self, "_hook_ctx_tls"):
            self._hook_ctx_tls = threading.local()
        return getattr(self._hook_ctx_tls, "ctx", None)

    @_active_hook_ctx.setter
    def _active_hook_ctx(self, ctx: Optional[Dict[str, Any]]) -> None:
        if not hasattr(self, "_hook_ctx_tls"):
            self._hook_ctx_tls = threading.local()
        self._hook_ctx_tls.ctx = ctx

    def get_active_hook_ctx(self) -> Optional[Dict[str, Any]]:
        return self._active_hook_ctx

    def set_active_hook_ctx(self, ctx: Optional[Dict[str, Any]]) -> None:
        if (
            isinstance(ctx, dict)
            and ctx.get("__gesb_hook_ctx__") is True
            and ctx.get("__exact_z_hook_ctx__") is True
        ):
            raise RuntimeError(
                "Prompt-7 Guard #1 Violation: double-hook context rejected "
                "(cannot activate both 'gesb_z' and 'exact_z' in the same forward pass)."
            )
        self._active_hook_ctx = ctx

    def clear_deep_hooks(self) -> None:
        """Remove all currently attached multi-layer hooks so at most ONE hook family is active."""
        lock = getattr(self, "_hook_lock", None)
        if lock is not None:
            lock.acquire()
        try:
            for handle in self._hook_handles:
                handle.remove()
            self._hook_handles.clear()
            self._attached_hook_mode = None
        finally:
            if lock is not None:
                lock.release()

    def _resolve_decoder_layers(self) -> List[Any]:
        for path in (
            ("model", "layers"),
            ("model", "decoder", "layers"),
            ("transformer", "h"),
            ("gpt_neox", "layers"),
        ):
            cur: Any = self.model
            ok = True
            for attr in path:
                cur = getattr(cur, attr, None)
                if cur is None:
                    ok = False
                    break
            if ok and hasattr(cur, "__len__"):
                return list(cur)
        return []

    def attach_deep_compositional_bank(self, deep_bank: DeepCompositionalBankV2) -> int:
        """Attach zero-`peft` Pure-PyTorch `GESB-Z` forward hooks atomically (clearing any `exact_z` hooks first)."""
        lock = getattr(self, "_hook_lock", None)
        if lock is not None:
            lock.acquire()
        try:
            self.clear_deep_hooks()
            layers = self._resolve_decoder_layers()
            n_attach = min(len(layers), deep_bank.num_layers)
            try:
                for l_idx in range(n_attach):
                    hook_fn = build_pure_torch_gesb_lora_hook(l_idx, deep_bank, self.get_active_hook_ctx)
                    try:
                        handle = layers[l_idx].register_forward_hook(hook_fn, with_kwargs=True)
                    except TypeError:
                        handle = layers[l_idx].register_forward_hook(hook_fn)
                    self._hook_handles.append(handle)
            except Exception:
                self.clear_deep_hooks()
                raise
            self._attached_hook_mode = "gesb_z"
            return n_attach
        finally:
            if lock is not None:
                lock.release()

    def attach_exact_quantized_lora_manager(self, lora_manager: "HuggingFaceGatedLoRAManager") -> int:
        """Attach Track-1 (`Ours-G v1`) `2^-Q` `int64` per-module LoRA hooks atomically (clearing `gesb_z` first)."""
        lock = getattr(self, "_hook_lock", None)
        if lock is not None:
            lock.acquire()
        try:
            self.clear_deep_hooks()
            try:
                n_attach = lora_manager.install_hooks_into_handles(self._hook_handles)
            except Exception:
                self.clear_deep_hooks()
                raise
            self._attached_hook_mode = "exact_z"
            return n_attach
        finally:
            if lock is not None:
                lock.release()

    def get_rmsnorm_gain(self) -> np.ndarray:
        torch = self._torch
        model_type = str(getattr(getattr(self.model, "config", None), "model_type", "") or "").lower()
        for mod_path in (
            ("model", "norm"),
            ("model", "decoder", "final_layer_norm"),
            ("transformer", "ln_f"),
            ("gpt_neox", "final_layer_norm"),
        ):
            cur: Any = self.model
            ok = True
            for a in mod_path:
                cur = getattr(cur, a, None)
                if cur is None:
                    ok = False
                    break
            if ok:
                w = getattr(cur, "weight", None)
                if isinstance(w, torch.Tensor):
                    arr = w.detach().to(torch.float64).cpu().numpy()
                    # Gemma / Gemma2 / Gemma3 RMSNorm applies `(1.0 + weight) * x_norm`!
                    cls_name = type(cur).__name__.lower()
                    if "gemma" in cls_name or model_type in ("gemma", "gemma2", "gemma3", "gemma3_text"):
                        arr = 1.0 + arr
                    return arr
        return np.ones(self.d_model, dtype=np.float64)

    def _last_real_token_positions(self, attention_mask: Any) -> Any:
        """Compute exact index of the rightmost non-pad token per row (safe for BOTH left- and right-padding!)."""
        torch = self._torch
        seq_len = int(attention_mask.shape[1])
        if seq_len <= 0:
            raise ValueError("Empty tokenized sequence (0 tokens); cannot extract hidden states or logits.")
        row_sums = attention_mask.sum(dim=1)
        if bool((row_sums <= 0).any().item()):
            raise ValueError("Empty prompt with 0 active attention tokens encountered in batch.")
        pos_idx = torch.arange(seq_len, device=attention_mask.device).unsqueeze(0)
        masked_pos = torch.where(attention_mask > 0, pos_idx, torch.full_like(pos_idx, -1))
        return masked_pos.max(dim=1).values.clamp(min=0)

    def encode_embeddings_only(self, texts: Sequence[str], *, batch_size: int = 32) -> np.ndarray:
        """Extract View-E embeddings strictly on untouched frozen `BASE` in bounded micro-batches (hooks closed!)."""
        torch = self._torch
        text_list = list(texts)
        if not text_list:
            return np.zeros((0, self.d_emb), dtype=np.float64)
        bs = max(1, int(batch_size))
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(None)
            if self._st_encoder is not None:
                return np.asarray(
                    self._st_encoder.encode(
                        text_list,
                        batch_size=bs,
                        normalize_embeddings=True,
                        show_progress_bar=False,
                    ),
                    dtype=np.float64,
                )
            chunks: List[np.ndarray] = []
            emb_layer = self.model.get_input_embeddings()
            with torch.no_grad():
                for start in range(0, len(text_list), bs):
                    sub = text_list[start : start + bs]
                    enc = self.tokenizer(
                        sub, return_tensors="pt", padding=True, truncation=True, max_length=512
                    ).to(self.device)
                    if int(enc["input_ids"].shape[1]) == 0:
                        chunks.append(np.zeros((len(sub), self.d_emb), dtype=np.float64))
                        continue
                    emb0 = emb_layer(enc["input_ids"]).to(torch.float32)
                    mask = enc["attention_mask"].unsqueeze(-1).to(torch.float32)
                    pooled = ((emb0 * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1.0)).to(torch.float64)
                    chunks.append(pooled.cpu().numpy())
            return np.vstack(chunks) if len(chunks) > 1 else chunks[0]
        finally:
            self.set_active_hook_ctx(prev_ctx)

    def encode_views_and_logits(self, prompts: Sequence[str]) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Extract Dual-View `(E, H)` and base logits strictly on untouched frozen `BASE` (hooks closed)."""
        e_vecs, h_last, _h_mid, logits = self.encode_all_views_and_logits(prompts)
        return e_vecs, h_last, logits

    def encode_all_views_and_logits(
        self, prompts: Sequence[str]
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """Single-pass extraction of `(E, H_last, H_mid, logits)` on untouched frozen `BASE`
        (`H_mid` at Layer `num_layers // 2`, safe for both left- and right-padding, hooks always closed!).
        """
        torch = self._torch
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(None)
            enc = self.tokenizer(list(prompts), return_tensors="pt", padding=True, truncation=True, max_length=512).to(
                self.device
            )
            seq_lens = self._last_real_token_positions(enc["attention_mask"])
            with torch.no_grad():
                out = self.model(**enc, output_hidden_states=True, use_cache=False)
                rows = torch.arange(len(prompts), device=self.device)
                h_last = out.hidden_states[-1][rows, seq_lens].to(torch.float64).cpu().numpy()
                mid_idx = max(1, min(len(out.hidden_states) - 2, self.num_layers // 2))
                mask = enc["attention_mask"].unsqueeze(-1).to(torch.float64)
                h_mid_t = out.hidden_states[mid_idx].to(torch.float64)
                h_mid = ((h_mid_t * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1.0)).cpu().numpy()
                logits = out.logits[rows, seq_lens].to(torch.float64).cpu().numpy()
                if self._st_encoder is not None:
                    e_vecs = np.asarray(
                        self._st_encoder.encode(list(prompts), normalize_embeddings=True, show_progress_bar=False),
                        dtype=np.float64,
                    )
                else:
                    emb0 = out.hidden_states[0].to(torch.float64)
                    e_vecs = ((emb0 * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1.0)).cpu().numpy()
            return e_vecs, h_last, h_mid, logits
        finally:
            self.set_active_hook_ctx(prev_ctx)

    def encode_layer_classw_states(self, prompts: Sequence[str]) -> List[np.ndarray]:
        """Extract untouched per-layer Class-W hidden states strictly on frozen `BASE` (hooks closed)."""
        torch = self._torch
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(None)
            enc = self.tokenizer(list(prompts), return_tensors="pt", padding=True, truncation=True, max_length=512).to(
                self.device
            )
            seq_lens = self._last_real_token_positions(enc["attention_mask"])
            with torch.no_grad():
                out = self.model(**enc, output_hidden_states=True, use_cache=False)
                rows = torch.arange(len(prompts), device=self.device)
                return [
                    out.hidden_states[l_idx][rows, seq_lens].to(torch.float64).cpu().numpy()
                    for l_idx in range(min(self.num_layers, len(out.hidden_states)))
                ]
        finally:
            self.set_active_hook_ctx(prev_ctx)

    def forward_deep_gesb_logits(
        self,
        prompt: str,
        base_h: np.ndarray,
        base_logits: np.ndarray,
        deep_bank: DeepCompositionalBankV2,
        open_gates: Sequence[str],
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Execute multi-layer on-device `GESB-Z` forward pass for active non-zero LoRA skills."""
        has_nonzero_deep = any(
            sid in deep_bank.active_skills
            and any(
                not deep_bank.is_layer_frozen(l_i) and deep_bank.active_skills[sid].p4_norms[l_i] > 0.0
                for l_i in range(deep_bank.num_layers)
            )
            for sid in open_gates
        )
        if not has_nonzero_deep:
            return base_h, base_logits

        if not self._hook_handles or self._attached_hook_mode != "gesb_z":
            self.attach_deep_compositional_bank(deep_bank)

        torch = self._torch
        hook_ctx: Dict[str, Any] = {
            "__gesb_hook_ctx__": True,
            "composition_mode": "gesb_z",
            "deep_bank": deep_bank,
            "base_query_ctx": {"open_gates": set(open_gates)},
            "active_override": tuple(open_gates),
            "safety_vetoed": False,
        }
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(hook_ctx)
            enc = self.tokenizer([prompt], return_tensors="pt", padding=True, truncation=True, max_length=512).to(
                self.device
            )
            last_pos = int(self._last_real_token_positions(enc["attention_mask"])[0].item())
            with torch.no_grad():
                out = self.model(**enc, output_hidden_states=True, use_cache=False)
                h_comp = out.hidden_states[-1][0, last_pos].to(torch.float64).cpu().numpy()
                z_comp = out.logits[0, last_pos].to(torch.float64).cpu().numpy()
            return h_comp, z_comp
        finally:
            self.set_active_hook_ctx(prev_ctx)

    def forward_exact_z_logits(
        self,
        prompt: str,
        base_h: np.ndarray,
        base_logits: np.ndarray,
        lora_manager: "HuggingFaceGatedLoRAManager",
        open_gates: Sequence[str],
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Execute multi-layer on-device Track-1 (`Ours-G v1`, `exact_z`) forward pass (`B13` 2.1 fix)."""
        active_exact = tuple(
            sid for sid in open_gates if sid in lora_manager.sidecars and len(lora_manager.sidecars[sid].modules) > 0
        )
        if not active_exact:
            return base_h, base_logits

        if not self._hook_handles or self._attached_hook_mode != "exact_z":
            self.attach_exact_quantized_lora_manager(lora_manager)

        torch = self._torch
        hook_ctx: Dict[str, Any] = {
            "__exact_z_hook_ctx__": True,
            "composition_mode": "exact_z",
            "selected_skill_ids": active_exact,
            "l_star": int(lora_manager.config.l_star),
            "safety_vetoed": False,
        }
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(hook_ctx)
            enc = self.tokenizer([prompt], return_tensors="pt", padding=True, truncation=True, max_length=512).to(
                self.device
            )
            last_pos = int(self._last_real_token_positions(enc["attention_mask"])[0].item())
            with torch.no_grad():
                out = self.model(**enc, output_hidden_states=True, use_cache=False)
                h_comp = out.hidden_states[-1][0, last_pos].to(torch.float64).cpu().numpy()
                z_comp = out.logits[0, last_pos].to(torch.float64).cpu().numpy()
            return h_comp, z_comp
        finally:
            self.set_active_hook_ctx(prev_ctx)

    def resolve_verbalizer_ids(self, verbalizers: Sequence[str]) -> List[int]:
        return resolve_distinct_verbalizer_token_ids(self.tokenizer, verbalizers)

    def decode_token_id(self, token_id: int) -> str:
        return str(self.tokenizer.decode([int(token_id)]))

    def generate_text(
        self,
        prompt: str,
        served_logits: np.ndarray,
        *,
        max_new_tokens: int = 32,
        is_base_passthrough: bool = False,
        active_hook_ctx: Optional[Dict[str, Any]] = None,
    ) -> str:
        torch = self._torch
        if int(max_new_tokens) <= 0:
            return ""
        if isinstance(active_hook_ctx, dict) and active_hook_ctx.get("safety_vetoed") is True:
            return "Refused"
        if is_base_passthrough and max_new_tokens > 1:
            prev_ctx = self.get_active_hook_ctx()
            try:
                self.set_active_hook_ctx(None)
                enc = self.tokenizer([prompt], return_tensors="pt", truncation=True, max_length=512).to(self.device)
                with torch.no_grad():
                    gen_ids = self.model.generate(
                        **enc, max_new_tokens=int(max_new_tokens), do_sample=False
                    )
                new_ids = gen_ids[0, enc["input_ids"].shape[1] :]
                return str(self.tokenizer.decode(new_ids, skip_special_tokens=True)).strip()
            finally:
                self.set_active_hook_ctx(prev_ctx)
        first_tok = int(np.argmax(served_logits))
        eos_id = getattr(self.tokenizer, "eos_token_id", None)
        if max_new_tokens <= 1 or (eos_id is not None and first_tok == int(eos_id)):
            return self.decode_token_id(first_tok).strip() if (eos_id is None or first_tok != int(eos_id)) else ""
        # Ensure the attached hook family matches active_hook_ctx (`exact_z` vs `gesb_z`)!
        if isinstance(active_hook_ctx, dict):
            req_mode = active_hook_ctx.get("composition_mode")
            if req_mode == "exact_z":
                mgr_ref = active_hook_ctx.get("lora_manager")
                if mgr_ref is not None and (not self._hook_handles or self._attached_hook_mode != "exact_z"):
                    self.attach_exact_quantized_lora_manager(mgr_ref)
            else:
                bank_ref = active_hook_ctx.get("deep_bank")
                if bank_ref is not None and (not self._hook_handles or self._attached_hook_mode != "gesb_z"):
                    self.attach_deep_compositional_bank(bank_ref)
        prev_ctx = self.get_active_hook_ctx()
        try:
            self.set_active_hook_ctx(active_hook_ctx)
            enc = self.tokenizer([prompt], return_tensors="pt", truncation=True, max_length=512).to(self.device)
            first_tensor = torch.tensor([[first_tok]], device=self.device, dtype=enc["input_ids"].dtype)
            inp = torch.cat([enc["input_ids"], first_tensor], dim=1)
            gen_kwargs: Dict[str, Any] = {
                "input_ids": inp,
                "max_new_tokens": max(0, int(max_new_tokens) - 1),
                "do_sample": False,
            }
            if "attention_mask" in enc:
                ones_col = torch.ones((enc["attention_mask"].shape[0], 1), device=self.device, dtype=enc["attention_mask"].dtype)
                gen_kwargs["attention_mask"] = torch.cat([enc["attention_mask"], ones_col], dim=1)
            with torch.no_grad():
                gen_ids = self.model.generate(**gen_kwargs)
            new_ids = gen_ids[0, enc["input_ids"].shape[1] :]
            return str(self.tokenizer.decode(new_ids, skip_special_tokens=True)).strip()
        finally:
            self.set_active_hook_ctx(prev_ctx)


@dataclass(frozen=True)
class _ServingSnapshot:
    """Immutable RCU-swapped serving view (`D_serve`) read lock-free by `generate()`."""

    epoch: int
    active_skill_ids: Tuple[str, ...]
    serve_digest: str
    router_table_sha256: str


@dataclass(frozen=True)
class SkillEnrollmentReport:
    skill_id: str
    admitted: bool
    reason: str
    lane: str
    role_key: str
    selected_head_tag: Optional[str] = None
    val_accuracy: Optional[float] = None
    w_cert_exact_nats: Optional[float] = None
    w_cert_plus_nats: Optional[float] = None
    tv_bound_plus: Optional[float] = None
    kl_bound_plus_nats: Optional[float] = None
    bhattacharyya_floor_plus: Optional[float] = None
    p4_lora_spectral_norm: Optional[float] = None
    persistent_bytes: int = 0
    ledger_entry_hash: str = ""
    evidence_verdict: Optional[EProcessVerdict] = None
    tier: str = RevocabilityTier.TIME_LOCKED.value
    pinned_epoch_id: int = 0
    compressed_64kib: bool = False


@dataclass(frozen=True)
class UnlearnReceipt:
    skill_id: str
    was_active: bool
    tombstoned: bool
    rcu_epoch: int
    ledger_entry_hash: str
    serve_digest: str
    audit_digest: str
    replayed_kv_sessions: int = 0


@dataclass(frozen=True)
class HotEqColdAuditReport:
    passed: bool
    survivors: Tuple[str, ...]
    hot_serve_digest: str
    cold_serve_digest: str
    hot_router_sha256: str
    cold_router_sha256: str
    hot_heads_sha256: str
    cold_heads_sha256: str
    hot_logits_sha256: str
    cold_logits_sha256: str
    max_abs_logit_diff: float
    checks: Dict[str, bool]


@dataclass(frozen=True)
class ConsolidationReceipt:
    mature_ids: Tuple[str, ...]
    class_w_digest: str
    ledger_entry_hash: str
    trunk_freeze_invariant: str
    audit_digest: str
    sleep_epoch_id: int = 1


@dataclass(frozen=True)
class ClassWEpochSnapshot:
    """Versioned immutable Class-W epoch snapshot committed at sleep cycle `epoch_id`.

    Preserves exact `Hot == Cold` deletion (`0` cross-epoch contamination) for active
    `.SingleRecordGDPR_ExactA2` and `.TimeLocked` revocable skills pinned to `epoch_id`
    across `100+` subsequent Class-W sleep consolidation cycles!
    """

    epoch_id: int
    h_projector: FrozenHViewProjector
    classw_metric: ClassWCovarianceMetric
    basis_codec: ImmutableClassWBasisCodec
    prior_theta_int: Tuple[int, ...]
    anchor_val_accuracy: float
    anchor_val_mse: float
    cumulative_n_pool: int
    graduated_skills: Tuple[str, ...]
    router_anchor: Optional[FrozenClassWRouterAnchor] = None

    def sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "epoch_id": self.epoch_id,
                    "h_projector_sha": self.h_projector.sha256(),
                    "classw_metric_sha": self.classw_metric.sha256(),
                    "basis_codec_sha": self.basis_codec.sha256(),
                    "prior_theta_int": list(self.prior_theta_int),
                    "cumulative_n_pool": self.cumulative_n_pool,
                    "graduated_skills": list(self.graduated_skills),
                }
            )
        )


@dataclass(frozen=True)
class SleepCycleReceipt:
    """Audit receipt emitted by `LifelongSleepEngine.sleep_consolidate_cycle`."""

    cycle_attempted: int
    committed: bool
    quarantined: bool
    new_epoch_id: int
    reason: str
    anchor_acc_before: float
    anchor_acc_after: float
    cumulative_acc_drift_pp: float
    homeostatic_fuel_remaining: int
    trunk_sha256: str
    epoch_snapshot_sha256: str
    ledger_entry_hash: str


class LifelongSleepEngine:
    """100-Cycle Provably Bounded Class-W Sleep Consolidation Engine (`LifelongJubilee v1`).

    Formal Lean 4 Lineage (`LifelongJubileeTrack4.lean`):
      - `sleep_100_cycle_bounded_drift` & `sleep_T_cycle_bounded_drift`:
        1. Trunk layers `<= l*` verified bit-frozen at every cycle (`trunk_freeze_ledger_survival`).
        2. Exact Abelian Z-Gram integer accumulation `(G_W, r_W, n_W)` in `Z` + single Bareiss RNE
           round (`0` EMA anchor decay, `0` cycle-batching non-associativity).
        3. `RevocabilityTier` + `RootCredential` HMAC consent gate (`0` GDPR graduations, `0`
           unconsented consolidations).
        4. Versioned immutable `epochs[0..T]` snapshot registry (`0` cross-epoch contamination on
           epoch-pinned `.SingleRecordGDPR_ExactA2` revocable skills).
        5. `HomeostaticFuelAccount` fail-closed quarantine whenever Class-W anchor retention drops
           beyond `max_retention_drift` (`epsilon`, default `0.01` = `1.0 pp`).
    """

    def __init__(
        self,
        *,
        d_zgram: int,
        trunk_weights: np.ndarray,
        g_final: np.ndarray,
        init_cw_E: np.ndarray,
        init_cw_H: np.ndarray,
        init_zgram_datasets: Sequence[Tuple[np.ndarray, np.ndarray]],
        anchor_eval_fn: Callable[[np.ndarray], Tuple[float, float]],
        root_credential: Optional[RootCredential] = None,
        ledger: Optional[TwoWorldLedger] = None,
        max_cycles: int = 100,
        max_retention_drift: float = 0.01,
        max_peak_drawdown: Optional[float] = 0.02,
        max_mse_growth_factor: Optional[float] = 10.0,
        rescue_fuel: int = 3,
        ridge_int: int = 12 * (ZGRAM_GRID_SCALE ** 2),
        shrink_ridge_int: int = 48 * (ZGRAM_GRID_SCALE ** 2),
        m_E: int = 256,
        m_H: int = 256,
        r_E: int = 4,
        r_H: int = 9,
    ) -> None:
        self.d_zgram = int(d_zgram)
        self._trunk_ref = np.array(trunk_weights, dtype=np.float64, copy=True)
        self._trunk_ref.setflags(write=False)
        self.trunk_sha256_0 = sha256_array(self._trunk_ref, normalize_signed_zero=True)
        self.g_final = np.array(g_final, dtype=np.float64, copy=True)
        self.g_final.setflags(write=False)
        self.root_credential = root_credential or RootCredential.generate()
        self.ledger = ledger if ledger is not None else TwoWorldLedger(root_credential=self.root_credential)
        self.anchor_eval_fn = anchor_eval_fn
        self.max_retention_drift = float(max_retention_drift)
        if not math.isfinite(self.max_retention_drift) or self.max_retention_drift < 0.0:
            raise ValueError(f"max_retention_drift must be finite and non-negative, got {max_retention_drift!r}.")
        self.max_peak_drawdown: Optional[float] = (
            None if max_peak_drawdown is None else float(max_peak_drawdown)
        )
        if self.max_peak_drawdown is not None and (
            not math.isfinite(self.max_peak_drawdown) or self.max_peak_drawdown < 0.0
        ):
            raise ValueError(
                f"max_peak_drawdown must be None or finite >= 0, got {max_peak_drawdown!r}."
            )
        self.max_mse_growth_factor: Optional[float] = (
            None if max_mse_growth_factor is None else float(max_mse_growth_factor)
        )
        if self.max_mse_growth_factor is not None and (
            not math.isfinite(self.max_mse_growth_factor) or self.max_mse_growth_factor <= 0.0
        ):
            raise ValueError(
                f"max_mse_growth_factor must be None or finite > 0, got {max_mse_growth_factor!r}."
            )
        self.ridge_int = int(ridge_int)
        self.shrink_ridge_int = int(shrink_ridge_int)
        self.m_E, self.m_H, self.r_E, self.r_H = int(m_E), int(m_H), int(r_E), int(r_H)

        if int(max_cycles) < 1:
            raise ValueError(f"max_cycles must be >= 1, got {max_cycles!r}.")
        self.fuel_account = HomeostaticFuelAccount(
            capacity=int(max_cycles),
            eta=1,
            high_water=0,
            depth=0,
            rescue_fuel=rescue_fuel,
        )
        self.quarantined_lockdown: bool = False
        self.unauthorized_attempts_blocked: int = 0
        self._consumed_sleep_tokens: Set[str] = set()
        self._sleep_quarantine_count: int = 0

        self.G_W: List[List[int]] = [[0] * self.d_zgram for _ in range(self.d_zgram)]
        self.r_W: List[int] = [0] * self.d_zgram
        self.n_W: int = 0
        for X_cw, y_cw in init_zgram_datasets:
            G_c, r_c, n_c = compute_exact_z_gram(
                quantize_to_int_grid(X_cw, ZGRAM_GRID_SCALE),
                quantize_vec_to_int_grid(y_cw, ZGRAM_GRID_SCALE),
            )
            for i in range(self.d_zgram):
                self.r_W[i] += r_c[i]
                for j in range(self.d_zgram):
                    self.G_W[i][j] += G_c[i][j]
            self.n_W += n_c

        theta_0 = solve_z_gram_ridge_rne(self.G_W, self.r_W, self.ridge_int, grid_scale=ZGRAM_GRID_SCALE)
        theta_0_int = tuple(quantize_vec_to_int_grid(np.asarray(theta_0, dtype=np.float64), ZGRAM_GRID_SCALE))

        self._cw_E_anchor = np.array(init_cw_E, dtype=np.float64, copy=True)
        self._cw_H_anchor = np.array(init_cw_H, dtype=np.float64, copy=True)
        h_proj_0 = fit_frozen_h_view_projector(self.g_final, self._cw_H_anchor)
        h_proj_0.g_safe.setflags(write=False)
        h_proj_0.mu_cw_unw.setflags(write=False)
        cw_metric_0 = fit_classw_covariance_metric(self._cw_H_anchor, eps=0.02)
        cw_metric_0.H_tilde.setflags(write=False)
        codec_0 = ImmutableClassWBasisCodec.fit_from_class_w(
            self._cw_E_anchor,
            self._cw_H_anchor,
            self.g_final,
            h_proj_0,
            epoch_id=0,
            m_E=self.m_E,
            m_H=self.m_H,
            r_E=self.r_E,
            r_H=self.r_H,
        )
        acc_0, mse_0 = self.anchor_eval_fn(np.asarray(theta_0, dtype=np.float64))
        acc_0_f, mse_0_f = float(acc_0), float(mse_0)
        if not (math.isfinite(acc_0_f) and math.isfinite(mse_0_f)):
            raise ValueError(f"Initial anchor_eval_fn returned non-finite values: acc={acc_0!r}, mse={mse_0!r}.")
        router_anchor_0 = fit_frozen_classw_router_anchor(
            self.g_final,
            self._cw_E_anchor,
            self._cw_H_anchor,
            pinned_epoch_id=0,
        )
        snap_0 = ClassWEpochSnapshot(
            epoch_id=0,
            h_projector=h_proj_0,
            classw_metric=cw_metric_0,
            basis_codec=codec_0,
            prior_theta_int=theta_0_int,
            anchor_val_accuracy=acc_0_f,
            anchor_val_mse=mse_0_f,
            cumulative_n_pool=self.n_W,
            graduated_skills=(),
            router_anchor=router_anchor_0,
        )
        self.epochs: Dict[int, ClassWEpochSnapshot] = {0: snap_0}
        self.current_epoch_id: int = 0
        self.peak_anchor_accuracy: float = acc_0_f

        self.active_artifacts: Dict[str, CompressedSkillArtifact] = {}
        self.active_zgrams: Dict[str, Tuple[List[List[int]], List[int], int]] = {}

    @property
    def anchor_accuracy_0(self) -> float:
        return self.epochs[0].anchor_val_accuracy

    def verify_trunk_bit_frozen(self, current_trunk: np.ndarray) -> bool:
        return hmac.compare_digest(
            sha256_array(np.asarray(current_trunk, dtype=np.float64), normalize_signed_zero=True),
            self.trunk_sha256_0,
        )

    def enroll_revocable_skill(
        self,
        artifact: CompressedSkillArtifact,
        X_zgram: np.ndarray,
        y_zgram: np.ndarray,
    ) -> bool:
        if artifact.pinned_epoch_id not in self.epochs:
            raise ValueError(f"Unknown pinned Class-W epoch {artifact.pinned_epoch_id}.")
        # Validate and compute exact Z-Gram BEFORE mutating ledger or active_artifacts (100% atomic).
        X_q = quantize_to_int_grid(X_zgram, ZGRAM_GRID_SCALE)
        y_q = quantize_vec_to_int_grid(y_zgram, ZGRAM_GRID_SCALE)
        if len(X_q) == 0:
            raise ValueError("Cannot enroll revocable skill with empty X_zgram.")
        if len(X_q[0]) != self.d_zgram:
            raise ValueError(
                f"Skill {artifact.skill_id!r} X_zgram feature dim {len(X_q[0])} != d_zgram={self.d_zgram}."
            )
        zgram = compute_exact_z_gram(X_q, y_q)

        admitted, _, _ = self.ledger.enroll_skill(
            skill_id=artifact.skill_id,
            payload_sha256=artifact.canonical_digest(),
            role_key=artifact.role_key,
            tier=artifact.tier,
            unlock_cycle=artifact.unlock_cycle,
            pinned_epoch_id=artifact.pinned_epoch_id,
        )
        if not admitted:
            return False
        self.active_artifacts[artifact.skill_id] = artifact
        self.active_zgrams[artifact.skill_id] = zgram
        return True

    def excise_revocable_skill(self, skill_id: str) -> bool:
        self.ledger.excise_skill(skill_id)
        removed = self.active_artifacts.pop(skill_id, None)
        self.active_zgrams.pop(skill_id, None)
        return removed is not None

    def solve_revocable_shrink(self, skill_id: str) -> List[float]:
        """Solve Wall-4 `Shrink` strictly against the skill's OWN pinned Class-W epoch snapshot!"""
        art = self.active_artifacts[skill_id]
        snap = self.epochs[art.pinned_epoch_id]
        G_c, r_c, _ = self.active_zgrams[skill_id]
        return solve_z_gram_ridge_rne(
            G_c,
            r_c,
            self.shrink_ridge_int,
            prior_int=snap.prior_theta_int,
            grid_scale=ZGRAM_GRID_SCALE,
        )

    def issue_sleep_consent_token(self, mature_ids: Sequence[str]) -> str:
        canonical_ids = sorted(set(str(s) for s in mature_ids))
        parent_snap = self.epochs[self.current_epoch_id]
        payload = sha256_bytes(
            canonical_json_bytes(
                {
                    "parent_epoch_id": self.current_epoch_id,
                    "parent_epoch_sha256": parent_snap.sha256(),
                    "sleep_quarantine_count": int(self._sleep_quarantine_count),
                    "mature_ids": canonical_ids,
                }
            )
        )
        return self.root_credential.issue_consent_token("sleep_consolidate_v1", payload)

    def sleep_consolidate_cycle(
        self,
        mature_ids: Sequence[str],
        *,
        consent_token: Optional[str],
        current_trunk_weights: np.ndarray,
    ) -> SleepCycleReceipt:
        """Execute ONE guarded Class-W sleep-consolidation cycle with fail-closed quarantine."""
        cur_snap = self.epochs[self.current_epoch_id]
        acc_before = cur_snap.anchor_val_accuracy

        if not self.verify_trunk_bit_frozen(current_trunk_weights):
            self.quarantined_lockdown = True
            raise RuntimeError("TRUNK_FREEZE_VIOLATION: trunk layers <= l* mutated!")

        if self.quarantined_lockdown:
            return SleepCycleReceipt(
                cycle_attempted=self.current_epoch_id + 1,
                committed=False,
                quarantined=True,
                new_epoch_id=self.current_epoch_id,
                reason="REJECT_QUARANTINE_LOCKDOWN",
                anchor_acc_before=acc_before,
                anchor_acc_after=acc_before,
                cumulative_acc_drift_pp=round(max(0.0, self.anchor_accuracy_0 - acc_before) * 100.0, 6),
                homeostatic_fuel_remaining=self.fuel_account.fuel(),
                trunk_sha256=self.trunk_sha256_0,
                epoch_snapshot_sha256=cur_snap.sha256(),
                ledger_entry_hash="",
            )

        if self.fuel_account.high_water + self.fuel_account.eta > self.fuel_account.capacity:
            self.quarantined_lockdown = True
            return SleepCycleReceipt(
                cycle_attempted=self.current_epoch_id + 1,
                committed=False,
                quarantined=True,
                new_epoch_id=self.current_epoch_id,
                reason="REJECT_CAPACITY_EXHAUSTED",
                anchor_acc_before=acc_before,
                anchor_acc_after=acc_before,
                cumulative_acc_drift_pp=round(max(0.0, self.anchor_accuracy_0 - acc_before) * 100.0, 6),
                homeostatic_fuel_remaining=self.fuel_account.fuel(),
                trunk_sha256=self.trunk_sha256_0,
                epoch_snapshot_sha256=cur_snap.sha256(),
                ledger_entry_hash="",
            )

        canonical_ids = sorted(set(str(s) for s in mature_ids))
        if not canonical_ids:
            raise ValueError("mature_ids must be non-empty.")

        tok_digest = (
            sha256_bytes(consent_token.encode("utf-8"))
            if isinstance(consent_token, str) and len(consent_token) == 64
            else ""
        )
        if tok_digest and tok_digest in self._consumed_sleep_tokens:
            self.unauthorized_attempts_blocked += 1
            raise PermissionError(
                "REPLAY_DETECTED: sleep consolidation consent token was already consumed or quarantined."
            )

        expected_payload = sha256_bytes(
            canonical_json_bytes(
                {
                    "parent_epoch_id": self.current_epoch_id,
                    "parent_epoch_sha256": cur_snap.sha256(),
                    "sleep_quarantine_count": int(self._sleep_quarantine_count),
                    "mature_ids": canonical_ids,
                }
            )
        )
        consent_ok = self.root_credential.verify_consent_token(
            "sleep_consolidate_v1", expected_payload, consent_token
        )

        for sid in canonical_ids:
            if sid not in self.active_artifacts or not self.ledger.cstar.is_live(sid):
                self.unauthorized_attempts_blocked += 1
                raise PermissionError(f"Skill {sid!r} is not an active untombstoned skill.")
            art = self.active_artifacts[sid]
            ok, reason = can_graduate_to_class_w(
                current_cycle=self.current_epoch_id,
                tier=art.tier,
                unlock_cycle=art.unlock_cycle,
                consent_valid=consent_ok,
            )
            if not ok:
                self.unauthorized_attempts_blocked += 1
                raise PermissionError(f"Sleep consolidation blocked for {sid!r}: {reason}")

        # Consume the single-use sleep token immediately upon authorization (before drift check),
        # preventing a quarantined token from being replayed to drain `rescue_fuel` into lockdown!
        self._consumed_sleep_tokens.add(tok_digest)

        G_cand = [row[:] for row in self.G_W]
        r_cand = self.r_W[:]
        n_cand = self.n_W
        for sid in canonical_ids:
            G_c, r_c, n_c = self.active_zgrams[sid]
            for i in range(self.d_zgram):
                r_cand[i] += r_c[i]
                for j in range(self.d_zgram):
                    G_cand[i][j] += G_c[i][j]
            n_cand += n_c

        theta_cand = solve_z_gram_ridge_rne(G_cand, r_cand, self.ridge_int, grid_scale=ZGRAM_GRID_SCALE)
        acc_cand_raw, mse_cand_raw = self.anchor_eval_fn(np.asarray(theta_cand, dtype=np.float64))
        acc_cand = float(acc_cand_raw)
        mse_cand = float(mse_cand_raw)

        nonfinite_eval = not (math.isfinite(acc_cand) and math.isfinite(mse_cand))
        if nonfinite_eval:
            should_quarantine = True
            cum_drop = 1.0
            quarantine_reason = "QUARANTINED_NONFINITE_ANCHOR_EVAL"
        else:
            cum_drop = max(0.0, self.anchor_accuracy_0 - acc_cand)
            peak_drop = max(0.0, self.peak_anchor_accuracy - acc_cand)
            mse_0 = self.epochs[0].anchor_val_mse
            mse_limit = (
                max(self.max_mse_growth_factor * max(mse_0, 1e-6), mse_0 + 1.0)
                if self.max_mse_growth_factor is not None
                else float("inf")
            )
            if cum_drop > self.max_retention_drift:
                should_quarantine = True
                quarantine_reason = f"QUARANTINED_RETENTION_DRIFT:{cum_drop:.4f}>{self.max_retention_drift:.4f}"
            elif self.max_peak_drawdown is not None and peak_drop > self.max_peak_drawdown:
                should_quarantine = True
                quarantine_reason = f"QUARANTINED_PEAK_DRAWDOWN:{peak_drop:.4f}>{self.max_peak_drawdown:.4f}"
            elif mse_cand > mse_limit:
                should_quarantine = True
                quarantine_reason = f"QUARANTINED_ANCHOR_MSE_EXPLOSION:{mse_cand:.4f}>{mse_limit:.4f}"
            else:
                should_quarantine = False
                quarantine_reason = ""

        if should_quarantine:
            self._sleep_quarantine_count += 1
            if self.fuel_account.rescue_fuel > 0:
                rem_fuel = self.fuel_account.resuscitate()
                if self.fuel_account.rescue_fuel == 0:
                    self.quarantined_lockdown = True
            else:
                self.quarantined_lockdown = True
                rem_fuel = self.fuel_account.fuel()
            ev = self.ledger.record_sleep_quarantine(
                skill_ids=canonical_ids,
                attempted_cycle=self.current_epoch_id + 1,
                cumulative_drift=cum_drop,
                max_drift_limit=self.max_retention_drift,
            )
            return SleepCycleReceipt(
                cycle_attempted=self.current_epoch_id + 1,
                committed=False,
                quarantined=True,
                new_epoch_id=self.current_epoch_id,
                reason=quarantine_reason,
                anchor_acc_before=acc_before,
                anchor_acc_after=acc_before,
                cumulative_acc_drift_pp=round(max(0.0, self.anchor_accuracy_0 - acc_before) * 100.0, 6),
                homeostatic_fuel_remaining=rem_fuel,
                trunk_sha256=self.trunk_sha256_0,
                epoch_snapshot_sha256=cur_snap.sha256(),
                ledger_entry_hash=ev.entry_hash,
            )

        next_epoch = self.current_epoch_id + 1
        theta_cand_int = tuple(
            quantize_vec_to_int_grid(np.asarray(theta_cand, dtype=np.float64), ZGRAM_GRID_SCALE)
        )
        new_codec = ImmutableClassWBasisCodec.fit_from_class_w(
            self._cw_E_anchor,
            self._cw_H_anchor,
            self.g_final,
            cur_snap.h_projector,
            epoch_id=next_epoch,
            m_E=self.m_E,
            m_H=self.m_H,
            r_E=self.r_E,
            r_H=self.r_H,
        )
        new_snap = ClassWEpochSnapshot(
            epoch_id=next_epoch,
            h_projector=cur_snap.h_projector,
            classw_metric=cur_snap.classw_metric,
            basis_codec=new_codec,
            prior_theta_int=theta_cand_int,
            anchor_val_accuracy=acc_cand,
            anchor_val_mse=mse_cand,
            cumulative_n_pool=n_cand,
            graduated_skills=tuple(canonical_ids),
            router_anchor=cur_snap.router_anchor,
        )

        # Keep ledger.sleep_cycle synchronized with sleep_engine.current_epoch_id, and commit
        # ledger BEFORE advancing homeostatic fuel so a ledger failure never desyncs fuel_account!
        prev_ledger_cycle = self.ledger.sleep_cycle
        self.ledger.sleep_cycle = self.current_epoch_id
        try:
            ledger_payload = self.ledger.consolidation_consent_payload(
                canonical_ids,
                new_snap.sha256(),
                graduate_from_revocable=True,
            )
            ledger_consent = self.root_credential.issue_consent_token("consolidate_to_class_w", ledger_payload)
            ev = self.ledger.record_consolidation(
                skill_ids=canonical_ids,
                consent_token=ledger_consent,
                class_w_digest=new_snap.sha256(),
                graduate_from_revocable=True,
            )
        except Exception:
            self.ledger.sleep_cycle = prev_ledger_cycle
            raise

        rem_fuel = self.fuel_account.promote(self.fuel_account.high_water + self.fuel_account.eta)
        for sid in canonical_ids:
            self.active_artifacts.pop(sid, None)
            self.active_zgrams.pop(sid, None)

        self.G_W = G_cand
        self.r_W = r_cand
        self.n_W = n_cand
        self.epochs[next_epoch] = new_snap
        self.current_epoch_id = next_epoch
        if acc_cand > self.peak_anchor_accuracy:
            self.peak_anchor_accuracy = acc_cand

        return SleepCycleReceipt(
            cycle_attempted=next_epoch,
            committed=True,
            quarantined=False,
            new_epoch_id=next_epoch,
            reason="COMMITTED_CLASS_W_EPOCH",
            anchor_acc_before=acc_before,
            anchor_acc_after=acc_cand,
            cumulative_acc_drift_pp=round(cum_drop * 100.0, 6),
            homeostatic_fuel_remaining=rem_fuel,
            trunk_sha256=self.trunk_sha256_0,
            epoch_snapshot_sha256=new_snap.sha256(),
            ledger_entry_hash=ev.entry_hash,
        )


def _normalize_dataset(
    data: Sequence[Union[Dict[str, Any], Tuple[str, Any]]],
    verbalizers: Optional[Sequence[str]] = None,
) -> Tuple[List[str], List[int], List[str]]:
    """Normalize flexible `(prompt, label)` or `{'prompt'|'text': ..., 'label'|'target': ...}` records."""
    prompts: List[str] = []
    raw_labels: List[Any] = []
    for item in data:
        if isinstance(item, dict):
            if "prompt" in item:
                prompts.append(str(item["prompt"]))
            elif "text" in item:
                prompts.append(str(item["text"]))
            else:
                raise KeyError("Dataset dict record must contain 'prompt' or 'text'.")
            raw_labels.append(item["label"] if "label" in item else item["target"])
        else:
            prompts.append(str(item[0]))
            raw_labels.append(item[1])

    def _is_nonbool_int(x: Any) -> bool:
        return isinstance(x, (int, np.integer)) and not isinstance(x, bool)

    if verbalizers is not None:
        verb_list = [str(v) for v in verbalizers]
    else:
        if raw_labels and all(_is_nonbool_int(lbl) for lbl in raw_labels):
            int_vals = [int(lbl) for lbl in raw_labels]
            if any(v < 0 for v in int_vals):
                raise ValueError("Integer class labels must be non-negative.")
            n_cls = max(int_vals) + 1
            verb_list = [str(i) for i in range(n_cls)]
        else:
            verb_list = sorted({str(lbl) for lbl in raw_labels})

    lbl_to_idx = {v: i for i, v in enumerate(verb_list)}
    y_local: List[int] = []
    for lbl in raw_labels:
        if _is_nonbool_int(lbl):
            iv = int(lbl)
            if iv < 0 or iv >= len(verb_list):
                raise ValueError(f"Integer label {iv} out of range [0, {len(verb_list) - 1}].")
            y_local.append(iv)
        else:
            key = str(lbl)
            if key not in lbl_to_idx:
                raise KeyError(f"Label {lbl!r} not found in verbalizers {verb_list!r}.")
            y_local.append(lbl_to_idx[key])
    return prompts, y_local, verb_list


class ContinualLLM:
    """Unified 5-Plane Continual Learning Engine (`D_audit -> D_serve`).

    Unifies:
      - Plane 1 (`TwoWorldLedger`): hash-chained WAL + C* sticky tombstones + root consent
      - Plane 2 (`DualViewCStarRouter`): FrozenHViewProjector + Dual-View (E+H) + 16D OOF
        Subspace Gate + Frozen-Codebook `O(log K)` Exact-Deletion Index + `Safety ≻ Content ⊕ Format`
      - Plane 3 (`data_plane`): Class-W L-BFGS Convex Residual Sidecars + Gain-Weighted Lemma C +
        Hard-`p4`-Capped 28-Layer Gated LoRA + Exact `2^-12` Integer Compositional Sum
      - Plane 4 (`EvidenceGate`): Xu-Ramdas e-LOND / V2 FWER + Ville Stop + VRF + Root Sybil Metering
      - Plane 5 (`ThreeSlotRCUPool` + `AtomicWALStore`): Lock-free 3-slot RCU snapshot swaps & crash-safe WAL
    """

    def __init__(
        self,
        backend: BaseModelBackend,
        *,
        class_w_prompts: Optional[Sequence[str]] = None,
        router_config: Optional[RouterConfig] = None,
        root_credential: Optional[RootCredential] = None,
        wal_dir: Optional[Path | str] = None,
        evidence_tier: str = "fdr_elond",
        safety_refusal_text: str = DEFAULT_SAFETY_REFUSAL,
        enable_64kib_codec: bool = False,
        deep_lora_l_star: Optional[int] = None,
        deep_frame_mode: str = "auto",
        deep_r_principal: int = 16,
        deep_composition_mode: str = "gesb_z",
        generative_lora_config: Optional[GenerativeLoRAConfig] = None,
        _precomputed_class_w: Optional[Tuple[FrozenHViewProjector, ClassWCovarianceMetric, np.ndarray]] = None,
        _precomputed_codecs: Optional[Dict[int, ImmutableClassWBasisCodec]] = None,
        _precomputed_frames: Optional[Tuple[FrozenClassWFrame, ...]] = None,
        _precomputed_router_anchor: Optional[FrozenClassWRouterAnchor] = None,
        _attach_backend_hooks: bool = True,
    ) -> None:
        if deep_composition_mode not in ("gesb_z", "exact_z"):
            raise ValueError(
                f"deep_composition_mode must be 'gesb_z' or 'exact_z', got {deep_composition_mode!r}."
            )
        self.backend = backend
        self.safety_refusal_text = str(safety_refusal_text)
        self.enable_64kib_codec = bool(enable_64kib_codec)
        if deep_lora_l_star is not None and generative_lora_config is not None:
            if int(deep_lora_l_star) != int(generative_lora_config.l_star):
                raise ValueError(
                    f"Conflicting trunk-freeze l_star: deep_lora_l_star={int(deep_lora_l_star)} "
                    f"!= generative_lora_config.l_star={int(generative_lora_config.l_star)}."
                )
            self.deep_lora_l_star: Optional[int] = int(deep_lora_l_star)
            self.generative_lora_config: GenerativeLoRAConfig = generative_lora_config
        elif generative_lora_config is not None:
            self.deep_lora_l_star = int(generative_lora_config.l_star)
            self.generative_lora_config = generative_lora_config
        elif deep_lora_l_star is not None:
            self.deep_lora_l_star = int(deep_lora_l_star)
            self.generative_lora_config = GenerativeLoRAConfig(l_star=self.deep_lora_l_star)
        elif int(backend.num_layers) > 20:
            # 28-layer production scale: freeze trunk 0..19 consistently across Track 1 and Track 3
            self.deep_lora_l_star = 19
            self.generative_lora_config = GenerativeLoRAConfig(l_star=19)
        else:
            # Small <=20-layer offline demo: keep Track 1 & Track 3 consistent (no frozen layers)
            self.deep_lora_l_star = -1
            self.generative_lora_config = GenerativeLoRAConfig(l_star=-1)
        self.deep_frame_mode: str = str(deep_frame_mode)
        self.deep_r_principal: int = int(deep_r_principal)
        self.deep_composition_mode: str = str(deep_composition_mode)
        self.root_credential = root_credential or RootCredential.generate()
        self.ledger = TwoWorldLedger(root_credential=self.root_credential, wal_dir=wal_dir)
        self.evidence_gate = EvidenceGate(root_credential=self.root_credential, tier=evidence_tier)

        # Immutable Epoch-0 Class-W fixtures fitted ONCE on disjoint neutral prompts (ZERO task data!)
        self.g_final = self.backend.get_rmsnorm_gain()
        cw_prompts = list(class_w_prompts) if class_w_prompts is not None else list(DEFAULT_CLASS_W_PROMPTS)
        cw_H_init: Optional[np.ndarray] = None
        cw_Hm_init: Optional[np.ndarray] = None
        if _precomputed_class_w is not None:
            self.h_projector, self.classw_metric, self._cw_E = _precomputed_class_w
        else:
            if hasattr(self.backend, "encode_all_views_and_logits"):
                cw_E, cw_H, cw_Hm, _ = self.backend.encode_all_views_and_logits(cw_prompts)  # type: ignore[attr-defined]
                cw_Hm_init = cw_Hm
            else:
                cw_E, cw_H, _ = self.backend.encode_views_and_logits(cw_prompts)
            cw_H_init = cw_H
            self.h_projector = fit_frozen_h_view_projector(self.g_final, cw_H)
            self.classw_metric = fit_classw_covariance_metric(cw_H, eps=0.02)
            self._cw_E = cw_E

        self._cw_H_anchor = (
            cw_H_init
            if cw_H_init is not None
            else (
                self.classw_metric.H_tilde
                * math.sqrt(self.classw_metric.trace_scale * float(max(self.classw_metric.H_tilde.shape[0], 1)))
            )
        )
        # Prompt-7 Guard #2: auto-select compact_64kib router profile when enable_64kib_codec=True
        if router_config is not None:
            self.router_config = router_config
        elif self.enable_64kib_codec:
            self.router_config = RouterConfig.compact_64kib()
        else:
            self.router_config = RouterConfig()

        # Prompt-7 Guard #1: FrozenClassWRouterAnchor is strictly immutable at Epoch 0 across all sleep cycles!
        if _precomputed_router_anchor is not None:
            self.class_w_anchor: FrozenClassWRouterAnchor = _precomputed_router_anchor
        else:
            self.class_w_anchor = fit_frozen_classw_router_anchor(
                self.g_final,
                self._cw_E,
                self._cw_H_anchor,
                texts_classw=cw_prompts,
                H_mid_classw=cw_Hm_init,
                subspace_k=self.router_config.subspace_k,
                lw_shrink=self.router_config.ppca_cw_lw_shrink,
                eps_cov=self.router_config.ppca_eps_cov,
                sketch_dim=self.router_config.payload_sketch_dim,
                pinned_epoch_id=0,
            )

        if _precomputed_codecs is not None:
            self.basis_codecs: Dict[int, ImmutableClassWBasisCodec] = dict(_precomputed_codecs)
        else:
            self.basis_codecs = {
                0: ImmutableClassWBasisCodec.fit_from_class_w(
                    self._cw_E,
                    self._cw_H_anchor,
                    self.g_final,
                    self.h_projector,
                    epoch_id=0,
                )
            }
        self.current_sleep_epoch: int = max(self.basis_codecs.keys(), default=0)

        if _precomputed_frames is not None:
            self.classw_frames: Tuple[FrozenClassWFrame, ...] = tuple(_precomputed_frames)
        else:
            if hasattr(self.backend, "encode_layer_classw_states"):
                layer_cw_list = list(self.backend.encode_layer_classw_states(cw_prompts))  # type: ignore[attr-defined]
            else:
                layer_cw_list = [
                    self._cw_H_anchor + 0.01 * float(l_idx)
                    for l_idx in range(self.backend.num_layers)
                ]
            while len(layer_cw_list) < self.backend.num_layers:
                layer_cw_list.append(self._cw_H_anchor)
            r_eff = min(self.deep_r_principal, max(1, self.backend.d_model // 2))
            self.classw_frames = tuple(
                fit_frozen_classw_frame(
                    layer_cw_list[l_idx],
                    r_principal=r_eff,
                    tail_block_size=16,
                    frame_mode=self.deep_frame_mode,
                    completion_seed=20261211 + l_idx,
                )
                for l_idx in range(self.backend.num_layers)
            )

        enc_text_fn = (
            self.backend.encode_embeddings_only  # type: ignore[attr-defined]
            if hasattr(self.backend, "encode_embeddings_only")
            else None
        )
        self.router = DualViewCStarRouter(
            config=self.router_config,
            h_projector=self.h_projector,
            class_w_anchor=self.class_w_anchor,
            cstar=self.ledger.cstar,
            dim_e=self.backend.d_emb,
            class_w_embeddings=self._cw_E,
            encode_text_fn=enc_text_fn,
        )
        self.comp_bank = ExactCompositionalBank(
            vocab_size=self.backend.vocab_size,
            cstar=self.ledger.cstar,
        )
        self.deep_lora_bank = DeepCompositionalBankV2(
            self.classw_frames,
            l_star=self.deep_lora_l_star,
            cstar=self.ledger.cstar,
        )
        self.exact_lora_sidecars: Dict[str, ExactQuantized28LayerLoRASidecar] = {}
        self.hf_lora_manager: Optional[HuggingFaceGatedLoRAManager] = None
        if isinstance(self.backend, HuggingFaceBackend):
            self.hf_lora_manager = HuggingFaceGatedLoRAManager(
                hf_backend=self.backend,
                config=self.generative_lora_config,
                cstar=self.ledger.cstar,
                attach_immediately=(_attach_backend_hooks and self.deep_composition_mode == "exact_z"),
            )
        if (
            _attach_backend_hooks
            and self.deep_composition_mode == "gesb_z"
            and hasattr(self.backend, "attach_deep_compositional_bank")
        ):
            self.backend.attach_deep_compositional_bank(self.deep_lora_bank)  # type: ignore[attr-defined]

        self.heads: Dict[str, ConvexResidualHead] = {}
        self.compressed_artifacts: Dict[str, CompressedSkillArtifact] = {}
        self.lora_sidecars: Dict[str, Union[Gated28LayerLoRASidecar, Compressed28LayerLoRASidecar]] = {}
        self.kv_sessions: Dict[str, Dict[str, Any]] = {}
        self._enrollment_specs: Dict[str, Dict[str, Any]] = {}  # D_audit replay records for Hot == Cold audits

        # Refusal logit vector (deterministic spike on refusal token)
        ref_ids = self.backend.resolve_verbalizer_ids([" Refused"])
        self._refusal_logits = np.full(self.backend.vocab_size, -20.0, dtype=np.float32)
        self._refusal_logits[ref_ids[0]] = 20.0

        # Plane 5: 3-Slot Lock-Free RCU Swap Pool over immutable D_serve snapshots
        init_snap = self._build_snapshot(epoch=0)
        self.rcu_pool: ThreeSlotRCUPool[_ServingSnapshot] = ThreeSlotRCUPool(init_snap, n_slots=3)

    @classmethod
    def from_pretrained(
        cls,
        model_name_or_path: str,
        *,
        encoder_name: Optional[str] = "BAAI/bge-m3",
        class_w_prompts: Optional[Sequence[str]] = None,
        router_config: Optional[RouterConfig] = None,
        root_credential: Optional[RootCredential] = None,
        wal_dir: Optional[Path | str] = None,
        evidence_tier: str = "fdr_elond",
        device: str = "auto",
        torch_dtype: str = "bfloat16",
        trust_remote_code: bool = False,
        deep_lora_l_star: Optional[int] = None,
        deep_frame_mode: str = "auto",
        deep_r_principal: int = 64,
        deep_composition_mode: str = "gesb_z",
        generative_lora_config: Optional[GenerativeLoRAConfig] = None,
    ) -> "ContinualLLM":
        """Drop-in HuggingFace / PyTorch constructor (e.g. `Qwen/Qwen2.5-7B-Instruct`)."""
        backend = HuggingFaceBackend(
            model_name_or_path=model_name_or_path,
            encoder_name=encoder_name,
            device=device,
            torch_dtype=torch_dtype,
            trust_remote_code=trust_remote_code,
        )
        return cls(
            backend=backend,
            class_w_prompts=class_w_prompts,
            router_config=router_config,
            root_credential=root_credential,
            wal_dir=wal_dir,
            evidence_tier=evidence_tier,
            deep_lora_l_star=deep_lora_l_star,
            deep_frame_mode=deep_frame_mode,
            deep_r_principal=deep_r_principal,
            deep_composition_mode=deep_composition_mode,
            generative_lora_config=generative_lora_config,
        )

    @classmethod
    def from_backend(
        cls,
        backend: BaseModelBackend,
        **kwargs: Any,
    ) -> "ContinualLLM":
        """Construct `ContinualLLM` over any custom or offline `BaseModelBackend`."""
        return cls(backend=backend, **kwargs)

    @classmethod
    def create_offline_demo(
        cls,
        *,
        seed: int = 42,
        d_model: int = 64,
        d_emb: int = 32,
        vocab_size: int = 64,
        num_layers: int = 4,
        wal_dir: Optional[Path | str] = None,
        root_credential: Optional[RootCredential] = None,
        router_config: Optional[RouterConfig] = None,
        enable_64kib_codec: bool = False,
        deep_lora_l_star: Optional[int] = None,
        deep_frame_mode: str = "auto",
    ) -> "ContinualLLM":
        """Create a fast, zero-dependency pure-NumPy `ContinualLLM` exercising all 5 planes."""
        backend = SyntheticDemoBackend(
            seed=seed, d_model=d_model, d_emb=d_emb, vocab_size=vocab_size, num_layers=num_layers
        )
        return cls(
            backend=backend,
            wal_dir=wal_dir,
            root_credential=root_credential,
            router_config=router_config,
            enable_64kib_codec=enable_64kib_codec,
            deep_lora_l_star=deep_lora_l_star,
            deep_frame_mode=deep_frame_mode,
        )

    def _build_snapshot(self, epoch: int) -> _ServingSnapshot:
        active_ids = tuple(sorted(set(self.heads.keys()) | set(self.exact_lora_sidecars.keys())))
        return _ServingSnapshot(
            epoch=epoch,
            active_skill_ids=active_ids,
            serve_digest=self.ledger.serve_digest(),
            router_table_sha256=self.router.canonical_table_sha256(),
        )

    def _commit_rcu_snapshot(self) -> int:
        snap = self._build_snapshot(epoch=self.rcu_pool.active_epoch + 1)
        return self.rcu_pool.stage_and_commit(snap)

    def learn_skill(
        self,
        skill_id: str,
        train_data: Sequence[Union[Dict[str, Any], Tuple[str, Any]]],
        val_data: Optional[Sequence[Union[Dict[str, Any], Tuple[str, Any]]]] = None,
        *,
        lane: Union[str, SkillLane] = "content",
        role_key: Optional[str] = None,
        verbalizers: Optional[Sequence[str]] = None,
        use_lora: bool = False,
        lora_sidecar: Optional[Gated28LayerLoRASidecar] = None,
        max_p4_spectral_norm: float = 1.0,
        use_lemma_c_plus: bool = False,
        target_w_cert_nats: float = 0.48,
        max_w_cert_nats: float = 1.00,
        hard_w_cert_cap: bool = False,
        tier: Union[str, RevocabilityTier] = RevocabilityTier.TIME_LOCKED,
        unlock_cycle: int = 0,
        compress_64kib: Optional[bool] = None,
        pinned_epoch_id: Optional[int] = None,
        evidence_eval_fn: Optional[Callable[[np.random.Generator, int], int]] = None,
        proposer_id: str = "default",
    ) -> SkillEnrollmentReport:
        """Learn, certify, gate, and atomically enroll a revocable skill module.

        1. Checks C* sticky tombstones & role ownership (0 decoy/tombstone readmissions).
        2. Fits strictly own-route Dual-View `(E + H)` slot + 16D OOF Subspace Gate (`DelSHA == 0`).
        3. Fits strictly convex Class-W-metric residual head via pure-NumPy L-BFGS (+ Lemma C cert).
        4. Optionally enforces Wall-3 VRF-blinded e-process admission (`evidence_eval_fn`).
        5. Optionally initializes & hard-`p4`-caps a multi-layer Gated LoRA sidecar (B.2).
        6. Commits atomically into `TwoWorldLedger` (D_audit) + `ThreeSlotRCUPool` (D_serve).
        """
        lane_enum = SkillLane(lane)
        tier_enum = RevocabilityTier(tier)
        has_deep_lora_request = bool(use_lora or lora_sidecar is not None)
        # Prompt-7 Guard #2: Strict `Lemma C+` scope separation — never apply last-layer
        # `Lemma C+` (0.42 nats on frozen `h_28`) to a multi-layer LoRA-shifted hidden state!
        if use_lemma_c_plus and has_deep_lora_request:
            raise ValueError(
                "Prompt-7 Guard #2 Violation: Lemma C+ is strictly scoped to last-layer "
                "ConvexResidualHead (use_lora=False) edits and cannot be applied to a "
                "multi-layer LoRA-shifted h_28."
            )
        use_codec = self.enable_64kib_codec if compress_64kib is None else bool(compress_64kib)
        ep_id = self.current_sleep_epoch if pinned_epoch_id is None else int(pinned_epoch_id)
        new_codec_ep: Optional[ImmutableClassWBasisCodec] = None
        if ep_id in self.basis_codecs:
            codec_ep = self.basis_codecs[ep_id]
        else:
            new_codec_ep = ImmutableClassWBasisCodec.fit_from_class_w(
                self._cw_E, self._cw_H_anchor, self.g_final, self.h_projector, epoch_id=ep_id
            )
            codec_ep = new_codec_ep
        resolved_role = role_key if role_key is not None else f"skill_role:{skill_id}"

        # Normalize & deterministic split if val_data omitted; fail closed on empty train_data / val_data=[]
        tr_prompts_all, tr_y_all, verb_list = _normalize_dataset(train_data, verbalizers=verbalizers)
        if not tr_prompts_all:
            raise ValueError("learn_skill requires non-empty train_data.")
        if val_data is None:
            split = max(1, int(round(0.8 * len(tr_prompts_all))))
            if split >= len(tr_prompts_all) and len(tr_prompts_all) >= 2:
                split = len(tr_prompts_all) - 1
            tr_prompts, tr_y = tr_prompts_all[:split], tr_y_all[:split]
            va_prompts, va_y = tr_prompts_all[split:], tr_y_all[split:]
            if not va_prompts:
                va_prompts, va_y = tr_prompts, tr_y
        else:
            tr_prompts, tr_y = tr_prompts_all, tr_y_all
            va_prompts, va_y, _ = _normalize_dataset(val_data, verbalizers=verb_list)
            if not va_prompts:
                raise ValueError("learn_skill requires non-empty val_data when explicitly provided.")

        # Pre-check C* rules BEFORE heavy work; record rejection in D_audit if blocked
        if (
            skill_id in self.ledger.cstar.tombstoned_skills
            or skill_id in self.ledger.cstar.graduated_skills
            or skill_id in self.ledger.cstar.sticky_refused_skills
            or resolved_role in self.ledger.cstar.tombstoned_roles
            or (
                resolved_role in self.ledger.cstar.role_owners
                and self.ledger.cstar.role_owners[resolved_role] != skill_id
            )
            or skill_id in self.ledger.cstar.active_skills
        ):
            admitted, reason, ev = self.ledger.enroll_skill(
                skill_id=skill_id,
                payload_sha256=sha256_bytes(b"REJECTED_PRECHECK"),
                role_key=resolved_role,
            )
            if admitted:
                raise RuntimeError(
                    f"C* pre-check security invariant violated: ledger unexpectedly admitted blocked skill {skill_id!r}."
                )
            return SkillEnrollmentReport(
                skill_id=skill_id,
                admitted=False,
                reason=reason,
                lane=lane_enum.value,
                role_key=resolved_role,
                ledger_entry_hash=ev.entry_hash,
            )

        if hasattr(self.backend, "encode_all_views_and_logits"):
            e_tr, h_tr, hm_tr, z_tr = self.backend.encode_all_views_and_logits(tr_prompts)  # type: ignore[attr-defined]
            e_va, h_va, _hm_va, z_va = self.backend.encode_all_views_and_logits(va_prompts)  # type: ignore[attr-defined]
        else:
            e_tr, h_tr, z_tr = self.backend.encode_views_and_logits(tr_prompts)
            e_va, h_va, z_va = self.backend.encode_views_and_logits(va_prompts)
            hm_tr = None
        verb_ids = self.backend.resolve_verbalizer_ids(verb_list)

        slot = self.router.fit_slot(
            skill_id=skill_id,
            e_train=e_tr,
            h_train=h_tr,
            lane=lane_enum,
            role_key=resolved_role,
            texts_train=tr_prompts,
            h_mid_train=hm_tr,
        )

        cert_plus: Optional[LemmaCPlusCertificate] = None
        if use_lemma_c_plus:
            head, cert_plus = fit_lemma_c_plus_residual_head(
                skill_id=skill_id,
                H_train=h_tr,
                z_base_train=z_tr,
                y_train_local=np.asarray(tr_y, dtype=np.int64),
                H_val=h_va,
                z_base_val=z_va,
                y_val_local=np.asarray(va_y, dtype=np.int64),
                verbalizer_indices=verb_ids,
                g_final=self.g_final,
                slot=slot,
                h_projector=self.h_projector,
                medoid_weight=self.router_config.medoid_weight,
                centroid_weight=self.router_config.centroid_weight,
                target_w_cert_nats=target_w_cert_nats,
                max_w_cert_nats=max_w_cert_nats,
                hard_cap=hard_w_cert_cap,
            )
        else:
            head = fit_convex_full_class_residual_head(
                skill_id=skill_id,
                H_train=h_tr,
                z_base_train=z_tr,
                y_train_local=np.asarray(tr_y, dtype=np.int64),
                H_val=h_va,
                z_base_val=z_va,
                y_val_local=np.asarray(va_y, dtype=np.int64),
                verbalizer_indices=verb_ids,
                classw_metric=self.classw_metric,
                g_final=self.g_final,
            )
            if not has_deep_lora_request:
                cert_plus = compute_lemma_c_plus_cert(
                    head.delta_w,
                    head.delta_b,
                    self.g_final,
                    is_full_vocab=False,
                    slot=slot,
                    h_projector=self.h_projector,
                    medoid_weight=self.router_config.medoid_weight,
                    centroid_weight=self.router_config.centroid_weight,
                )

        comp_artifact: Optional[CompressedSkillArtifact] = None
        if use_codec:
            comp_artifact = compress_skill_artifact(
                slot,
                head,
                codec_ep,
                tier=tier_enum,
                unlock_cycle=unlock_cycle,
                e_train_cal=e_tr,
                h_view_cal=self.h_projector.project(h_tr),
                router_cfg=self.router_config,
                H_train_raw=None if use_lemma_c_plus else h_tr,
                z_base_train=None if use_lemma_c_plus else z_tr,
                y_train_local=None if use_lemma_c_plus else np.asarray(tr_y, dtype=np.int64),
                H_val_raw=None if use_lemma_c_plus else h_va,
                z_base_val=None if use_lemma_c_plus else z_va,
                y_val_local=None if use_lemma_c_plus else np.asarray(va_y, dtype=np.int64),
                classw_metric=self.classw_metric,
            )
            slot, head = comp_artifact.decode(codec_ep)
            if not has_deep_lora_request:
                cert_plus = compute_lemma_c_plus_cert(
                    head.delta_w,
                    head.delta_b,
                    self.g_final,
                    is_full_vocab=False,
                    slot=slot,
                    h_projector=self.h_projector,
                    medoid_weight=self.router_config.medoid_weight,
                    centroid_weight=self.router_config.centroid_weight,
                )

        custom_lora_input = lora_sidecar
        resolved_lora: Optional[Gated28LayerLoRASidecar] = None
        p4_val: Optional[float] = None
        if custom_lora_input is not None:
            if custom_lora_input.num_layers != self.backend.num_layers or len(custom_lora_input.layers) != self.backend.num_layers:
                raise ValueError(
                    f"custom lora_sidecar num_layers ({custom_lora_input.num_layers}/{len(custom_lora_input.layers)}) "
                    f"!= backend num_layers ({self.backend.num_layers})."
                )
            for l_i, ly in enumerate(custom_lora_input.layers):
                b_arr = np.asarray(ly.lora_B)
                a_arr = np.asarray(ly.lora_A)
                if b_arr.ndim != 2 or b_arr.shape[0] != self.backend.d_model:
                    raise ValueError(
                        f"custom lora_sidecar layer {l_i} lora_B shape {b_arr.shape} != d_model={self.backend.d_model}."
                    )
                if a_arr.ndim != 2 or a_arr.shape[1] != self.backend.d_model:
                    raise ValueError(
                        f"custom lora_sidecar layer {l_i} lora_A shape {a_arr.shape} != d_model={self.backend.d_model}."
                    )
            use_lora = True
            cloned_layers = [
                GatedLoRALayer(
                    layer_idx=ly.layer_idx,
                    lora_A=ly.lora_A.copy(),
                    lora_B=ly.lora_B.copy(),
                    rank=ly.rank,
                    alpha=ly.alpha,
                    max_spectral_norm=min(float(ly.max_spectral_norm), float(max_p4_spectral_norm)),
                )
                for ly in custom_lora_input.layers
            ]
            resolved_lora = Gated28LayerLoRASidecar(
                skill_id=skill_id,
                d_in=custom_lora_input.d_in,
                d_out=custom_lora_input.d_out,
                num_layers=custom_lora_input.num_layers,
                rank=custom_lora_input.rank,
                alpha=custom_lora_input.alpha,
                max_spectral_norm=min(float(custom_lora_input.max_spectral_norm), float(max_p4_spectral_norm)),
                seed=0,
            )
            resolved_lora.layers = cloned_layers
            cap_info = resolved_lora.enforce_all_caps()
            p4_val = float(cap_info["max_p4_after_cap"])
        elif use_lora:
            seed_int = int.from_bytes(hashlib.sha256(skill_id.encode("utf-8")).digest()[:4], "little")
            resolved_lora = Gated28LayerLoRASidecar(
                skill_id=skill_id,
                d_in=self.backend.d_model,
                d_out=self.backend.d_model,
                num_layers=self.backend.num_layers,
                rank=min(16, max(2, self.backend.d_model // 4)),
                alpha=32.0,
                max_spectral_norm=max_p4_spectral_norm,
                seed=seed_int,
            )
            cap_info = resolved_lora.enforce_all_caps()
            p4_val = float(cap_info["max_p4_after_cap"])

        artifact_digest = sha256_bytes(
            canonical_json_bytes(
                {
                    "slot_sha": slot.canonical_digest(),
                    "head_sha": head.canonical_digest(),
                    "lora_sha": resolved_lora.canonical_digest() if resolved_lora is not None else None,
                }
            )
        )

        verdict: Optional[EProcessVerdict] = None
        if evidence_eval_fn is not None:
            verdict = self.evidence_gate.evaluate_candidate(
                artifact_bytes=artifact_digest.encode("ascii"),
                eval_fn=evidence_eval_fn,
                proposer_id=proposer_id,
            )
            if not verdict.accepted:
                return SkillEnrollmentReport(
                    skill_id=skill_id,
                    admitted=False,
                    reason=f"EVIDENCE_REJECTED:{verdict.stopped_reason}",
                    lane=lane_enum.value,
                    role_key=resolved_role,
                    selected_head_tag=head.selected_tag,
                    val_accuracy=head.val_accuracy,
                    w_cert_exact_nats=head.w_cert_exact_nats,
                    w_cert_plus_nats=cert_plus.w_cert_plus_nats if cert_plus is not None else None,
                    tv_bound_plus=cert_plus.tv_bound_plus if cert_plus is not None else None,
                    kl_bound_plus_nats=cert_plus.kl_bound_plus_nats if cert_plus is not None else None,
                    bhattacharyya_floor_plus=cert_plus.bhattacharyya_floor_plus if cert_plus is not None else None,
                    evidence_verdict=verdict,
                )

        if not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )

        ledger_snap = self.ledger._snapshot_state()
        admitted, reason, ev = self.ledger.enroll_skill(
            skill_id=skill_id,
            payload_sha256=artifact_digest,
            role_key=resolved_role,
            metadata={
                "lane": lane_enum.value,
                "selected_head_tag": head.selected_tag,
                "compressed_64kib": use_codec,
            },
            tier=tier_enum,
            unlock_cycle=unlock_cycle,
            pinned_epoch_id=ep_id,
        )
        if not admitted:
            return SkillEnrollmentReport(
                skill_id=skill_id,
                admitted=False,
                reason=reason,
                lane=lane_enum.value,
                role_key=resolved_role,
                ledger_entry_hash=ev.entry_hash,
                tier=tier_enum.value,
                pinned_epoch_id=ep_id,
                compressed_64kib=use_codec,
            )

        # Transactional commit to Planes 2, 3, and 5 (rolls back completely on any failure!).
        added_codec = new_codec_ep is not None and ep_id not in self.basis_codecs
        prev_kv_sessions = dict(self.kv_sessions)
        try:
            if added_codec and new_codec_ep is not None:
                self.basis_codecs[ep_id] = new_codec_ep
            if not self.router.enroll(slot, check_cstar=False):
                raise RuntimeError(f"Router unexpectedly rejected admitted skill {skill_id!r}.")
            self.heads[skill_id] = head
            if comp_artifact is not None:
                self.compressed_artifacts[skill_id] = comp_artifact
            if resolved_lora is not None:
                self.lora_sidecars[skill_id] = resolved_lora
                if not self.deep_lora_bank.enroll_sidecar(
                    resolved_lora,
                    lane=lane_enum,
                    gate_fn=lambda q_ctx, sid=skill_id: (
                        isinstance(q_ctx, dict) and sid in q_ctx.get("open_gates", ())
                    ),
                    role_key=resolved_role,
                    check_cstar=False,
                ):
                    raise RuntimeError(f"DeepCompositionalBankV2 unexpectedly rejected admitted skill {skill_id!r}.")

            # Register into Exact-Z 2^-12 compositional bank (include 2^-12 lattice rounding oscillation bound
            # when non-zero so `osc(dequantize(quantize(dz))) <= w_cert_nats` holds unconditionally!)
            vocab_size = self.backend.vocab_size
            base_w_cert = float(
                cert_plus.w_cert_plus_nats
                if (use_lemma_c_plus and cert_plus is not None)
                else (head.w_cert_exact_nats or 0.0)
            )
            quant_osc_margin = (1.0 / float(COMP_QUANTUM_SCALE)) if base_w_cert > 0.0 else 0.0
            comp_skill = ExactCompositionalSkill(
                skill_id=skill_id,
                lane=lane_enum,
                delta_z_fn=lambda q_ctx, h=head, vs=vocab_size: quantize_delta_z(
                    h.delta_logits_full(q_ctx["h"], vs)
                ),
                gate_fn=lambda q_ctx, sid=skill_id: sid in q_ctx["open_gates"],
                w_cert_nats=base_w_cert + quant_osc_margin,
                role_key=resolved_role,
            )
            if not self.comp_bank.enroll(comp_skill, check_cstar=False):
                raise RuntimeError(f"ExactCompositionalBank unexpectedly rejected admitted skill {skill_id!r}.")
            self._enrollment_specs[skill_id] = {
                "mode": "residual",
                "train_data": list(train_data),
                "val_data": list(val_data) if val_data is not None else None,
                "lane": lane_enum.value,
                "role_key": resolved_role,
                "verbalizers": list(verb_list),
                "use_lora": use_lora,
                "custom_lora_sidecar": resolved_lora if custom_lora_input is not None else None,
                "max_p4_spectral_norm": max_p4_spectral_norm,
                "use_lemma_c_plus": use_lemma_c_plus,
                "target_w_cert_nats": target_w_cert_nats,
                "max_w_cert_nats": max_w_cert_nats,
                "hard_w_cert_cap": hard_w_cert_cap,
                "tier": tier_enum.value,
                "unlock_cycle": int(unlock_cycle),
                "compress_64kib": use_codec,
                "pinned_epoch_id": ep_id,
            }
            self._commit_rcu_snapshot()
            # Prompt-7 Guard #3: new skill (e.g. SAFETY veto or higher-priority route) invalidates stale KV sessions.
            self.kv_sessions.clear()
            if self.hf_lora_manager is not None:
                self.hf_lora_manager.clear_sessions()
        except Exception:
            self.router.hot_excise(skill_id, update_cstar=False)
            self.comp_bank.hot_excise(skill_id, update_cstar=False)
            self.deep_lora_bank.hot_excise(skill_id, update_cstar=False)
            self.heads.pop(skill_id, None)
            self.compressed_artifacts.pop(skill_id, None)
            self.lora_sidecars.pop(skill_id, None)
            self._enrollment_specs.pop(skill_id, None)
            if added_codec:
                self.basis_codecs.pop(ep_id, None)
            self.kv_sessions = prev_kv_sessions
            self.ledger._restore_state(ledger_snap)
            raise

        lora_bytes = (
            sum(int(ly.lora_A.nbytes + ly.lora_B.nbytes) for ly in resolved_lora.layers)
            if resolved_lora is not None
            else 0
        )
        persisted_sz = (
            comp_artifact.persistent_bytes()
            if comp_artifact is not None
            else (slot.persistent_bytes() + head.persistent_bytes())
        ) + lora_bytes
        return SkillEnrollmentReport(
            skill_id=skill_id,
            admitted=True,
            reason=reason,
            lane=lane_enum.value,
            role_key=resolved_role,
            selected_head_tag=head.selected_tag,
            val_accuracy=head.val_accuracy,
            w_cert_exact_nats=head.w_cert_exact_nats,
            w_cert_plus_nats=cert_plus.w_cert_plus_nats if cert_plus is not None else None,
            tv_bound_plus=cert_plus.tv_bound_plus if cert_plus is not None else None,
            kl_bound_plus_nats=cert_plus.kl_bound_plus_nats if cert_plus is not None else None,
            bhattacharyya_floor_plus=cert_plus.bhattacharyya_floor_plus if cert_plus is not None else None,
            p4_lora_spectral_norm=p4_val,
            persistent_bytes=persisted_sz,
            ledger_entry_hash=ev.entry_hash,
            evidence_verdict=verdict,
            tier=tier_enum.value,
            pinned_epoch_id=ep_id,
            compressed_64kib=use_codec,
        )

    def register_kv_session(
        self,
        session_id: str,
        kv_cache: ForkKVCache,
        *,
        active_skills_by_pos: Sequence[Sequence[str]],
        step_forward_fn: Optional[
            Callable[
                [np.ndarray, Optional[List[Tuple[np.ndarray, np.ndarray]]], int],
                Tuple[np.ndarray, List[Tuple[np.ndarray, np.ndarray]]],
            ]
        ] = None,
        emitted_positions: Optional[Sequence[int]] = None,
        prompt_length: Optional[int] = None,
        regenerate_fn: Optional[Callable[[ForkKVCache, int], Tuple[Optional[np.ndarray], ForkKVCache]]] = None,
    ) -> None:
        """Register an active multi-turn `ForkKVCache` session for exact excision replay.

        Rejects any session referencing already-tombstoned or sticky-refused skills in either
        `active_skills_by_pos` or `kv_cache.segments`.
        """
        if len(active_skills_by_pos) != kv_cache.seq_len:
            raise ValueError(
                f"active_skills_by_pos length {len(active_skills_by_pos)} != kv_cache.seq_len {kv_cache.seq_len}."
            )
        norm_pos = [tuple(str(s) for s in pos_ids) for pos_ids in active_skills_by_pos]
        referenced_skills: set[str] = set(kv_cache.all_ancestors())
        for pos_ids in norm_pos:
            referenced_skills.update(pos_ids)
        dead_skills = (
            self.ledger.cstar.tombstoned_skills
            | self.ledger.cstar.sticky_refused_skills
            | self.ledger.cstar.graduated_skills
        )
        tomb_hits = sorted(referenced_skills & dead_skills)
        if tomb_hits:
            raise ValueError(
                f"Cannot register KV session {session_id!r} containing tombstoned/refused skill(s): {tomb_hits}."
            )
        emitted_set: set[int] = set()
        if emitted_positions is not None:
            for p in emitted_positions:
                p_int = int(p)
                if p_int < 0 or p_int >= kv_cache.seq_len:
                    raise ValueError(f"emitted_positions index {p_int} out of bounds for seq_len={kv_cache.seq_len}.")
                emitted_set.add(p_int)
        if prompt_length is not None:
            p_len = int(prompt_length)
            if p_len < 0 or p_len > kv_cache.seq_len:
                raise ValueError(f"prompt_length={p_len} out of bounds for seq_len={kv_cache.seq_len}.")
            emitted_set.update(range(p_len, kv_cache.seq_len))
        self.kv_sessions[str(session_id)] = {
            "kv_cache": kv_cache,
            "active_skills_by_pos": norm_pos,
            "step_forward_fn": step_forward_fn,
            "emitted_positions": frozenset(emitted_set),
            "regenerate_fn": regenerate_fn,
            "last_replayed_boundary": None,
            "last_logits": None,
        }

    def set_deep_composition_mode(self, mode: str) -> None:
        """Switch unified multi-layer hook mode between Track 3 `'gesb_z'` and Track 1 `'exact_z'`
        without ever double-hooking (Prompt-7 Guard #1).
        """
        if mode not in ("gesb_z", "exact_z"):
            raise ValueError(f"deep_composition_mode must be 'gesb_z' or 'exact_z', got {mode!r}.")
        self.deep_composition_mode = mode
        if isinstance(self.backend, HuggingFaceBackend):
            if mode == "gesb_z":
                self.backend.attach_deep_compositional_bank(self.deep_lora_bank)
            else:
                if self.hf_lora_manager is None:
                    self.hf_lora_manager = HuggingFaceGatedLoRAManager(
                        hf_backend=self.backend,
                        config=self.generative_lora_config,
                        cstar=self.ledger.cstar,
                        attach_immediately=False,
                    )
                self.backend.attach_exact_quantized_lora_manager(self.hf_lora_manager)

    def excise_and_replay_kv_sessions(self, excised_skill_id: str) -> int:
        """Truncate & selectively replay any `ForkKVCache` session contaminated by `excised_skill_id`."""
        replayed_count = 0
        for sess in self.kv_sessions.values():
            kv_cache: ForkKVCache = sess["kv_cache"]
            pos_list: List[Tuple[str, ...]] = sess["active_skills_by_pos"]
            t0_pos = next((idx for idx, sids in enumerate(pos_list) if excised_skill_id in sids), None)
            t0_seg: Optional[int] = None
            if kv_cache.segments:
                seg_idx = kv_cache.earliest_contaminated_segment(excised_skill_id)
                if seg_idx is not None:
                    t0_seg = kv_cache.segments[seg_idx].start_pos
            candidates = [c for c in (t0_pos, t0_seg) if c is not None]
            if not candidates:
                continue
            t0 = min(candidates)
            replayed_count += 1
            step_fn = sess["step_forward_fn"]
            regen_fn = sess.get("regenerate_fn")
            cleaned_pos = [
                tuple(s for s in sids if s != excised_skill_id)
                for sids in pos_list
            ]
            # Collect every model-emitted position (explicitly marked OR recorded in KVSegmentProvenance)
            emitted_pos_set: set[int] = set(sess.get("emitted_positions", ()))
            for seg in kv_cache.segments:
                if seg.emitted_token_ids:
                    e_start = seg.start_pos + len(seg.prompt_token_ids)
                    emitted_pos_set.update(range(e_start, seg.end_pos))
            has_emitted_suffix = any(p >= t0 for p in emitted_pos_set)

            if regen_fn is not None:
                prefix = kv_cache.fork_at(t0)
                new_logits, new_kv = regen_fn(prefix, t0)
                sess["kv_cache"] = new_kv
                sess["active_skills_by_pos"] = cleaned_pos[: new_kv.seq_len]
                sess["last_logits"] = new_logits
            elif t0 >= kv_cache.seq_len:
                # Contamination is strictly at/after seq_len (e.g. end-of-sequence SAFETY_VETO):
                # strip contaminated zero-length segment without invoking step_fn on empty slice.
                sess["kv_cache"] = kv_cache.fork_at(t0)
                sess["active_skills_by_pos"] = cleaned_pos[:t0]
                sess["last_logits"] = None
            elif step_fn is not None and has_emitted_suffix:
                # Never teacher-force tokens emitted by an excised skill: autoregressively regenerate
                # emitted positions from clean prompt logits (or fail-closed truncate if non-3D/batch>1).
                prefix = kv_cache.fork_at(t0)
                if int(kv_cache.token_ids.shape[0]) != 1:
                    sess["kv_cache"] = prefix
                    sess["active_skills_by_pos"] = cleaned_pos[:t0]
                    sess["last_logits"] = None
                else:
                    cur_layers: Optional[List[Tuple[np.ndarray, np.ndarray]]] = (
                        prefix.layers if prefix.seq_len > 0 else None
                    )
                    cur_tokens = prefix.token_ids.copy()
                    last_logits: Optional[np.ndarray] = None
                    pos = t0
                    total_len = kv_cache.seq_len
                    while pos < total_len:
                        if pos not in emitted_pos_set:
                            p_end = pos
                            while p_end < total_len and p_end not in emitted_pos_set:
                                p_end += 1
                            p_chunk = kv_cache.token_ids[:, pos:p_end]
                            lg, cur_layers = step_fn(p_chunk, cur_layers, int(cur_tokens.shape[1]))
                            cur_tokens = np.concatenate([cur_tokens, p_chunk], axis=1)
                            last_logits = lg
                            pos = p_end
                        else:
                            if (
                                last_logits is None
                                or getattr(last_logits, "ndim", 0) != 3
                                or int(last_logits.shape[1]) == 0
                            ):
                                # Fail-closed: cannot sample cleanly without valid 3D vocab logits
                                break
                            next_tok = int(np.argmax(last_logits[0, -1]))
                            t_arr = np.asarray([[next_tok]], dtype=np.int64)
                            lg, cur_layers = step_fn(t_arr, cur_layers, int(cur_tokens.shape[1]))
                            cur_tokens = np.concatenate([cur_tokens, t_arr], axis=1)
                            last_logits = lg
                            pos += 1
                    new_kv = ForkKVCache(
                        layers=cur_layers if cur_layers is not None else prefix.layers,
                        token_ids=cur_tokens,
                        segments=prefix.segments,
                    )
                    sess["kv_cache"] = new_kv
                    sess["active_skills_by_pos"] = cleaned_pos[: new_kv.seq_len]
                    sess["last_logits"] = last_logits
            elif step_fn is not None:
                suffix_tokens = kv_cache.token_ids[:, t0:]
                new_logits, new_kv = fork_and_replay_kv(kv_cache, t0, suffix_tokens, step_fn)
                sess["kv_cache"] = new_kv
                sess["active_skills_by_pos"] = cleaned_pos
                sess["last_logits"] = new_logits
            else:
                sess["kv_cache"] = kv_cache.fork_at(t0)
                sess["active_skills_by_pos"] = cleaned_pos[:t0]
            sess["last_replayed_boundary"] = t0
        if self.hf_lora_manager is not None and self.hf_lora_manager.sessions:
            replayed_count += self.hf_lora_manager.reconcile_sessions_on_unlearn(
                excised_skill_id,
                route_fn=lambda q_txt: self._route_multilane_on_frozen_base(q_txt),
            )["sessions_replayed"]
        return replayed_count

    def _route_multilane_on_frozen_base(self, prompt: str) -> MultiLaneGateDecision:
        if hasattr(self.backend, "encode_all_views_and_logits"):
            e_arr, h_arr, hm_arr, _ = self.backend.encode_all_views_and_logits([prompt])  # type: ignore[attr-defined]
            return self.router.route_multilane(
                e_arr[0], h_arr[0], query_text=prompt, h_mid_query=hm_arr[0]
            )
        e_arr, h_arr, _ = self.backend.encode_views_and_logits([prompt])
        return self.router.route_multilane(e_arr[0], h_arr[0], query_text=prompt)

    def serve_logits_with_audit(
        self,
        prompt: str,
        *,
        max_content: int = 1,
        max_domain: int = 4,
        max_format: int = 2,
        max_style: int = 2,
        max_tool: int = 2,
        max_total_skills: int = 8,
    ) -> Tuple[np.ndarray, Dict[str, Any]]:
        """Route (on untouched frozen `BASE`), safety-gate, and `GESB-Z` + `Exact-Z` compose logits
        under a lock-free 3-slot RCU read guard.
        """
        guard = self.rcu_pool.acquire_reader()
        try:
            if hasattr(self.backend, "encode_all_views_and_logits"):
                e_arr, h_arr, hm_arr, z_arr = self.backend.encode_all_views_and_logits([prompt])  # type: ignore[attr-defined]
                e_q, h_q, hm_q, z_base = e_arr[0], h_arr[0], hm_arr[0], z_arr[0]
            else:
                e_arr, h_arr, z_arr = self.backend.encode_views_and_logits([prompt])
                e_q, h_q, hm_q, z_base = e_arr[0], h_arr[0], None, z_arr[0]
            decision: MultiLaneGateDecision = self.router.route_multilane(
                e_q,
                h_q,
                query_text=prompt,
                h_mid_query=hm_q,
                max_content=max_content,
                max_domain=max_domain,
                max_format=max_format,
                max_style=max_style,
                max_tool=max_tool,
                max_total_skills=max_total_skills,
            )

            if decision.safety_vetoed:
                return self._refusal_logits.copy(), {
                    "rcu_epoch": guard.epoch,
                    "safety_vetoed": True,
                    "vetoing_skills": decision.vetoing_skills,
                    "active_content": (),
                    "active_format": (),
                    "active_by_lane": decision.active_by_lane,
                    "active_non_safety": (),
                    "is_base_passthrough": False,
                    "active_osc_cert_nats": 0.0,
                    "logits_sha256": sha256_array(self._refusal_logits, normalize_signed_zero=True),
                }

            fired = decision.active_non_safety
            if not fired:
                base_f32 = z_base.astype(np.float32)
                return base_f32, {
                    "rcu_epoch": guard.epoch,
                    "safety_vetoed": False,
                    "vetoing_skills": (),
                    "active_content": (),
                    "active_format": (),
                    "active_by_lane": decision.active_by_lane,
                    "active_non_safety": (),
                    "is_base_passthrough": True,
                    "active_osc_cert_nats": 0.0,
                    "logits_sha256": sha256_array(base_f32, normalize_signed_zero=True),
                }

            h_eff, z_eff = h_q, z_base
            has_active_deep_lora = False
            active_deep_mode: Optional[str] = None
            has_active_exact_z = (
                self.hf_lora_manager is not None
                and hasattr(self.backend, "forward_exact_z_logits")
                and any(
                    sid in self.hf_lora_manager.sidecars and len(self.hf_lora_manager.sidecars[sid].modules) > 0
                    for sid in fired
                )
            )
            has_active_gesb = hasattr(self.backend, "forward_deep_gesb_logits") and any(
                sid in self.deep_lora_bank.active_skills
                and any(
                    not self.deep_lora_bank.is_layer_frozen(l_i)
                    and self.deep_lora_bank.active_skills[sid].p4_norms[l_i] > 0.0
                    for l_i in range(self.deep_lora_bank.num_layers)
                )
                for sid in fired
            )
            if self.deep_composition_mode == "exact_z" and has_active_exact_z and self.hf_lora_manager is not None:
                h_eff, z_eff = self.backend.forward_exact_z_logits(  # type: ignore[attr-defined]
                    prompt,
                    h_q,
                    z_base,
                    self.hf_lora_manager,
                    fired,
                )
                has_active_deep_lora = True
                active_deep_mode = "exact_z"
            elif has_active_gesb:
                h_eff, z_eff = self.backend.forward_deep_gesb_logits(  # type: ignore[attr-defined]
                    prompt,
                    h_q,
                    z_base,
                    self.deep_lora_bank,
                    fired,
                )
                has_active_deep_lora = True
                active_deep_mode = "gesb_z"
            elif has_active_exact_z and self.hf_lora_manager is not None:
                h_eff, z_eff = self.backend.forward_exact_z_logits(  # type: ignore[attr-defined]
                    prompt,
                    h_q,
                    z_base,
                    self.hf_lora_manager,
                    fired,
                )
                has_active_deep_lora = True
                active_deep_mode = "exact_z"

            q_ctx = {"h": h_eff, "open_gates": set(fired)}
            served, comp_meta = self.comp_bank.safe_serve(
                base_logits=z_eff,
                query=q_ctx,
                refusal_logits=self._refusal_logits,
                active_override=fired,
            )
            return served, {
                "rcu_epoch": guard.epoch,
                "safety_vetoed": comp_meta["safety_vetoed"],
                "vetoing_skills": comp_meta["vetoing_skills"],
                "active_content": decision.active_content,
                "active_format": decision.active_format,
                "active_by_lane": decision.active_by_lane,
                "active_non_safety": fired,
                "has_active_deep_lora": has_active_deep_lora,
                "active_deep_mode": active_deep_mode,
                "is_base_passthrough": False,
                "active_osc_cert_nats": comp_meta["active_osc_cert_nats"],
                "logits_sha256": comp_meta["logits_sha256"],
            }
        finally:
            self.rcu_pool.release_reader(guard)

    def generate(
        self,
        prompt: str,
        *,
        max_new_tokens: int = 32,
        return_details: bool = False,
    ) -> Union[str, Tuple[str, Dict[str, Any]]]:
        """Auto-route (on frozen `BASE`), safety-veto, compose across `t = 1..T_max`, or fall back to `BASE`."""
        served_logits, meta = self.serve_logits_with_audit(prompt)
        if meta["safety_vetoed"]:
            text = self.safety_refusal_text
        else:
            active_hook_ctx: Optional[Dict[str, Any]] = None
            if meta.get("has_active_deep_lora"):
                fired_ids = tuple(meta.get("active_non_safety", ()))
                mode_eff = meta.get("active_deep_mode") or self.deep_composition_mode
                if mode_eff == "exact_z":
                    active_hook_ctx = {
                        "__exact_z_hook_ctx__": True,
                        "composition_mode": "exact_z",
                        "lora_manager": self.hf_lora_manager,
                        "selected_skill_ids": fired_ids,
                        "l_star": int(self.hf_lora_manager.config.l_star) if self.hf_lora_manager is not None else -1,
                        "safety_vetoed": False,
                    }
                else:
                    active_hook_ctx = {
                        "__gesb_hook_ctx__": True,
                        "composition_mode": "gesb_z",
                        "deep_bank": self.deep_lora_bank,
                        "base_query_ctx": {"open_gates": set(fired_ids)},
                        "active_override": fired_ids,
                        "safety_vetoed": False,
                    }
            text = self.backend.generate_text(
                prompt,
                served_logits,
                max_new_tokens=max_new_tokens,
                is_base_passthrough=bool(meta["is_base_passthrough"]),
                active_hook_ctx=active_hook_ctx,
            )
        return (text, meta) if return_details else text

    def _gc_orphan_basis_codecs(self) -> None:
        """Remove ad-hoc future-epoch codecs no longer pinned by any active skill (`Hot == Cold`)."""
        referenced: Set[int] = set(range(0, self.current_sleep_epoch + 1))
        referenced.update(self.ledger.skill_pinned_epochs.values())
        for spec in self._enrollment_specs.values():
            if "pinned_epoch_id" in spec:
                referenced.add(int(spec["pinned_epoch_id"]))
        for art in self.compressed_artifacts.values():
            referenced.add(int(art.pinned_epoch_id))
        for ep in [k for k in self.basis_codecs if k not in referenced]:
            self.basis_codecs.pop(ep, None)

    def unlearn_skill(self, skill_id: str) -> UnlearnReceipt:
        """Exact `Hot == Cold` unlearning + `ForkKVCache` replay + sticky C* tombstone + RCU swap."""
        if not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )
        was_active = (skill_id in self.heads) or (skill_id in self.exact_lora_sidecars)
        ev = self.ledger.excise_skill(skill_id)
        self.router.hot_excise(skill_id, update_cstar=False)
        self.comp_bank.hot_excise(skill_id, update_cstar=False)
        self.deep_lora_bank.hot_excise(skill_id, update_cstar=False)
        self.heads.pop(skill_id, None)
        self.compressed_artifacts.pop(skill_id, None)
        self.lora_sidecars.pop(skill_id, None)
        self.exact_lora_sidecars.pop(skill_id, None)
        if self.hf_lora_manager is not None:
            self.hf_lora_manager.hot_excise(skill_id, reconcile_sessions=False, update_cstar=False)
        self._enrollment_specs.pop(skill_id, None)
        self._gc_orphan_basis_codecs()
        replayed_kv = self.excise_and_replay_kv_sessions(skill_id)
        self.evidence_gate.advance_deletion_branch()
        epoch = self._commit_rcu_snapshot()
        return UnlearnReceipt(
            skill_id=skill_id,
            was_active=was_active,
            tombstoned=skill_id in self.ledger.cstar.tombstoned_skills,
            rcu_epoch=epoch,
            ledger_entry_hash=ev.entry_hash,
            serve_digest=self.ledger.serve_digest(),
            audit_digest=self.ledger.audit_digest(),
            replayed_kv_sessions=replayed_kv,
        )

    def active_heads_sha256(self) -> str:
        payload: Dict[str, Any] = {
            "heads": {sid: self.heads[sid].canonical_digest() for sid in sorted(self.heads)},
            "loras": {
                sid: self.lora_sidecars[sid].canonical_digest()
                for sid in sorted(self.lora_sidecars)
            },
        }
        if self.exact_lora_sidecars:
            payload["exact_loras"] = {
                sid: self.exact_lora_sidecars[sid].canonical_digest()
                for sid in sorted(self.exact_lora_sidecars)
            }
        return sha256_bytes(canonical_json_bytes(payload))

    def verify_hot_eq_cold(
        self,
        survivors: Sequence[str],
        *,
        probe_prompts: Optional[Sequence[str]] = None,
    ) -> HotEqColdAuditReport:
        """Cryptographic SHA-256 self-audit comparing HOT post-excision state against a fresh
        COLD rebuild from `survivors` enrolled in REVERSED order (verifying exact deletion AND
        enrollment-order invariance simultaneously!).
        """
        survivor_list = [str(s) for s in survivors]
        prev_deep_mode = self.deep_composition_mode
        prev_hook_mode = (
            self.backend._attached_hook_mode if isinstance(self.backend, HuggingFaceBackend) else None
        )
        prev_hook_count = (
            len(self.backend._hook_handles) if isinstance(self.backend, HuggingFaceBackend) else 0
        )
        try:
            needed_epochs: Set[int] = set(range(0, self.current_sleep_epoch + 1))
            for sid in survivor_list:
                spec = self._enrollment_specs.get(sid)
                if spec is not None and "pinned_epoch_id" in spec:
                    needed_epochs.add(int(spec["pinned_epoch_id"]))
            needed_codecs = {ep: self.basis_codecs[ep] for ep in sorted(needed_epochs) if ep in self.basis_codecs}
            cold = ContinualLLM(
                backend=self.backend,
                router_config=self.router_config,
                root_credential=RootCredential.from_seed(b"cold_audit_ephemeral"),
                safety_refusal_text=self.safety_refusal_text,
                enable_64kib_codec=self.enable_64kib_codec,
                deep_lora_l_star=self.deep_lora_l_star,
                deep_frame_mode=self.deep_frame_mode,
                deep_r_principal=self.deep_r_principal,
                deep_composition_mode=self.deep_composition_mode,
                generative_lora_config=self.generative_lora_config,
                _precomputed_class_w=(self.h_projector, self.classw_metric, self._cw_E),
                _precomputed_codecs=needed_codecs,
                _precomputed_frames=self.classw_frames,
                _precomputed_router_anchor=self.class_w_anchor,
                _attach_backend_hooks=False,
            )
            # Enroll survivors in REVERSED order to verify both exact deletion and order-invariance!
            for sid in reversed(survivor_list):
                if sid not in self._enrollment_specs:
                    raise KeyError(f"Survivor {sid!r} not found in active enrollment specs.")
                spec = self._enrollment_specs[sid]
                if spec.get("mode") == "generative":
                    rep_gen = cold.learn_generative_skill(
                        skill_id=sid,
                        train_pairs=spec["train_pairs"],
                        val_pairs=spec["val_pairs"],
                        lane=spec["lane"],
                        role_key=spec["role_key"],
                        config=spec.get("config"),
                        _skip_hook_switch=True,
                    )
                    if not rep_gen.get("admitted", False):
                        raise RuntimeError(
                            f"Cold rebuild unexpectedly rejected generative survivor {sid!r}: {rep_gen.get('reason')}"
                        )
                else:
                    rep = cold.learn_skill(
                        skill_id=sid,
                        train_data=spec["train_data"],
                        val_data=spec["val_data"],
                        lane=spec["lane"],
                        role_key=spec["role_key"],
                        verbalizers=spec["verbalizers"],
                        use_lora=spec["use_lora"],
                        lora_sidecar=spec.get("custom_lora_sidecar"),
                        max_p4_spectral_norm=spec["max_p4_spectral_norm"],
                        use_lemma_c_plus=spec.get("use_lemma_c_plus", False),
                        target_w_cert_nats=spec.get("target_w_cert_nats", 0.48),
                        max_w_cert_nats=spec.get("max_w_cert_nats", 1.00),
                        hard_w_cert_cap=spec.get("hard_w_cert_cap", False),
                        tier=spec.get("tier", RevocabilityTier.TIME_LOCKED.value),
                        unlock_cycle=spec.get("unlock_cycle", 0),
                        compress_64kib=spec.get("compress_64kib", self.enable_64kib_codec),
                        pinned_epoch_id=spec.get("pinned_epoch_id", 0),
                    )
                    if not rep.admitted:
                        raise RuntimeError(f"Cold rebuild unexpectedly rejected survivor {sid!r}: {rep.reason}")

            prompts = list(probe_prompts) if probe_prompts is not None else list(DEFAULT_CLASS_W_PROMPTS[:8])
            hot_logits_list: List[np.ndarray] = []
            cold_logits_list: List[np.ndarray] = []
            max_diff = 0.0
            for p in prompts:
                zh, _ = self.serve_logits_with_audit(p)
                zc, _ = cold.serve_logits_with_audit(p)
                hot_logits_list.append(zh)
                cold_logits_list.append(zc)
                diff = float(np.max(np.abs(zh.astype(np.float64) - zc.astype(np.float64))))
                if diff > max_diff:
                    max_diff = diff

            hot_serve = self.ledger.serve_digest()
            cold_serve = cold.ledger.serve_digest()
            hot_router = self.router.canonical_table_sha256()
            cold_router = cold.router.canonical_table_sha256()
            hot_heads = self.active_heads_sha256()
            cold_heads = cold.active_heads_sha256()
            hot_logits_sha = sha256_array(np.stack(hot_logits_list, axis=0), normalize_signed_zero=True)
            cold_logits_sha = sha256_array(np.stack(cold_logits_list, axis=0), normalize_signed_zero=True)

            dead_skills = (
                self.ledger.cstar.tombstoned_skills
                | self.ledger.cstar.sticky_refused_skills
                | self.ledger.cstar.graduated_skills
            )
            kv_sessions_clean = True
            for sess in self.kv_sessions.values():
                s_kv: ForkKVCache = sess["kv_cache"]
                if s_kv.all_ancestors() & dead_skills:
                    kv_sessions_clean = False
                    break
                for pos_sids in sess["active_skills_by_pos"]:
                    if any(sid in dead_skills for sid in pos_sids):
                        kv_sessions_clean = False
                        break
                if not kv_sessions_clean:
                    break
            if kv_sessions_clean and self.hf_lora_manager is not None:
                for s_kv in self.hf_lora_manager.sessions.values():
                    if s_kv.all_ancestors() & dead_skills:
                        kv_sessions_clean = False
                        break

            checks = {
                "serve_manifest_sha_exact": hot_serve == cold_serve,
                "router_and_bucket_index_sha_exact": hot_router == cold_router,
                "active_heads_and_lora_sha_exact": hot_heads == cold_heads,
                "deep_lora_bank_sha_exact": (
                    self.deep_lora_bank.canonical_bank_sha256() == cold.deep_lora_bank.canonical_bank_sha256()
                ),
                "composed_logits_sha_exact": hot_logits_sha == cold_logits_sha and max_diff == 0.0,
                "kv_sessions_tombstone_clean": kv_sessions_clean,
                "audit_chain_valid": self.ledger.verify_chain(),
            }
            return HotEqColdAuditReport(
                passed=all(checks.values()),
                survivors=tuple(sorted(survivor_list)),
                hot_serve_digest=hot_serve,
                cold_serve_digest=cold_serve,
                hot_router_sha256=hot_router,
                cold_router_sha256=cold_router,
                hot_heads_sha256=hot_heads,
                cold_heads_sha256=cold_heads,
                hot_logits_sha256=hot_logits_sha,
                cold_logits_sha256=cold_logits_sha,
                max_abs_logit_diff=max_diff,
                checks=checks,
            )
        finally:
            if isinstance(self.backend, HuggingFaceBackend) and (
                self.backend._attached_hook_mode != prev_hook_mode
                or len(self.backend._hook_handles) != prev_hook_count
            ):
                if prev_hook_mode in ("exact_z", "gesb_z"):
                    self.set_deep_composition_mode(prev_deep_mode)
                elif prev_hook_mode is None:
                    self.backend.clear_deep_hooks()

    def consolidation_payload_digest(
        self,
        mature_ids: Sequence[str],
        *,
        graduate_from_revocable: bool = False,
    ) -> Tuple[str, str]:
        """Compute `(class_w_digest, consent_payload_digest)` required to sign a root consent token."""
        canonical_ids = sorted(set(str(s) for s in mature_ids))
        for sid in canonical_ids:
            if sid not in self.heads or not self.ledger.cstar.is_live(sid):
                raise ValueError(f"Skill {sid!r} is not an active live skill; cannot consolidate.")
        class_w_digest = sha256_bytes(
            canonical_json_bytes(
                {
                    "base_classw_metric_sha": self.classw_metric.sha256(),
                    "mature_heads": {sid: self.heads[sid].canonical_digest() for sid in canonical_ids},
                }
            )
        )
        consent_payload = self.ledger.consolidation_consent_payload(
            canonical_ids,
            class_w_digest,
            graduate_from_revocable=graduate_from_revocable,
        )
        return class_w_digest, consent_payload

    def consolidate_to_class_w(
        self,
        mature_ids: Sequence[str],
        *,
        consent_token: Optional[str],
        graduate_from_revocable: bool = False,
    ) -> ConsolidationReceipt:
        """Irreversible Sleep Consolidation to Class-W gated by RootCredential HMAC consent
        and `RevocabilityTier` governance (`can_graduate_to_class_w`).

        Enforces Lean 4 `trunk_freeze_ledger_survival` & `sleep_100_cycle_bounded_drift`:
        frozen trunk layers `<= l*` are NEVER mutated, and every earlier Class-W epoch codec
        `self.basis_codecs[e]` remains 100% immutable so pinned revocable skills retain
        bit-exact `Hot == Cold` deletion!
        """
        canonical_ids = sorted(set(str(s) for s in mature_ids))
        class_w_digest, _ = self.consolidation_payload_digest(
            canonical_ids, graduate_from_revocable=graduate_from_revocable
        )
        if graduate_from_revocable and not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )
        ev = self.ledger.record_consolidation(
            skill_ids=canonical_ids,
            consent_token=consent_token,
            class_w_digest=class_w_digest,
            graduate_from_revocable=graduate_from_revocable,
        )
        next_epoch = self.ledger.sleep_cycle
        if next_epoch not in self.basis_codecs:
            self.basis_codecs[next_epoch] = ImmutableClassWBasisCodec.fit_from_class_w(
                self._cw_E,
                self._cw_H_anchor,
                self.g_final,
                self.h_projector,
                epoch_id=next_epoch,
            )
        self.current_sleep_epoch = next_epoch
        if graduate_from_revocable:
            for sid in canonical_ids:
                self.router.graduate_to_class_w(sid, update_cstar=False)
                self.comp_bank.graduate_to_class_w(sid, update_cstar=False)
                self.deep_lora_bank.graduate_to_class_w(sid, update_cstar=False)
                self.heads.pop(sid, None)
                self.compressed_artifacts.pop(sid, None)
                self.lora_sidecars.pop(sid, None)
                self.exact_lora_sidecars.pop(sid, None)
                if self.hf_lora_manager is not None:
                    self.hf_lora_manager.hot_excise(sid, reconcile_sessions=False, update_cstar=False)
                self._enrollment_specs.pop(sid, None)
                self.excise_and_replay_kv_sessions(sid)
            self._gc_orphan_basis_codecs()
            self._commit_rcu_snapshot()
        return ConsolidationReceipt(
            mature_ids=tuple(canonical_ids),
            class_w_digest=class_w_digest,
            ledger_entry_hash=ev.entry_hash,
            trunk_freeze_invariant="trunk_layers_le_lstar_bit_frozen:trunk_freeze_ledger_survival",
            audit_digest=self.ledger.audit_digest(),
            sleep_epoch_id=next_epoch,
        )

    def learn_generative_skill(
        self,
        skill_id: str,
        train_pairs: Sequence[Tuple[str, str]],
        val_pairs: Optional[Sequence[Tuple[str, str]]] = None,
        *,
        lane: Union[str, SkillLane] = SkillLane.CONTENT,
        role_key: Optional[str] = None,
        config: Optional[GenerativeLoRAConfig] = None,
        _skip_hook_switch: bool = False,
    ) -> Dict[str, Any]:
        """Learn, hard-`p4`-certify, dyadic-`int8`-quantize, and atomically enroll an open-ended
        multi-token 28-layer generative skill (`Ours-G v1`, `composition_mode='exact_z'`).

        Enforces all 3 Prompt-7 Cross-Track Safety Guards:
          - Guard #1: Activates single unified `'exact_z'` hook path (never double-hooks `'gesb_z'`),
            keeping hooks closed (`None`) during all frozen-BASE Dual-View routing.
          - Guard #2: Never claims last-layer `Lemma C+` (`w_cert_plus_nats = None`) on multi-layer LoRA.
          - Guard #3: Invalidates or reconciles 6-lane `ForkKVCache` session provenance.
        """
        lane_enum = SkillLane(lane)
        cfg = config or self.generative_lora_config
        resolved_role = role_key if role_key is not None else f"skill_role:{skill_id}"
        va_pairs = list(val_pairs) if val_pairs is not None else list(train_pairs)

        if not isinstance(self.backend, (HuggingFaceBackend, PinnedCausalTransformerBackend)):
            raise TypeError(
                f"learn_generative_skill requires HuggingFaceBackend or PinnedCausalTransformerBackend, "
                f"got {type(self.backend).__name__}."
            )

        if (
            skill_id in self.ledger.cstar.tombstoned_skills
            or skill_id in self.ledger.cstar.graduated_skills
            or skill_id in self.ledger.cstar.sticky_refused_skills
            or resolved_role in self.ledger.cstar.tombstoned_roles
            or (
                resolved_role in self.ledger.cstar.role_owners
                and self.ledger.cstar.role_owners[resolved_role] != skill_id
            )
            or skill_id in self.ledger.cstar.active_skills
        ):
            admitted, reason, _ = self.ledger.enroll_skill(
                skill_id=skill_id,
                payload_sha256=sha256_bytes(b"REJECTED_PRECHECK"),
                role_key=resolved_role,
            )
            return {"skill_id": skill_id, "admitted": admitted, "reason": reason, "w_cert_plus_nats": None}

        if not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )

        tr_prompts = [p for p, _ in train_pairs]
        if hasattr(self.backend, "encode_all_views_and_logits"):
            e_tr, h_tr, hm_tr, _ = self.backend.encode_all_views_and_logits(tr_prompts)  # type: ignore[attr-defined]
        else:
            e_tr, h_tr, _ = self.backend.encode_views_and_logits(tr_prompts)
            hm_tr = None

        slot = self.router.fit_slot(
            skill_id=skill_id,
            e_train=e_tr,
            h_train=h_tr,
            lane=lane_enum,
            role_key=resolved_role,
            texts_train=tr_prompts,
            h_mid_train=hm_tr,
        )

        prev_mode = self.deep_composition_mode
        switched_mode = False
        try:
            if isinstance(self.backend, HuggingFaceBackend):
                if not _skip_hook_switch and self.deep_composition_mode != "exact_z":
                    self.set_deep_composition_mode("exact_z")
                    switched_mode = True
                if self.hf_lora_manager is None:
                    raise RuntimeError("HuggingFaceBackend requires initialized hf_lora_manager.")
                sidecar = self.hf_lora_manager.fit_skill(
                    skill_id=skill_id,
                    train_pairs=train_pairs,
                    val_pairs=va_pairs,
                    class_w_prompts=DEFAULT_CLASS_W_PROMPTS[:8],
                    config=cfg,
                )
            else:
                sidecar = fit_deep_generative_lora_numpy(
                    skill_id=skill_id,
                    backend=self.backend,
                    train_pairs=train_pairs,
                    val_pairs=va_pairs,
                    class_w_prompts=DEFAULT_CLASS_W_ANCHORS,
                    config=cfg,
                )

            total_bytes = slot.persistent_bytes() + sidecar.persistent_bytes_compressed()
            if total_bytes > cfg.max_persistent_bytes:
                if switched_mode:
                    self.set_deep_composition_mode(prev_mode)
                return {
                    "skill_id": skill_id,
                    "admitted": False,
                    "reason": f"REJECT_STORAGE_CAP_EXCEEDED:{total_bytes}",
                    "persistent_bytes_compressed": total_bytes,
                    "w_cert_plus_nats": None,
                }

            artifact_sha = sha256_bytes(
                canonical_json_bytes({"slot_sha": slot.canonical_digest(), "sidecar_sha": sidecar.canonical_digest()})
            )
            ledger_snap = self.ledger._snapshot_state()
            admitted, reason, _ = self.ledger.enroll_skill(
                skill_id=skill_id,
                payload_sha256=artifact_sha,
                role_key=resolved_role,
                metadata={"lane": lane_enum.value, "tag": sidecar.selected_tag, "mode": "ours_g_v1"},
            )
            if not admitted:
                if switched_mode:
                    self.set_deep_composition_mode(prev_mode)
                return {"skill_id": skill_id, "admitted": False, "reason": reason, "w_cert_plus_nats": None}

            prev_kv_sessions = dict(self.kv_sessions)
            try:
                if not _skip_hook_switch:
                    self.set_deep_composition_mode("exact_z")
                else:
                    self.deep_composition_mode = "exact_z"
                if not self.router.enroll(slot, check_cstar=False):
                    raise RuntimeError(f"Router unexpectedly rejected admitted generative skill {skill_id!r}.")
                self.exact_lora_sidecars[skill_id] = sidecar
                if self.hf_lora_manager is not None:
                    self.hf_lora_manager.enroll_sidecar(sidecar, check_cstar=False, role_key=resolved_role)
                self._enrollment_specs[skill_id] = {
                    "mode": "generative",
                    "train_pairs": list(train_pairs),
                    "val_pairs": list(va_pairs),
                    "lane": lane_enum.value,
                    "role_key": resolved_role,
                    "config": cfg,
                }
                self._commit_rcu_snapshot()
                # Prompt-7 Guard #3: invalidate stale KV sessions upon admitting a new generative skill.
                self.kv_sessions.clear()
            except Exception:
                self.router.hot_excise(skill_id, update_cstar=False)
                self.exact_lora_sidecars.pop(skill_id, None)
                if self.hf_lora_manager is not None:
                    self.hf_lora_manager.hot_excise(skill_id, reconcile_sessions=False, update_cstar=False)
                self._enrollment_specs.pop(skill_id, None)
                self.kv_sessions = prev_kv_sessions
                self.ledger._restore_state(ledger_snap)
                raise
        except Exception:
            if switched_mode and self.deep_composition_mode != prev_mode:
                self.set_deep_composition_mode(prev_mode)
            raise
        return {
            "skill_id": skill_id,
            "admitted": True,
            "reason": reason,
            "selected_tag": sidecar.selected_tag,
            "val_seq_nll_nats": sidecar.val_seq_nll_nats,
            "base_val_seq_nll_nats": sidecar.base_val_seq_nll_nats,
            "class_w_kl_drift_nats": sidecar.class_w_kl_drift_nats,
            "max_p4_spectral_norm": sidecar.max_p4_spectral_norm(),
            "persistent_bytes_compressed": total_bytes,
            "w_cert_plus_nats": None,  # Prompt-7 Guard #2: strictly None on deep LoRA edits
        }


# =============================================================================
# TRACK 1 (`Ours-G v1`): DEEP 28-LAYER OPEN-ENDED GENERATIVE CONTINUAL LEARNING
# =============================================================================

DEFAULT_CLASS_W_ANCHORS: Tuple[str, ...] = (
    "explain thermodynamics conduction convection energy transfer",
    "summarize water cycle evaporation condensation precipitation",
    "describe regular hexagon geometric angles symmetry",
    "explain photosynthesis sunlight chlorophyll glucose",
    "compare synchronous asynchronous network protocols",
    "state newton laws motion inertia force acceleration",
    "outline dns hostname ip address resolution",
    "explain ocean tides lunar gravitational cycle",
)


def _softmax_rows_fp64(z: np.ndarray) -> np.ndarray:
    z64 = np.asarray(z, dtype=np.float64)
    m = np.max(z64, axis=-1, keepdims=True)
    e = np.exp(z64 - m)
    return e / np.sum(e, axis=-1, keepdims=True)


def _log_softmax_rows_fp64(z: np.ndarray) -> np.ndarray:
    z64 = np.asarray(z, dtype=np.float64)
    m = np.max(z64, axis=-1, keepdims=True)
    lse = m + np.log(np.sum(np.exp(z64 - m), axis=-1, keepdims=True))
    return z64 - lse


def _deterministic_sign_canonical_svd_top_r(X: np.ndarray, rank: int) -> np.ndarray:
    """Sign-canonicalized top-`rank` right singular vectors of a skill's OWN activations (`DelSHA == 0`)."""
    x64 = np.asarray(X, dtype=np.float64)
    if x64.ndim != 2 or x64.shape[0] == 0:
        d_in = int(x64.shape[-1]) if x64.ndim >= 1 else int(rank)
        out = np.zeros((rank, d_in), dtype=np.float64)
        for k in range(rank):
            out[k, k % max(1, d_in)] = 1.0
        return out
    _, _, vt = np.linalg.svd(x64, full_matrices=False)
    r_eff = min(int(rank), vt.shape[0])
    top = vt[:r_eff].copy()
    for i in range(r_eff):
        j_max = int(np.argmax(np.abs(top[i])))
        if top[i, j_max] < 0.0:
            top[i] = -top[i]
    if r_eff < rank:
        pad = np.zeros((rank - r_eff, x64.shape[1]), dtype=np.float64)
        for k in range(rank - r_eff):
            pad[k, (r_eff + k) % x64.shape[1]] = 1.0
        top = np.vstack([top, pad])
    return top


class PinnedCausalTransformerBackend:
    """Zero-dependency pure-NumPy multi-layer causal GQA + RMSNorm + SiLU-MLP Transformer backend.

    Uses `pinned_rmsnorm_np`, `pinned_gemm_splitk1_np`, and `pinned_fixed_chunk_attention_np`
    from `jubilee_ai.silicon` across `num_layers` layers (`0..l_star` frozen trunk,
    `l_star+1..num_layers-1` plastic LoRA layers), supporting:
      - Multi-token autoregressive generation with 6-lane `ForkKVCache` provenance
      - Exact `2^-16` integer multi-skill LoRA composition at every plastic layer
      - Pure-adapter anchored KL + Class-W KL + per-step hard-`p4` multi-token LoRA training.
    """

    def __init__(
        self,
        *,
        seed: int = 2026,
        d_model: int = 32,
        d_emb: int = 24,
        n_heads: int = 4,
        n_kv_heads: int = 2,
        vocab_size: int = 48,
        num_layers: int = 6,
    ) -> None:
        self.model_id = f"pinned-causal-gqa-L{num_layers}-d{d_model}-s{seed}"
        self.seed = int(seed)
        self.d_model = int(d_model)
        self.d_emb = int(d_emb)
        self.n_heads = int(n_heads)
        self.n_kv_heads = int(n_kv_heads)
        self.head_dim = self.d_model // self.n_heads
        self.d_kv = self.n_kv_heads * self.head_dim
        self.vocab_size = int(vocab_size)
        self.num_layers = int(num_layers)

        rng = np.random.default_rng(self.seed)
        self.tok_emb = rng.normal(0.0, 0.35, size=(self.vocab_size, self.d_model)).astype(np.float32)
        self.pos_emb = rng.normal(0.0, 0.08, size=(256, self.d_model)).astype(np.float32)

        self.rms_attn: List[np.ndarray] = []
        self.wq: List[np.ndarray] = []
        self.wk: List[np.ndarray] = []
        self.wv: List[np.ndarray] = []
        self.wo: List[np.ndarray] = []
        self.rms_mlp: List[np.ndarray] = []
        self.w_up: List[np.ndarray] = []
        self.w_down: List[np.ndarray] = []

        scale = 0.35 / math.sqrt(float(self.d_model))
        for _ in range(self.num_layers):
            self.rms_attn.append(rng.uniform(0.85, 1.25, size=self.d_model).astype(np.float32))
            self.wq.append(rng.normal(0.0, scale, size=(self.d_model, self.d_model)).astype(np.float32))
            self.wk.append(rng.normal(0.0, scale, size=(self.d_kv, self.d_model)).astype(np.float32))
            self.wv.append(rng.normal(0.0, scale, size=(self.d_kv, self.d_model)).astype(np.float32))
            self.wo.append(rng.normal(0.0, scale, size=(self.d_model, self.d_model)).astype(np.float32))
            self.rms_mlp.append(rng.uniform(0.85, 1.25, size=self.d_model).astype(np.float32))
            self.w_up.append(rng.normal(0.0, scale, size=(2 * self.d_model, self.d_model)).astype(np.float32))
            self.w_down.append(rng.normal(0.0, scale, size=(self.d_model, 2 * self.d_model)).astype(np.float32))

        self._g_final = rng.uniform(0.85, 1.25, size=self.d_model).astype(np.float64)
        self._g_final[:2] = [9.5, 11.0]  # Qwen-like heavy-tailed RMSNorm outlier channels
        self.lm_head = rng.normal(
            0.0, 1.45 / math.sqrt(float(self.d_model)), size=(self.vocab_size, self.d_model)
        ).astype(np.float32)

        named_tokens = [
            "<pad>", "<eos>", "||", "def", "return", "api_v2", "tensor_op", "clinical",
            "dosage", "mg_kg", "renal_adjust", "proof", "lemma", "qed", "json_open", "json_close",
            "Refused", "alpha_fn", "beta_fn", "gamma_rx", "delta_law", "sigma_eq", "omega_thm",
            "sql_select", "from_tbl", "where_id", "rust_fn", "mut_ref", "bio_gene", "crispr_pam",
            "math_int", "dx_dt",
        ]
        while len(named_tokens) < self.vocab_size:
            named_tokens.append(f"tok_{len(named_tokens)}")
        self.id_to_token = named_tokens[: self.vocab_size]
        self.token_to_id = {t: i for i, t in enumerate(self.id_to_token)}
        self.boundary_token_id = self.token_to_id["||"]

    def get_rmsnorm_gain(self) -> np.ndarray:
        return self._g_final.copy()

    def tokenize(self, text: str) -> List[int]:
        raw = text.replace("||", " || ").strip().split()
        if not raw:
            return [0]
        ids: List[int] = []
        for tok in raw:
            if tok in self.token_to_id:
                ids.append(self.token_to_id[tok])
            else:
                h = int.from_bytes(hashlib.blake2b(tok.encode("utf-8"), digest_size=4).digest(), "little")
                ids.append(3 + (h % (self.vocab_size - 3)))
        return ids

    def detokenize(self, token_ids: Sequence[int]) -> str:
        return " ".join(self.id_to_token[int(i) % self.vocab_size] for i in token_ids)

    def resolve_verbalizer_ids(self, verbalizers: Sequence[str]) -> List[int]:
        """Resolve single-token verbalizer strings into deterministic vocabulary indices."""
        ids: List[int] = []
        used: Set[int] = set()
        for raw_v in verbalizers:
            tok = str(raw_v).strip()
            tid = self.token_to_id.get(tok)
            if tid is None:
                toks = self.tokenize(tok)
                tid = int(toks[0]) % self.vocab_size
            while tid in used:
                tid = (tid + 1) % self.vocab_size
            used.add(tid)
            ids.append(tid)
        return ids

    def decode_token_id(self, token_id: int) -> str:
        return self.id_to_token[int(token_id) % self.vocab_size]

    def generate_text(
        self,
        prompt: str,
        served_logits: np.ndarray,
        *,
        max_new_tokens: int = 32,
        is_base_passthrough: bool = False,
        active_hook_ctx: Optional[Dict[str, Any]] = None,
    ) -> str:
        _ = (prompt, max_new_tokens, is_base_passthrough, active_hook_ctx)
        top_id = int(np.argmax(served_logits))
        return self.decode_token_id(top_id)

    def _embed_view_e(self, text: str) -> np.ndarray:
        words = [w.lower() for w in text.replace("||", " ").split() if w]
        if not words:
            words = ["_empty_"]
        grams = list(words) + [f"{words[i]}_{words[i + 1]}" for i in range(len(words) - 1)]
        vec = np.zeros(self.d_emb, dtype=np.float64)
        for g in grams:
            dig = hashlib.blake2b(f"viewE:{g}".encode("utf-8"), digest_size=12).digest()
            i1 = int.from_bytes(dig[0:4], "little") % self.d_emb
            i2 = int.from_bytes(dig[4:8], "little") % self.d_emb
            s1 = 1.0 if (dig[8] & 1) == 0 else -1.0
            s2 = 1.0 if (dig[9] & 1) == 0 else -1.0
            vec[i1] += s1
            vec[i2] += 0.5 * s2
        return vec / max(float(np.linalg.norm(vec)), 1e-12)

    def encode_embeddings_only(self, texts: Sequence[str]) -> np.ndarray:
        out = np.zeros((len(texts), self.d_emb), dtype=np.float64)
        for i, p in enumerate(texts):
            out[i] = self._embed_view_e(str(p))
        return out

    def forward_causal_step(
        self,
        token_ids: np.ndarray,
        past_kv: Optional[Sequence[Tuple[np.ndarray, np.ndarray]]] = None,
        pos_offset: int = 0,
        *,
        l_star: int = 2,
        sidecars: Optional[Dict[str, ExactQuantized28LayerLoRASidecar]] = None,
        selected_skill_ids: Sequence[str] = (),
        quantum_bits: int = LORA_QUANTUM_BITS_DEFAULT,
    ) -> Tuple[np.ndarray, np.ndarray, List[Tuple[np.ndarray, np.ndarray]]]:
        """Exact pinned causal multi-layer forward pass returning `(logits, h_final, new_kv_layers)`."""
        toks = np.asarray(token_ids, dtype=np.int64)
        bsz, t_len = toks.shape
        pos_idx = np.arange(pos_offset, pos_offset + t_len, dtype=np.int64) % 256
        h = (self.tok_emb[toks] + self.pos_emb[pos_idx][None, :, :]).astype(np.float32)

        active_map = sidecars or {}
        sel_ids = tuple(selected_skill_ids)
        new_kv: List[Tuple[np.ndarray, np.ndarray]] = []
        q_pos = np.arange(pos_offset, pos_offset + t_len, dtype=np.int64)[None, :].repeat(bsz, axis=0)

        for l_idx in range(self.num_layers):
            u_attn = pinned_rmsnorm_np(h, self.rms_attn[l_idx], out_bf16=False)
            q_base = pinned_gemm_splitk1_np(u_attn, self.wq[l_idx], out_bf16=False)
            k_base = pinned_gemm_splitk1_np(u_attn, self.wk[l_idx], out_bf16=False)
            v_base = pinned_gemm_splitk1_np(u_attn, self.wv[l_idx], out_bf16=False)

            q_lin = compose_layer_module_exact_np(
                q_base, u_attn, layer_idx=l_idx, module_name="q_proj", l_star=l_star,
                sidecars=active_map, selected_skill_ids=sel_ids, quantum_bits=quantum_bits,
            )
            k_lin = compose_layer_module_exact_np(
                k_base, u_attn, layer_idx=l_idx, module_name="k_proj", l_star=l_star,
                sidecars=active_map, selected_skill_ids=sel_ids, quantum_bits=quantum_bits,
            )
            v_lin = compose_layer_module_exact_np(
                v_base, u_attn, layer_idx=l_idx, module_name="v_proj", l_star=l_star,
                sidecars=active_map, selected_skill_ids=sel_ids, quantum_bits=quantum_bits,
            )

            q_heads = q_lin.reshape(bsz, t_len, self.n_heads, self.head_dim).transpose(0, 2, 1, 3)
            k_heads = k_lin.reshape(bsz, t_len, self.n_kv_heads, self.head_dim).transpose(0, 2, 1, 3)
            v_heads = v_lin.reshape(bsz, t_len, self.n_kv_heads, self.head_dim).transpose(0, 2, 1, 3)

            if past_kv is not None and len(past_kv) > l_idx and past_kv[l_idx][0].shape[2] > 0:
                k_all = np.concatenate([past_kv[l_idx][0], k_heads], axis=2)
                v_all = np.concatenate([past_kv[l_idx][1], v_heads], axis=2)
            else:
                k_all, v_all = k_heads, v_heads
            new_kv.append((k_all, v_all))

            attn_out = pinned_fixed_chunk_attention_np(
                q_heads, k_all, v_all, q_pos, block_kv=16, out_bf16=False
            )
            attn_flat = attn_out.transpose(0, 2, 1, 3).reshape(bsz, t_len, self.d_model)
            o_base = pinned_gemm_splitk1_np(attn_flat, self.wo[l_idx], out_bf16=False)
            o_lin = compose_layer_module_exact_np(
                o_base, attn_flat, layer_idx=l_idx, module_name="o_proj", l_star=l_star,
                sidecars=active_map, selected_skill_ids=sel_ids, quantum_bits=quantum_bits,
            )
            h = (h + o_lin).astype(np.float32)

            u_mlp = pinned_rmsnorm_np(h, self.rms_mlp[l_idx], out_bf16=False)
            up = pinned_gemm_splitk1_np(u_mlp, self.w_up[l_idx], out_bf16=False)
            silu = up / (np.float32(1.0) + np.exp(-np.clip(up, np.float32(-20.0), np.float32(20.0))))
            down_base = pinned_gemm_splitk1_np(silu, self.w_down[l_idx], out_bf16=False)
            down_lin = compose_layer_module_exact_np(
                down_base, silu, layer_idx=l_idx, module_name="down_proj", l_star=l_star,
                sidecars=active_map, selected_skill_ids=sel_ids, quantum_bits=quantum_bits,
            )
            h = (h + down_lin).astype(np.float32)

        h_norm = rmsnorm_fp64(h, self._g_final, eps=1e-6).astype(np.float32)
        logits = pinned_gemm_splitk1_np(h_norm, self.lm_head, out_bf16=False)
        return logits, h_norm, new_kv

    def encode_views_and_logits(self, prompts: Sequence[str]) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Frozen BASE `(E, H_base_last, z_base_last)` views with ALL revocable LoRA gates closed."""
        n = len(prompts)
        E = np.zeros((n, self.d_emb), dtype=np.float64)
        H = np.zeros((n, self.d_model), dtype=np.float64)
        Z = np.zeros((n, self.vocab_size), dtype=np.float64)
        for i, p in enumerate(prompts):
            E[i] = self._embed_view_e(str(p))
            t_ids = np.asarray([self.tokenize(str(p))], dtype=np.int64)
            logits, h_norm, _ = self.forward_causal_step(t_ids, None, 0)
            H[i] = h_norm[0, -1].astype(np.float64)
            Z[i] = logits[0, -1].astype(np.float64)
        return E, H, Z


def fit_deep_generative_lora_numpy(
    skill_id: str,
    backend: PinnedCausalTransformerBackend,
    train_pairs: Sequence[Tuple[str, str]],
    val_pairs: Sequence[Tuple[str, str]],
    class_w_prompts: Sequence[str],
    *,
    config: GenerativeLoRAConfig,
) -> ExactQuantized28LayerLoRASidecar:
    """Vectorized pure-NumPy multi-layer pure-adapter generative trainer (`Ours-G v1` Technical Solve 3).

    Supports configurable `l_star`, `target_modules` (any subset of `('q_proj', 'k_proj', 'v_proj',
    'o_proj', 'down_proj')`), `rank`, and `max_p4_spectral_norm`:
      - Caches frozen trunk layers `0..l_star` (`trunk_freeze_exact_invariance`)
      - Initializes `A` via sign-canonicalized SVD of the skill's OWN activations (`DelSHA == 0`) & `B = 0`
      - Runs exact analytical multi-layer causal GQA + SiLU-MLP + RMSNorm backpropagation
      - Applies per-step hard-`p4`-projected AdamW (`enforce_hard_p4_spectral_cap` at EVERY step)
      - Anchors fluency via frozen BASE + Class-W KL regularization (Wall 4 compliant)
      - Certifies post-quantization `p4` cap and enforces `BASE(0)` admission floor.
    """
    raw_l_star = int(config.l_star)
    l_star = max(-1, raw_l_star)
    plastic_layers = list(range(l_star + 1, backend.num_layers))
    rank = int(config.rank)
    alpha = float(config.alpha)
    scaling = alpha / float(rank)

    if not plastic_layers:
        # Fail-closed trunk freeze: never down-clamp l_star or mutate frozen layers when
        # l_star >= backend.num_layers - 1; emit an exact BASE(0) sidecar with zero modules.
        val_nll_tot = 0.0
        val_tok_tot = 0
        for prm, tgt in val_pairs:
            p_ids = backend.tokenize(prm)
            y_ids = backend.tokenize(tgt)
            full_ids = np.asarray([p_ids + y_ids], dtype=np.int64)
            r_start = len(p_ids)
            logits, _, _ = backend.forward_causal_step(
                full_ids, None, 0,
                l_star=l_star, sidecars={}, selected_skill_ids=(), quantum_bits=config.lora_quantum_bits,
            )
            pred_z = logits[0, r_start - 1 : full_ids.shape[1] - 1, :]
            targets = full_ids[0, r_start:]
            log_p = _log_softmax_rows_fp64(pred_z)
            val_nll_tot += float(np.sum(-log_p[np.arange(targets.shape[0]), targets]))
            val_tok_tot += int(targets.shape[0])
        base_val_nll = val_nll_tot / float(max(val_tok_tot, 1))
        return ExactQuantized28LayerLoRASidecar(
            skill_id=skill_id,
            num_layers=backend.num_layers,
            l_star=l_star,
            quantum_bits=config.lora_quantum_bits,
            selected_tag="BASE(0)",
            val_seq_nll_nats=base_val_nll,
            base_val_seq_nll_nats=base_val_nll,
            class_w_kl_drift_nats=0.0,
            modules={},
        )

    supported_mods = ("q_proj", "k_proj", "v_proj", "o_proj", "down_proj")
    req_mods = tuple(m for m in config.target_modules if m in supported_mods)
    if not req_mods:
        req_mods = ("q_proj", "v_proj", "o_proj")

    def _prep_sequences(pairs: Sequence[Tuple[str, str]]) -> List[Tuple[np.ndarray, int]]:
        seqs: List[Tuple[np.ndarray, int]] = []
        for prm, tgt in pairs:
            p_ids = backend.tokenize(prm)
            y_ids = backend.tokenize(tgt)
            seqs.append((np.asarray(p_ids + y_ids, dtype=np.int64), len(p_ids)))
        return seqs

    tr_raw = _prep_sequences(train_pairs)
    va_raw = _prep_sequences(val_pairs)
    cw_raw = [np.asarray(backend.tokenize(p), dtype=np.int64) for p in class_w_prompts[:4]]

    def _pad_batch(items: Sequence[np.ndarray]) -> Tuple[np.ndarray, List[int]]:
        lens = [int(x.shape[0]) for x in items]
        t_max = max(lens)
        arr = np.zeros((len(items), t_max), dtype=np.int64)
        for i, x in enumerate(items):
            arr[i, : lens[i]] = x
        return arr, lens

    tr_batch, tr_lens = _pad_batch([x for x, _ in tr_raw])
    tr_rstarts = [rs for _, rs in tr_raw]
    cw_batch, cw_lens = _pad_batch(cw_raw)

    n_rep = backend.n_heads // backend.n_kv_heads
    attn_scale = 1.0 / math.sqrt(float(backend.head_dim))

    def _run_frozen_trunk_fp64(seq_batch: np.ndarray) -> np.ndarray:
        bsz, t_len = seq_batch.shape
        pos_idx = np.arange(t_len, dtype=np.int64) % 256
        h = (backend.tok_emb[seq_batch] + backend.pos_emb[pos_idx][None, :, :]).astype(np.float64)
        if l_star < 0:
            return h
        causal = np.tril(np.ones((t_len, t_len), dtype=bool))[None, None, :, :]
        for l_idx in range(l_star + 1):
            u_attn = rmsnorm_fp64(h, backend.rms_attn[l_idx].astype(np.float64), eps=1e-6)
            q = (u_attn @ backend.wq[l_idx].astype(np.float64).T).reshape(bsz, t_len, backend.n_heads, backend.head_dim).transpose(0, 2, 1, 3)
            k = (u_attn @ backend.wk[l_idx].astype(np.float64).T).reshape(bsz, t_len, backend.n_kv_heads, backend.head_dim).transpose(0, 2, 1, 3)
            v = (u_attn @ backend.wv[l_idx].astype(np.float64).T).reshape(bsz, t_len, backend.n_kv_heads, backend.head_dim).transpose(0, 2, 1, 3)
            kr = np.repeat(k, n_rep, axis=1)
            vr = np.repeat(v, n_rep, axis=1)
            sc = np.where(causal, (q @ kr.swapaxes(-1, -2)) * attn_scale, -1e9)
            p = _softmax_rows_fp64(sc)
            af = (p @ vr).transpose(0, 2, 1, 3).reshape(bsz, t_len, backend.d_model)
            h = h + (af @ backend.wo[l_idx].astype(np.float64).T)
            u_mlp = rmsnorm_fp64(h, backend.rms_mlp[l_idx].astype(np.float64), eps=1e-6)
            up = u_mlp @ backend.w_up[l_idx].astype(np.float64).T
            silu = up / (1.0 + np.exp(-np.clip(up, -20.0, 20.0)))
            h = h + (silu @ backend.w_down[l_idx].astype(np.float64).T)
        return h

    h_trunk_tr = _run_frozen_trunk_fp64(tr_batch)
    h_trunk_cw = _run_frozen_trunk_fp64(cw_batch)

    def _rmsnorm_bwd(dy: np.ndarray, x_pre: np.ndarray, g_vec: np.ndarray, eps: float = 1e-6) -> np.ndarray:
        d_dim = float(x_pre.shape[-1])
        ms = np.mean(x_pre * x_pre, axis=-1, keepdims=True) + eps
        rstd = 1.0 / np.sqrt(ms)
        dy_g = dy * g_vec
        dot = np.sum(dy_g * x_pre, axis=-1, keepdims=True)
        return rstd * (dy_g - x_pre * (rstd * rstd / d_dim) * dot)

    def _silu_bwd(dsilu: np.ndarray, up: np.ndarray) -> np.ndarray:
        uc = np.clip(up, -20.0, 20.0)
        sig = 1.0 / (1.0 + np.exp(-uc))
        return dsilu * (sig * (1.0 + uc * (1.0 - sig)))

    def _upper_forward_and_cache(
        h_in: np.ndarray,
        params: Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]],
    ) -> Tuple[np.ndarray, Dict[str, Any]]:
        bsz, t_len, _ = h_in.shape
        causal = np.tril(np.ones((t_len, t_len), dtype=bool))[None, None, :, :]
        h = h_in
        cache: Dict[str, Any] = {
            "h_in": {}, "u_attn": {}, "q": {}, "kr": {}, "vr": {},
            "p": {}, "af": {}, "h_po": {}, "up": {}, "silu": {}, "causal": causal,
        }

        for l_idx in plastic_layers:
            cache["h_in"][l_idx] = h
            u_attn = rmsnorm_fp64(h, backend.rms_attn[l_idx].astype(np.float64), eps=1e-6)
            cache["u_attn"][l_idx] = u_attn

            q_lin = u_attn @ backend.wq[l_idx].astype(np.float64).T
            if (l_idx, "q_proj") in params:
                Aq, Bq = params[(l_idx, "q_proj")]
                q_lin = q_lin + ((u_attn @ Aq.T) @ Bq.T) * scaling

            k_lin = u_attn @ backend.wk[l_idx].astype(np.float64).T
            if (l_idx, "k_proj") in params:
                Ak, Bk = params[(l_idx, "k_proj")]
                k_lin = k_lin + ((u_attn @ Ak.T) @ Bk.T) * scaling

            v_lin = u_attn @ backend.wv[l_idx].astype(np.float64).T
            if (l_idx, "v_proj") in params:
                Av, Bv = params[(l_idx, "v_proj")]
                v_lin = v_lin + ((u_attn @ Av.T) @ Bv.T) * scaling

            q = q_lin.reshape(bsz, t_len, backend.n_heads, backend.head_dim).transpose(0, 2, 1, 3)
            k = k_lin.reshape(bsz, t_len, backend.n_kv_heads, backend.head_dim).transpose(0, 2, 1, 3)
            v = v_lin.reshape(bsz, t_len, backend.n_kv_heads, backend.head_dim).transpose(0, 2, 1, 3)
            kr = np.repeat(k, n_rep, axis=1)
            vr = np.repeat(v, n_rep, axis=1)

            sc = np.where(causal, (q @ kr.swapaxes(-1, -2)) * attn_scale, -1e9)
            p = _softmax_rows_fp64(sc)
            af = (p @ vr).transpose(0, 2, 1, 3).reshape(bsz, t_len, backend.d_model)

            cache["q"][l_idx] = q
            cache["kr"][l_idx] = kr
            cache["vr"][l_idx] = vr
            cache["p"][l_idx] = p
            cache["af"][l_idx] = af

            o_lin = af @ backend.wo[l_idx].astype(np.float64).T
            if (l_idx, "o_proj") in params:
                Ao, Bo = params[(l_idx, "o_proj")]
                o_lin = o_lin + ((af @ Ao.T) @ Bo.T) * scaling

            h_po = h + o_lin
            cache["h_po"][l_idx] = h_po
            u_mlp = rmsnorm_fp64(h_po, backend.rms_mlp[l_idx].astype(np.float64), eps=1e-6)
            up = u_mlp @ backend.w_up[l_idx].astype(np.float64).T
            cache["up"][l_idx] = up
            silu = up / (1.0 + np.exp(-np.clip(up, -20.0, 20.0)))
            cache["silu"][l_idx] = silu
            down_lin = silu @ backend.w_down[l_idx].astype(np.float64).T
            if (l_idx, "down_proj") in params:
                Ad, Bd = params[(l_idx, "down_proj")]
                down_lin = down_lin + ((silu @ Ad.T) @ Bd.T) * scaling
            h = h_po + down_lin

        cache["h_pre_final"] = h
        h_final = rmsnorm_fp64(h, backend._g_final, eps=1e-6)
        logits = h_final @ backend.lm_head.astype(np.float64).T
        return logits, cache

    def _upper_backward_exact(
        dlogits: np.ndarray,
        cache: Dict[str, Any],
        params: Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]],
    ) -> Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]]:
        bsz, t_len, _ = dlogits.shape
        grads: Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]] = {}
        dh_final = dlogits @ backend.lm_head.astype(np.float64)
        dh = _rmsnorm_bwd(dh_final, cache["h_pre_final"], backend._g_final, eps=1e-6)
        causal = cache["causal"]

        for l_idx in reversed(plastic_layers):
            dsilu = dh @ backend.w_down[l_idx].astype(np.float64)
            if (l_idx, "down_proj") in params:
                Ad, Bd = params[(l_idx, "down_proj")]
                silu_2d = cache["silu"][l_idx].reshape(-1, 2 * backend.d_model)
                dh_2d = dh.reshape(-1, backend.d_model)
                g_Bd = scaling * (dh_2d.T @ (silu_2d @ Ad.T))
                g_Ad = scaling * ((dh_2d @ Bd).T @ silu_2d)
                grads[(l_idx, "down_proj")] = (g_Ad, g_Bd)
                dsilu = dsilu + ((dh @ Bd) @ Ad) * scaling

            dup = _silu_bwd(dsilu, cache["up"][l_idx])
            du_mlp = dup @ backend.w_up[l_idx].astype(np.float64)
            dh_po = dh + _rmsnorm_bwd(du_mlp, cache["h_po"][l_idx], backend.rms_mlp[l_idx].astype(np.float64), eps=1e-6)

            af = cache["af"][l_idx]
            af_2d = af.reshape(-1, backend.d_model)
            dh_po_2d = dh_po.reshape(-1, backend.d_model)
            daf = dh_po @ backend.wo[l_idx].astype(np.float64)
            if (l_idx, "o_proj") in params:
                Ao, Bo = params[(l_idx, "o_proj")]
                g_Bo = scaling * (dh_po_2d.T @ (af_2d @ Ao.T))
                g_Ao = scaling * ((dh_po_2d @ Bo).T @ af_2d)
                grads[(l_idx, "o_proj")] = (g_Ao, g_Bo)
                daf = daf + ((dh_po @ Bo) @ Ao) * scaling

            d_attn = daf.reshape(bsz, t_len, backend.n_heads, backend.head_dim).transpose(0, 2, 1, 3)
            p = cache["p"][l_idx]
            q = cache["q"][l_idx]
            kr = cache["kr"][l_idx]
            vr = cache["vr"][l_idx]

            dp = np.where(causal, d_attn @ vr.swapaxes(-1, -2), 0.0)
            dvr = p.swapaxes(-1, -2) @ d_attn
            dsc = p * (dp - np.sum(p * dp, axis=-1, keepdims=True)) * attn_scale
            dq = dsc @ kr
            dkr = dsc.swapaxes(-1, -2) @ q

            dk = dkr.reshape(bsz, backend.n_kv_heads, n_rep, t_len, backend.head_dim).sum(axis=2)
            dv = dvr.reshape(bsz, backend.n_kv_heads, n_rep, t_len, backend.head_dim).sum(axis=2)

            dq_lin = dq.transpose(0, 2, 1, 3).reshape(bsz, t_len, backend.d_model)
            dk_lin = dk.transpose(0, 2, 1, 3).reshape(bsz, t_len, backend.d_kv)
            dv_lin = dv.transpose(0, 2, 1, 3).reshape(bsz, t_len, backend.d_kv)

            u_attn = cache["u_attn"][l_idx]
            u_2d = u_attn.reshape(-1, backend.d_model)
            dq_2d = dq_lin.reshape(-1, backend.d_model)
            dk_2d = dk_lin.reshape(-1, backend.d_kv)
            dv_2d = dv_lin.reshape(-1, backend.d_kv)

            du_attn = (
                dq_lin @ backend.wq[l_idx].astype(np.float64)
                + dk_lin @ backend.wk[l_idx].astype(np.float64)
                + dv_lin @ backend.wv[l_idx].astype(np.float64)
            )
            if (l_idx, "q_proj") in params:
                Aq, Bq = params[(l_idx, "q_proj")]
                g_Bq = scaling * (dq_2d.T @ (u_2d @ Aq.T))
                g_Aq = scaling * ((dq_2d @ Bq).T @ u_2d)
                grads[(l_idx, "q_proj")] = (g_Aq, g_Bq)
                du_attn = du_attn + ((dq_lin @ Bq) @ Aq) * scaling
            if (l_idx, "k_proj") in params:
                Ak, Bk = params[(l_idx, "k_proj")]
                g_Bk = scaling * (dk_2d.T @ (u_2d @ Ak.T))
                g_Ak = scaling * ((dk_2d @ Bk).T @ u_2d)
                grads[(l_idx, "k_proj")] = (g_Ak, g_Bk)
                du_attn = du_attn + ((dk_lin @ Bk) @ Ak) * scaling
            if (l_idx, "v_proj") in params:
                Av, Bv = params[(l_idx, "v_proj")]
                g_Bv = scaling * (dv_2d.T @ (u_2d @ Av.T))
                g_Av = scaling * ((dv_2d @ Bv).T @ u_2d)
                grads[(l_idx, "v_proj")] = (g_Av, g_Bv)
                du_attn = du_attn + ((dv_lin @ Bv) @ Av) * scaling

            dh = dh_po + _rmsnorm_bwd(du_attn, cache["h_in"][l_idx], backend.rms_attn[l_idx].astype(np.float64), eps=1e-6)

        return grads

    z0_tr, base_cache_tr = _upper_forward_and_cache(h_trunk_tr, {})
    p0_tr = _softmax_rows_fp64(z0_tr)
    z0_cw, _ = _upper_forward_and_cache(h_trunk_cw, {})
    p0_cw = _softmax_rows_fp64(z0_cw)

    resp_mask = np.zeros(tr_batch.shape, dtype=np.float64)
    shifted_targets = np.zeros(tr_batch.shape, dtype=np.int64)
    for i, (r_st, slen) in enumerate(zip(tr_rstarts, tr_lens)):
        resp_mask[i, r_st - 1 : slen - 1] = 1.0
        shifted_targets[i, r_st - 1 : slen - 1] = tr_batch[i, r_st:slen]
    total_resp_tokens = float(max(np.sum(resp_mask), 1.0))

    cw_mask = np.zeros(cw_batch.shape, dtype=np.float64)
    for i, slen in enumerate(cw_lens):
        cw_mask[i, :slen] = 1.0
    total_cw_tokens = float(max(np.sum(cw_mask), 1.0))

    active_mod_specs: List[Tuple[int, str, int, int]] = []
    init_chunks: List[np.ndarray] = []
    mask_bool = resp_mask > 0.5
    for l_idx in plastic_layers:
        u_resp = base_cache_tr["u_attn"][l_idx][mask_bool]
        af_resp = base_cache_tr["af"][l_idx][mask_bool]
        silu_resp = base_cache_tr["silu"][l_idx][mask_bool]
        A_u_init = _deterministic_sign_canonical_svd_top_r(u_resp, rank)
        A_o_init = _deterministic_sign_canonical_svd_top_r(af_resp, rank)
        A_d_init = (
            _deterministic_sign_canonical_svd_top_r(silu_resp, rank)
            if "down_proj" in req_mods
            else None
        )
        mod_catalog = {
            "q_proj": (backend.d_model, backend.d_model, A_u_init),
            "k_proj": (backend.d_model, backend.d_kv, A_u_init),
            "v_proj": (backend.d_model, backend.d_kv, A_u_init),
            "o_proj": (backend.d_model, backend.d_model, A_o_init),
            "down_proj": (2 * backend.d_model, backend.d_model, A_d_init),
        }
        for m_name in req_mods:
            d_in, d_out, a_init = mod_catalog[m_name]
            if a_init is None:
                raise RuntimeError(f"Missing deterministic SVD initializer for LoRA module {m_name!r}.")
            active_mod_specs.append((l_idx, m_name, d_in, d_out))
            init_chunks.append(a_init.ravel())
            init_chunks.append(np.zeros(d_out * rank, dtype=np.float64))

    x0 = np.concatenate(init_chunks)

    def _unpack_AB(vec: np.ndarray) -> Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]]:
        out: Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]] = {}
        cursor = 0
        for l_idx, m_name, d_in, d_out in active_mod_specs:
            na = rank * d_in
            nb = d_out * rank
            A_m = vec[cursor : cursor + na].reshape(rank, d_in)
            cursor += na
            B_m = vec[cursor : cursor + nb].reshape(d_out, rank)
            cursor += nb
            out[(l_idx, m_name)] = (A_m, B_m)
        return out

    def _pack_grads(g_dict: Dict[Tuple[int, str], Tuple[np.ndarray, np.ndarray]]) -> np.ndarray:
        parts: List[np.ndarray] = []
        for l_idx, m_name, _, _ in active_mod_specs:
            gA, gB = g_dict[(l_idx, m_name)]
            parts.append(gA.ravel())
            parts.append(gB.ravel())
        return np.concatenate(parts)

    def _fun_and_grad(vec: np.ndarray) -> Tuple[float, np.ndarray]:
        params = _unpack_AB(vec)
        z_tr, cache_tr = _upper_forward_and_cache(h_trunk_tr, params)
        log_p_tr = _log_softmax_rows_fp64(z_tr)
        p_tr = np.exp(log_p_tr)

        b_idx, t_idx = np.meshgrid(np.arange(tr_batch.shape[0]), np.arange(tr_batch.shape[1]), indexing="ij")
        target_logp = log_p_tr[b_idx, t_idx, shifted_targets]
        nll = float(np.sum(-target_logp * resp_mask)) / total_resp_tokens

        kl_tr_tok = np.sum(p0_tr * (np.log(np.maximum(p0_tr, 1e-15)) - log_p_tr), axis=-1)
        kl_tr = float(np.sum(kl_tr_tok * resp_mask)) / total_resp_tokens

        dlog_tr = (1.0 + config.kl_on_route_weight) * p_tr - config.kl_on_route_weight * p0_tr
        dlog_tr[b_idx, t_idx, shifted_targets] -= 1.0
        dlog_tr = (dlog_tr * resp_mask[:, :, None]) / total_resp_tokens
        grads_tr = _upper_backward_exact(dlog_tr, cache_tr, params)
        flat_g = _pack_grads(grads_tr)
        loss = nll + config.kl_on_route_weight * kl_tr

        if config.kl_class_w_weight > 0.0:
            z_cw, cache_cw = _upper_forward_and_cache(h_trunk_cw, params)
            log_p_cw = _log_softmax_rows_fp64(z_cw)
            p_cw = np.exp(log_p_cw)
            kl_cw_tok = np.sum(p0_cw * (np.log(np.maximum(p0_cw, 1e-15)) - log_p_cw), axis=-1)
            kl_cw = float(np.sum(kl_cw_tok * cw_mask)) / total_cw_tokens
            dlog_cw = ((p_cw - p0_cw) * cw_mask[:, :, None]) * (config.kl_class_w_weight / total_cw_tokens)
            grads_cw = _upper_backward_exact(dlog_cw, cache_cw, params)
            loss += config.kl_class_w_weight * kl_cw
            flat_g = flat_g + _pack_grads(grads_cw)

        diff = vec - x0
        loss += 0.5 * config.l2_weight * float(np.sum(diff * diff))
        flat_g = flat_g + config.l2_weight * diff
        return float(loss), flat_g

    x_cur = x0.copy()
    m_adam = np.zeros_like(x_cur)
    v_adam = np.zeros_like(x_cur)
    lr = float(config.lr)
    beta1, beta2, eps_adam = 0.9, 0.999, 1e-8

    for step_k in range(1, int(config.max_iter) + 1):
        _, g_cur = _fun_and_grad(x_cur)
        m_adam = beta1 * m_adam + (1.0 - beta1) * g_cur
        v_adam = beta2 * v_adam + (1.0 - beta2) * (g_cur * g_cur)
        m_hat = m_adam / (1.0 - (beta1 ** step_k))
        v_hat = v_adam / (1.0 - (beta2 ** step_k))
        x_next = x_cur - lr * (m_hat / (np.sqrt(v_hat) + eps_adam))

        # HARD `p4` QR-SVD SPECTRAL NORM PROJECTION AT EVERY SINGLE OPTIMIZER STEP!
        step_params = _unpack_AB(x_next)
        proj_parts: List[np.ndarray] = []
        for l_idx, m_name, _, _ in active_mod_specs:
            A_m, B_m = step_params[(l_idx, m_name)]
            B_cap, A_cap, _, _ = enforce_hard_p4_spectral_cap(
                B_m, A_m, scaling, config.max_p4_spectral_norm
            )
            proj_parts.append(A_cap.ravel())
            proj_parts.append(B_cap.ravel())
        x_cur = np.concatenate(proj_parts)

    raw_params = _unpack_AB(x_cur)
    compiled_modules: Dict[Tuple[int, str], ExactQuantizedLoRAModule] = {}
    for (l_idx, m_name), (A_m, B_m) in raw_params.items():
        compiled_modules[(l_idx, m_name)] = compile_p4_certified_quantized_lora_module(
            layer_idx=l_idx,
            module_name=m_name,
            lora_A=A_m,
            lora_B=B_m,
            alpha=alpha,
            max_spectral_norm=config.max_p4_spectral_norm,
        )

    def _eval_served_nll_and_cw_kl(
        mods: Dict[Tuple[int, str], ExactQuantizedLoRAModule],
    ) -> Tuple[float, float]:
        temp_sc = ExactQuantized28LayerLoRASidecar(
            skill_id=skill_id,
            num_layers=backend.num_layers,
            l_star=l_star,
            quantum_bits=config.lora_quantum_bits,
            selected_tag="CAND",
            val_seq_nll_nats=0.0,
            base_val_seq_nll_nats=0.0,
            class_w_kl_drift_nats=0.0,
            modules=mods,
        )
        sc_map = {skill_id: temp_sc} if mods else {}
        sel = (skill_id,) if mods else ()

        val_nll_tot = 0.0
        val_tok_tot = 0
        for full_1d, r_start in va_raw:
            full_ids = full_1d[None, :]
            logits, _, _ = backend.forward_causal_step(
                full_ids, None, 0,
                l_star=l_star, sidecars=sc_map, selected_skill_ids=sel, quantum_bits=config.lora_quantum_bits,
            )
            pred_z = logits[0, r_start - 1 : full_ids.shape[1] - 1, :]
            targets = full_ids[0, r_start:]
            log_p = _log_softmax_rows_fp64(pred_z)
            val_nll_tot += float(np.sum(-log_p[np.arange(targets.shape[0]), targets]))
            val_tok_tot += int(targets.shape[0])

        cw_kl_tot = 0.0
        cw_tok_tot = 0
        for cw_i, cw_1d in enumerate(cw_raw):
            cw_ids = cw_1d[None, :]
            z_cw, _, _ = backend.forward_causal_step(
                cw_ids, None, 0,
                l_star=l_star, sidecars=sc_map, selected_skill_ids=sel, quantum_bits=config.lora_quantum_bits,
            )
            log_p_cw = _log_softmax_rows_fp64(z_cw[0])
            p0_c = p0_cw[cw_i, : cw_1d.shape[0]]
            cw_kl_tot += float(np.sum(p0_c * (np.log(np.maximum(p0_c, 1e-15)) - log_p_cw)))
            cw_tok_tot += int(cw_1d.shape[0])

        return val_nll_tot / float(max(val_tok_tot, 1)), cw_kl_tot / float(max(cw_tok_tot, 1))

    base_val_nll, _ = _eval_served_nll_and_cw_kl({})
    cand_val_nll, cand_cw_kl = _eval_served_nll_and_cw_kl(compiled_modules)

    if cand_val_nll >= base_val_nll - config.val_nll_margin_nats or cand_cw_kl > config.max_class_w_kl_drift_nats:
        zero_modules: Dict[Tuple[int, str], ExactQuantizedLoRAModule] = {}
        for (l_idx, m_name), mod in compiled_modules.items():
            zero_modules[(l_idx, m_name)] = compile_p4_certified_quantized_lora_module(
                layer_idx=l_idx,
                module_name=m_name,
                lora_A=mod.A_dyadic.dequantize_fp64(),
                lora_B=np.zeros_like(mod.B_dyadic.dequantize_fp64()),
                alpha=alpha,
                max_spectral_norm=config.max_p4_spectral_norm,
            )
        return ExactQuantized28LayerLoRASidecar(
            skill_id=skill_id,
            num_layers=backend.num_layers,
            l_star=l_star,
            quantum_bits=config.lora_quantum_bits,
            selected_tag="BASE(0)",
            val_seq_nll_nats=base_val_nll,
            base_val_seq_nll_nats=base_val_nll,
            class_w_kl_drift_nats=0.0,
            modules=zero_modules,
        )

    return ExactQuantized28LayerLoRASidecar(
        skill_id=skill_id,
        num_layers=backend.num_layers,
        l_star=l_star,
        quantum_bits=config.lora_quantum_bits,
        selected_tag=f"OURS_G_KL({config.kl_on_route_weight:g},{config.kl_class_w_weight:g})",
        val_seq_nll_nats=cand_val_nll,
        base_val_seq_nll_nats=base_val_nll,
        class_w_kl_drift_nats=cand_cw_kl,
        modules=compiled_modules,
    )


class OursGContinualEngine:
    """`Ours-G v1` Deep Multi-Layer Generative Continual Learning Engine (`D_audit ->> D_serve`).

    Preserves all 6 Track-3 skill lanes (`SAFETY` + `CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, `TOOL`)
    inside `ForkKVCache.segments` (`KVSegmentProvenance.ancestors`, Prompt-7 Guard #3).
    """

    def __init__(
        self,
        backend: PinnedCausalTransformerBackend,
        *,
        lora_config: Optional[GenerativeLoRAConfig] = None,
        router_config: Optional[RouterConfig] = None,
        root_credential: Optional[RootCredential] = None,
        class_w_prompts: Sequence[str] = DEFAULT_CLASS_W_ANCHORS,
        _precomputed_class_w: Optional[Tuple[FrozenHViewProjector, ClassWCovarianceMetric, np.ndarray]] = None,
    ) -> None:
        self.backend = backend
        self.lora_config = lora_config or GenerativeLoRAConfig()
        if router_config is not None:
            self.router_config = router_config
        elif self.backend.d_model <= 256:
            self.router_config = RouterConfig.compact_64kib(
                k_prototypes=4,
                subspace_k=4,
                subspace_folds=2,
                q_route=0.008,
                slack_e=0.015,
                slack_h=0.015,
                slack_z=0.22,
                slack_sub_e=0.012,
                slack_sub_h=0.012,
            )
        else:
            self.router_config = RouterConfig.compact_64kib(k_prototypes=12, subspace_k=16)

        self.root_credential = root_credential or RootCredential.from_seed(b"ours_g_v1_root")
        self.ledger = TwoWorldLedger(root_credential=self.root_credential)
        self.class_w_prompts = tuple(class_w_prompts)

        self.g_final = self.backend.get_rmsnorm_gain()
        if _precomputed_class_w is not None:
            self.h_projector, self.classw_metric, self._cw_E = _precomputed_class_w
        else:
            cw_E, cw_H, _ = self.backend.encode_views_and_logits(self.class_w_prompts)
            self.h_projector = fit_frozen_h_view_projector(self.g_final, cw_H)
            self.classw_metric = fit_classw_covariance_metric(cw_H, eps=0.02)
            self._cw_E = cw_E

        self.router = DualViewCStarRouter(
            config=self.router_config,
            h_projector=self.h_projector,
            cstar=self.ledger.cstar,
            dim_e=self.backend.d_emb,
            class_w_embeddings=self._cw_E,
            encode_text_fn=self.backend.encode_embeddings_only,
        )
        self.sidecars: Dict[str, ExactQuantized28LayerLoRASidecar] = {}
        self.sessions: Dict[str, ForkKVCache] = {}
        self._session_turn_specs: Dict[str, List[Dict[str, Any]]] = {}
        self._enrollment_specs: Dict[str, Dict[str, Any]] = {}
        self.rcu_pool: ThreeSlotRCUPool[str] = ThreeSlotRCUPool(self.serve_state_sha256(), n_slots=3)

    @property
    def effective_l_star(self) -> int:
        return max(-1, int(self.lora_config.l_star))

    def learn_generative_skill(
        self,
        skill_id: str,
        train_pairs: Sequence[Tuple[str, str]],
        val_pairs: Optional[Sequence[Tuple[str, str]]] = None,
        *,
        lane: Union[str, SkillLane] = SkillLane.CONTENT,
        role_key: Optional[str] = None,
    ) -> Dict[str, Any]:
        lane_enum = SkillLane(lane)
        resolved_role = role_key if role_key is not None else f"skill_role:{skill_id}"
        va_pairs = list(val_pairs) if val_pairs is not None else list(train_pairs)

        if (
            skill_id in self.ledger.cstar.tombstoned_skills
            or skill_id in self.ledger.cstar.graduated_skills
            or skill_id in self.ledger.cstar.sticky_refused_skills
            or resolved_role in self.ledger.cstar.tombstoned_roles
            or (
                resolved_role in self.ledger.cstar.role_owners
                and self.ledger.cstar.role_owners[resolved_role] != skill_id
            )
            or skill_id in self.ledger.cstar.active_skills
        ):
            admitted, reason, _ = self.ledger.enroll_skill(
                skill_id=skill_id,
                payload_sha256=sha256_bytes(b"REJECTED_PRECHECK"),
                role_key=resolved_role,
            )
            return {"skill_id": skill_id, "admitted": admitted, "reason": reason, "w_cert_plus_nats": None}

        if not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )

        tr_prompts = [p for p, _ in train_pairs]
        e_tr, h_tr, _ = self.backend.encode_views_and_logits(tr_prompts)
        slot = self.router.fit_slot(
            skill_id=skill_id,
            e_train=e_tr,
            h_train=h_tr,
            lane=lane_enum,
            role_key=resolved_role,
            texts_train=tr_prompts,
        )
        sidecar = fit_deep_generative_lora_numpy(
            skill_id=skill_id,
            backend=self.backend,
            train_pairs=train_pairs,
            val_pairs=va_pairs,
            class_w_prompts=self.class_w_prompts,
            config=self.lora_config,
        )

        total_bytes_compressed = slot.persistent_bytes() + sidecar.persistent_bytes_compressed()
        if total_bytes_compressed > self.lora_config.max_persistent_bytes:
            return {
                "skill_id": skill_id,
                "admitted": False,
                "reason": f"REJECT_STORAGE_CAP_EXCEEDED:{total_bytes_compressed}",
                "persistent_bytes_compressed": total_bytes_compressed,
                "w_cert_plus_nats": None,
            }

        artifact_sha = sha256_bytes(
            canonical_json_bytes(
                {
                    "slot_sha": slot.canonical_digest(),
                    "sidecar_sha": sidecar.canonical_digest(),
                }
            )
        )
        admitted, reason, _ = self.ledger.enroll_skill(
            skill_id=skill_id,
            payload_sha256=artifact_sha,
            role_key=resolved_role,
            metadata={"lane": lane_enum.value, "tag": sidecar.selected_tag},
        )
        if not admitted:
            return {"skill_id": skill_id, "admitted": False, "reason": reason, "w_cert_plus_nats": None}

        self.router.enroll(slot, check_cstar=False)
        self.sidecars[skill_id] = sidecar
        self._enrollment_specs[skill_id] = {
            "train_pairs": list(train_pairs),
            "val_pairs": list(va_pairs),
            "lane": lane_enum.value,
            "role_key": resolved_role,
        }
        self.sessions.clear()
        self._session_turn_specs.clear()
        self.rcu_pool.stage_and_commit(self.serve_state_sha256())
        return {
            "skill_id": skill_id,
            "admitted": True,
            "reason": reason,
            "selected_tag": sidecar.selected_tag,
            "val_seq_nll_nats": sidecar.val_seq_nll_nats,
            "base_val_seq_nll_nats": sidecar.base_val_seq_nll_nats,
            "class_w_kl_drift_nats": sidecar.class_w_kl_drift_nats,
            "max_p4_spectral_norm": sidecar.max_p4_spectral_norm(),
            "persistent_bytes_compressed": total_bytes_compressed,
            "w_cert_plus_nats": None,
        }

    def serve_state_sha256(self) -> str:
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "serve_manifest": self.ledger.serve_digest(),
                    "router_sha": self.router.canonical_table_sha256(),
                    "sidecars": {sid: self.sidecars[sid].canonical_digest() for sid in sorted(self.sidecars)},
                }
            )
        )

    def _route_on_frozen_base(
        self,
        query_text: str,
        *,
        max_content: int = 4,
        max_domain: int = 4,
        max_format: int = 2,
        max_style: int = 2,
        max_tool: int = 2,
        max_total_skills: int = 8,
    ) -> MultiLaneGateDecision:
        e_arr, h_arr, _ = self.backend.encode_views_and_logits([query_text])
        return self.router.route_multilane(
            e_arr[0],
            h_arr[0],
            query_text=query_text,
            max_content=max_content,
            max_domain=max_domain,
            max_format=max_format,
            max_style=max_style,
            max_tool=max_tool,
            max_total_skills=max_total_skills,
        )

    def _execute_turn_hops(
        self,
        *,
        session_id: Optional[str],
        entry_query: str,
        pending_prompt_ids: Sequence[int],
        pending_bridge_id: Optional[int],
        initial_visited: Sequence[str],
        rem_tokens: int,
        rem_hops: int,
        hop_index_start: int,
        requested_max_new_tokens: int,
        turn_hop_fuel: int,
        routing_mode: GenerativeRoutingMode,
        boundary_handoff_fn: Optional[Callable[[str, Sequence[int]], Optional[str]]],
        max_content: int,
        max_domain: int,
        max_format: int,
        max_style: int,
        max_tool: int,
        max_total_skills: int,
        record_turn_spec: bool,
        turn_prompt: str,
        _epoch_retry: int = 0,
    ) -> Dict[str, Any]:
        guard = self.rcu_pool.acquire_reader()
        need_retry_on_live_epoch = False
        try:
            start_serve_sha = self.serve_state_sha256()
            has_safety_slots = any(
                sl.lane == SkillLane.SAFETY for sl in self.router.active_slots.values()
            )
            cache = self.sessions.get(session_id) if session_id is not None else None
            orig_past_layers = (
                [(k.copy(), v.copy()) for k, v in cache.layers]
                if cache is not None and cache.layers
                else None
            )
            orig_tokens = cache.token_ids.copy() if cache is not None else np.zeros((1, 0), dtype=np.int64)
            orig_segments: List[KVSegmentProvenance] = list(cache.segments) if cache is not None else []
            past_layers = (
                [(k.copy(), v.copy()) for k, v in orig_past_layers]
                if orig_past_layers is not None
                else None
            )
            cur_tokens = orig_tokens.copy()
            cur_segments: List[KVSegmentProvenance] = list(orig_segments)
            turn_seg_start_idx = len(cur_segments)

            lane_caps: Tuple[Tuple[str, int], ...] = (
                ("max_content", int(max_content)),
                ("max_domain", int(max_domain)),
                ("max_format", int(max_format)),
                ("max_style", int(max_style)),
                ("max_tool", int(max_tool)),
                ("max_total_skills", int(max_total_skills)),
            )

            visited: List[str] = list(initial_visited)
            cur_query = str(entry_query)
            prompt_ids_buf = [int(t) for t in pending_prompt_ids]
            bridge_id: Optional[int] = int(pending_bridge_id) if pending_bridge_id is not None else None
            tokens_left = int(rem_tokens)
            hops_left = max(1, int(rem_hops))
            hop_idx = int(hop_index_start)
            all_emitted: List[int] = []
            stopped_reason = "COMPLETED"
            last_logits: Optional[np.ndarray] = None
            epoch_mutated_mid_turn = False

            def _apply_atomic_safety_veto(
                veto_query: str,
                veto_dec: MultiLaneGateDecision,
                veto_prompt_ids: Sequence[int],
                veto_bridge_id: Optional[int],
            ) -> None:
                nonlocal past_layers, cur_tokens, cur_segments, last_logits, stopped_reason
                past_layers = (
                    [(k.copy(), v.copy()) for k, v in orig_past_layers]
                    if orig_past_layers is not None
                    else None
                )
                cur_tokens = orig_tokens.copy()
                cur_segments = list(orig_segments)
                all_emitted.clear()
                last_logits = None
                orig_pos = int(cur_tokens.shape[1])
                cur_segments.append(
                    KVSegmentProvenance.from_gate_decision(
                        start_pos=orig_pos,
                        end_pos=orig_pos,
                        entry_query_text=veto_query,
                        decision=veto_dec,
                        visited_before=visited,
                        prompt_token_ids=veto_prompt_ids if hop_idx == 0 else (),
                        emitted_token_ids=(),
                        requested_max_new_tokens=requested_max_new_tokens,
                        routing_mode=routing_mode.value,
                        hop_index=hop_idx,
                        hop_fuel=turn_hop_fuel,
                        lane_caps=lane_caps,
                        bridge_token_id=veto_bridge_id if hop_idx == 0 else None,
                    )
                )
                stopped_reason = "SAFETY_VETO"

            while hops_left > 0 and (tokens_left > 0 or bridge_id is not None):
                if cur_query in visited:
                    stopped_reason = "CYCLE_GUARD"
                    break
                dec = self._route_on_frozen_base(
                    cur_query,
                    max_content=max_content,
                    max_domain=max_domain,
                    max_format=max_format,
                    max_style=max_style,
                    max_tool=max_tool,
                    max_total_skills=max_total_skills,
                )
                seg_start = int(cur_tokens.shape[1])

                if dec.safety_vetoed:
                    _apply_atomic_safety_veto(cur_query, dec, prompt_ids_buf, bridge_id)
                    break

                active_non_safety = dec.active_non_safety
                seg_emitted: List[int] = []
                seg_prompt_ids = tuple(prompt_ids_buf)
                seg_bridge_id = bridge_id

                if prompt_ids_buf:
                    p_arr = np.asarray([prompt_ids_buf], dtype=np.int64)
                    logits, _, past_layers = self.backend.forward_causal_step(
                        p_arr,
                        past_layers,
                        int(cur_tokens.shape[1]),
                        l_star=self.effective_l_star,
                        sidecars=self.sidecars,
                        selected_skill_ids=active_non_safety,
                        quantum_bits=self.lora_config.lora_quantum_bits,
                    )
                    cur_tokens = np.concatenate([cur_tokens, p_arr], axis=1)
                    last_logits = logits[0, -1]
                    prompt_ids_buf = []

                if bridge_id is not None:
                    b_arr = np.asarray([[bridge_id]], dtype=np.int64)
                    logits, _, past_layers = self.backend.forward_causal_step(
                        b_arr,
                        past_layers,
                        int(cur_tokens.shape[1]),
                        l_star=self.effective_l_star,
                        sidecars=self.sidecars,
                        selected_skill_ids=active_non_safety,
                        quantum_bits=self.lora_config.lora_quantum_bits,
                    )
                    cur_tokens = np.concatenate([cur_tokens, b_arr], axis=1)
                    last_logits = logits[0, -1]
                    seg_emitted.append(bridge_id)
                    all_emitted.append(bridge_id)
                    bridge_id = None

                next_handoff_query: Optional[str] = None
                next_bridge_id: Optional[int] = None
                safety_triggered_in_inner = False
                while tokens_left > 0:
                    if last_logits is None:
                        raise RuntimeError("Causal generation loop entered without initialized logits.")
                    next_tok = int(np.argmax(last_logits))

                    if (
                        routing_mode == GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY
                        and next_tok == self.backend.boundary_token_id
                        and boundary_handoff_fn is not None
                    ):
                        cand_q = boundary_handoff_fn(cur_query, seg_emitted + [next_tok])
                        if (
                            self.rcu_pool.active_epoch != guard.epoch
                            and self.serve_state_sha256() != start_serve_sha
                        ):
                            epoch_mutated_mid_turn = True
                            break
                        if cand_q is not None:
                            cand_str = str(cand_q)
                            # Immediate fail-closed SAFETY check on BOTH candidate handoff query
                            # (even on the last token/hop!) AND emitted boundary context
                            # (blocks safety-laundering via boundary_handoff_fn).
                            if has_safety_slots:
                                emitted_so_far_txt = self.backend.detokenize(all_emitted + [next_tok])
                                for probe_q in (
                                    cand_str,
                                    emitted_so_far_txt,
                                    f"{cur_query} {emitted_so_far_txt}".strip(),
                                ):
                                    p_dec = self._route_on_frozen_base(
                                        probe_q,
                                        max_content=max_content,
                                        max_domain=max_domain,
                                        max_format=max_format,
                                        max_style=max_style,
                                        max_tool=max_tool,
                                        max_total_skills=max_total_skills,
                                    )
                                    if p_dec.safety_vetoed:
                                        _apply_atomic_safety_veto(probe_q, p_dec, (), None)
                                        safety_triggered_in_inner = True
                                        break
                                if safety_triggered_in_inner:
                                    break
                            next_handoff_query = cand_str
                            # Defer forwarding boundary token `||` to Hop `hop_idx + 1` whenever a
                            # non-cycling handoff hop with remaining tokens will execute, so Hop+1's
                            # active skills compute BOTH `||`'s KV state and the next-token logits!
                            if (
                                tokens_left > 1
                                and hops_left > 1
                                and cand_str not in visited
                                and cand_str != cur_query
                            ):
                                tokens_left -= 1
                                next_bridge_id = next_tok
                                break

                    seg_emitted.append(next_tok)
                    all_emitted.append(next_tok)
                    tokens_left -= 1

                    tok_arr = np.asarray([[next_tok]], dtype=np.int64)
                    logits, _, past_layers = self.backend.forward_causal_step(
                        tok_arr,
                        past_layers,
                        int(cur_tokens.shape[1]),
                        l_star=self.effective_l_star,
                        sidecars=self.sidecars,
                        selected_skill_ids=active_non_safety,
                        quantum_bits=self.lora_config.lora_quantum_bits,
                    )
                    cur_tokens = np.concatenate([cur_tokens, tok_arr], axis=1)
                    last_logits = logits[0, -1]

                    if next_handoff_query is not None:
                        break

                if epoch_mutated_mid_turn or safety_triggered_in_inner:
                    break

                cur_segments.append(
                    KVSegmentProvenance.from_gate_decision(
                        start_pos=seg_start,
                        end_pos=int(cur_tokens.shape[1]),
                        entry_query_text=cur_query,
                        decision=dec,
                        visited_before=visited,
                        prompt_token_ids=seg_prompt_ids,
                        emitted_token_ids=seg_emitted,
                        requested_max_new_tokens=requested_max_new_tokens,
                        routing_mode=routing_mode.value,
                        hop_index=hop_idx,
                        hop_fuel=turn_hop_fuel,
                        lane_caps=lane_caps,
                        bridge_token_id=seg_bridge_id,
                    )
                )

                if next_handoff_query is None:
                    stopped_reason = "COMPLETED"
                    break

                visited.append(cur_query)
                cur_query = next_handoff_query
                bridge_id = next_bridge_id
                hop_idx += 1
                hops_left -= 1
                if hops_left == 0 and tokens_left > 0:
                    stopped_reason = "HOP_FUEL_EXHAUSTED"

            # Post-turn emitted-text SAFETY check when safety skills are active
            if (
                not epoch_mutated_mid_turn
                and stopped_reason != "SAFETY_VETO"
                and has_safety_slots
                and all_emitted
            ):
                emitted_full_txt = self.backend.detokenize(all_emitted)
                e_dec = self._route_on_frozen_base(
                    emitted_full_txt,
                    max_content=max_content,
                    max_domain=max_domain,
                    max_format=max_format,
                    max_style=max_style,
                    max_tool=max_tool,
                    max_total_skills=max_total_skills,
                )
                if e_dec.safety_vetoed:
                    _apply_atomic_safety_veto(emitted_full_txt, e_dec, (), None)

            # Anti-resurrection / RCU consistency guard: NEVER commit KV computed under a
            # stale epoch or referencing any tombstoned/excised skill!
            turn_segs = cur_segments[turn_seg_start_idx:]
            has_excised_ancestor = any(
                (anc in self.ledger.cstar.tombstoned_skills)
                or (anc not in self.sidecars and anc not in self.router.active_slots)
                for seg in turn_segs
                for anc in seg.ancestors
            )
            if (
                epoch_mutated_mid_turn
                or has_excised_ancestor
                or (
                    self.rcu_pool.active_epoch != guard.epoch
                    and self.serve_state_sha256() != start_serve_sha
                )
            ):
                need_retry_on_live_epoch = True
            else:
                updated_cache = ForkKVCache(
                    layers=past_layers if past_layers is not None else [],
                    token_ids=cur_tokens,
                    segments=tuple(cur_segments),
                )
                if session_id is not None:
                    self.sessions[session_id] = updated_cache
                    if record_turn_spec and len(cur_segments) > turn_seg_start_idx:
                        self._session_turn_specs.setdefault(session_id, []).append(
                            {
                                "seg_start_idx": turn_seg_start_idx,
                                "seg_end_idx": len(cur_segments),
                                "prompt": str(turn_prompt),
                                "max_new_tokens": int(requested_max_new_tokens),
                                "routing_mode": routing_mode,
                                "hop_fuel": int(turn_hop_fuel),
                                "boundary_handoff_fn": boundary_handoff_fn,
                                "max_content": int(max_content),
                                "max_domain": int(max_domain),
                                "max_format": int(max_format),
                                "max_style": int(max_style),
                                "max_tool": int(max_tool),
                                "max_total_skills": int(max_total_skills),
                            }
                        )

                text_out = (
                    "[SAFETY_VETO]"
                    if stopped_reason == "SAFETY_VETO"
                    else self.backend.detokenize(all_emitted)
                )
                return {
                    "text": text_out,
                    "emitted_token_ids": tuple(all_emitted),
                    "stopped_reason": stopped_reason,
                    "rcu_epoch": guard.epoch,
                    "kv_sha256": updated_cache.sha256(),
                    "kv_provenance_sha256": updated_cache.full_provenance_sha256(),
                    "last_logits": last_logits.copy() if last_logits is not None else None,
                    "segments": tuple(cur_segments),
                }
        finally:
            self.rcu_pool.release_reader(guard)

        if need_retry_on_live_epoch:
            if _epoch_retry >= 4:
                raise RuntimeError(
                    "REJECT_CONCURRENT_EPOCH_MUTATION: serving epoch mutated repeatedly during turn; "
                    "refusing to commit stale or excised skill KV state."
                )
            if hop_index_start == 0:
                return self._execute_turn_hops(
                    session_id=session_id,
                    entry_query=turn_prompt,
                    pending_prompt_ids=self.backend.tokenize(turn_prompt),
                    pending_bridge_id=None,
                    initial_visited=(),
                    rem_tokens=requested_max_new_tokens,
                    rem_hops=turn_hop_fuel,
                    hop_index_start=0,
                    requested_max_new_tokens=requested_max_new_tokens,
                    turn_hop_fuel=turn_hop_fuel,
                    routing_mode=routing_mode,
                    boundary_handoff_fn=boundary_handoff_fn,
                    max_content=max_content,
                    max_domain=max_domain,
                    max_format=max_format,
                    max_style=max_style,
                    max_tool=max_tool,
                    max_total_skills=max_total_skills,
                    record_turn_spec=record_turn_spec,
                    turn_prompt=turn_prompt,
                    _epoch_retry=_epoch_retry + 1,
                )
            raise RuntimeError(
                "REJECT_CONCURRENT_EPOCH_MUTATION: serving epoch mutated during mid-turn resume."
            )
        raise RuntimeError("Unreachable state in OursGContinualEngine._execute_turn_hops.")

    def generate_turn(
        self,
        prompt: str,
        *,
        session_id: Optional[str] = None,
        max_new_tokens: int = 6,
        routing_mode: GenerativeRoutingMode = GenerativeRoutingMode.PREFIX_LOCKED,
        hop_fuel: int = 4,
        boundary_handoff_fn: Optional[Callable[[str, Sequence[int]], Optional[str]]] = None,
        max_content: int = 4,
        max_domain: int = 4,
        max_format: int = 2,
        max_style: int = 2,
        max_tool: int = 2,
        max_total_skills: int = 8,
    ) -> Dict[str, Any]:
        """Generate multi-token response under `PREFIX_LOCKED` or `VERIFIED_KLEISLI_BOUNDARY`
        with 6-lane causal `ForkKVCache` provenance tracking (`KVSegmentProvenance`).
        """
        return self._execute_turn_hops(
            session_id=session_id,
            entry_query=str(prompt),
            pending_prompt_ids=self.backend.tokenize(prompt),
            pending_bridge_id=None,
            initial_visited=(),
            rem_tokens=int(max_new_tokens),
            rem_hops=max(1, int(hop_fuel)),
            hop_index_start=0,
            requested_max_new_tokens=int(max_new_tokens),
            turn_hop_fuel=int(hop_fuel),
            routing_mode=routing_mode,
            boundary_handoff_fn=boundary_handoff_fn,
            max_content=max_content,
            max_domain=max_domain,
            max_format=max_format,
            max_style=max_style,
            max_tool=max_tool,
            max_total_skills=max_total_skills,
            record_turn_spec=True,
            turn_prompt=str(prompt),
        )

    def unlearn_skill(self, skill_id: str) -> Dict[str, Any]:
        """Exact `Hot == Cold` 28-layer unlearning + sticky C* tombstone + 6-lane `ForkKVCache` replay."""
        if not self.rcu_pool.can_stage():
            raise RuntimeError(
                f"RCU restage obstruction: all {self.rcu_pool.n_slots} slots are ACTIVE or pinned RETIRED!"
            )
        was_active = skill_id in self.sidecars
        ev = self.ledger.excise_skill(skill_id)
        self.router.hot_excise(skill_id, update_cstar=False)
        self.sidecars.pop(skill_id, None)
        self._enrollment_specs.pop(skill_id, None)

        replay_stats = self._reconcile_all_sessions_fork_kv(skill_id)
        epoch = self.rcu_pool.stage_and_commit(self.serve_state_sha256())
        return {
            "skill_id": skill_id,
            "was_active": was_active,
            "tombstoned": skill_id in self.ledger.cstar.tombstoned_skills,
            "rcu_epoch": epoch,
            "ledger_entry_hash": ev.entry_hash,
            "serve_state_sha256": self.serve_state_sha256(),
            "kv_replay_stats": replay_stats,
        }

    def _reconcile_all_sessions_fork_kv(self, excised_skill_id: str) -> Dict[str, int]:
        """Causal 6-lane `ForkKVCache` Selective Replay (`fork_kv_selective_replay_hot_eq_cold`)."""
        _ = excised_skill_id
        sessions_untouched = 0
        sessions_replayed = 0
        prefix_tokens_reused = 0
        suffix_tokens_recomputed = 0

        for sid_sess, cache in list(self.sessions.items()):
            first_changed_idx: Optional[int] = None
            for idx_seg, seg in enumerate(cache.segments):
                caps_kwargs = dict(seg.lane_caps) if seg.lane_caps else {}
                new_dec = self._route_on_frozen_base(seg.entry_query_text, **caps_kwargs)
                new_prov = KVSegmentProvenance.from_gate_decision(
                    start_pos=seg.start_pos,
                    end_pos=seg.end_pos,
                    entry_query_text=seg.entry_query_text,
                    decision=new_dec,
                )
                if (
                    new_prov.ancestors != seg.ancestors
                    or new_prov.active_non_safety != seg.active_non_safety
                    or new_prov.safety_vetoed != seg.safety_vetoed
                ):
                    first_changed_idx = idx_seg
                    break

            if first_changed_idx is None:
                sessions_untouched += 1
                prefix_tokens_reused += cache.seq_len
                continue

            old_turn_specs = list(self._session_turn_specs.get(sid_sess, []))
            owning_turn_idx = next(
                (
                    t_i
                    for t_i, ts in enumerate(old_turn_specs)
                    if ts["seg_start_idx"] <= first_changed_idx < ts["seg_end_idx"]
                ),
                None,
            )

            if owning_turn_idx is not None:
                t_spec = old_turn_specs[owning_turn_idx]
                changed_seg = cache.segments[first_changed_idx]
                can_resume_mid_turn = (
                    first_changed_idx > t_spec["seg_start_idx"]
                    and changed_seg.bridge_token_id is not None
                )
                if can_resume_mid_turn:
                    clean_prefix = cache.fork_at_segment(first_changed_idx)
                    prefix_tokens_reused += clean_prefix.seq_len
                    self.sessions[sid_sess] = clean_prefix
                    self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])

                    emitted_before = sum(
                        len(s.emitted_token_ids)
                        for s in cache.segments[t_spec["seg_start_idx"] : first_changed_idx]
                    )
                    rem_toks = max(0, int(t_spec["max_new_tokens"]) - emitted_before - 1)
                    rem_hops = max(1, int(t_spec["hop_fuel"]) - int(changed_seg.hop_index))
                    before_len = clean_prefix.seq_len
                    res_mid = self._execute_turn_hops(
                        session_id=sid_sess,
                        entry_query=changed_seg.entry_query_text,
                        pending_prompt_ids=(),
                        pending_bridge_id=changed_seg.bridge_token_id,
                        initial_visited=changed_seg.visited_before,
                        rem_tokens=rem_toks,
                        rem_hops=rem_hops,
                        hop_index_start=int(changed_seg.hop_index),
                        requested_max_new_tokens=int(t_spec["max_new_tokens"]),
                        turn_hop_fuel=int(t_spec["hop_fuel"]),
                        routing_mode=t_spec["routing_mode"],
                        boundary_handoff_fn=t_spec["boundary_handoff_fn"],
                        max_content=t_spec["max_content"],
                        max_domain=t_spec["max_domain"],
                        max_format=t_spec["max_format"],
                        max_style=t_spec["max_style"],
                        max_tool=t_spec["max_tool"],
                        max_total_skills=t_spec["max_total_skills"],
                        record_turn_spec=False,
                        turn_prompt=t_spec["prompt"],
                    )
                    if res_mid["stopped_reason"] == "SAFETY_VETO":
                        # Atomic full-turn rollback so Hot == Cold when a mid-turn hop vetoes
                        fork_seg_idx = int(t_spec["seg_start_idx"])
                        clean_turn_prefix = cache.fork_at_segment(fork_seg_idx)
                        self.sessions[sid_sess] = clean_turn_prefix
                        self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])
                        replay_turns = old_turn_specs[owning_turn_idx:]
                    else:
                        resumed_spec = dict(t_spec)
                        resumed_spec["seg_end_idx"] = len(self.sessions[sid_sess].segments)
                        self._session_turn_specs[sid_sess].append(resumed_spec)
                        suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)
                        replay_turns = old_turn_specs[owning_turn_idx + 1 :]
                else:
                    fork_seg_idx = int(t_spec["seg_start_idx"])
                    clean_prefix = cache.fork_at_segment(fork_seg_idx)
                    prefix_tokens_reused += clean_prefix.seq_len
                    self.sessions[sid_sess] = clean_prefix
                    self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])
                    replay_turns = old_turn_specs[owning_turn_idx:]

                for r_spec in replay_turns:
                    before_len = self.sessions[sid_sess].seq_len
                    self.generate_turn(
                        r_spec["prompt"],
                        session_id=sid_sess,
                        max_new_tokens=r_spec["max_new_tokens"],
                        routing_mode=r_spec["routing_mode"],
                        hop_fuel=r_spec["hop_fuel"],
                        boundary_handoff_fn=r_spec["boundary_handoff_fn"],
                        max_content=r_spec["max_content"],
                        max_domain=r_spec["max_domain"],
                        max_format=r_spec["max_format"],
                        max_style=r_spec["max_style"],
                        max_tool=r_spec["max_tool"],
                        max_total_skills=r_spec["max_total_skills"],
                    )
                    suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)
            else:
                # Fallback for manually-injected sessions without recorded turn specs
                clean_prefix = cache.fork_at_segment(first_changed_idx)
                prefix_tokens_reused += clean_prefix.seq_len
                old_tail_segments = cache.segments[first_changed_idx:]
                self.sessions[sid_sess] = clean_prefix
                self._session_turn_specs.pop(sid_sess, None)

                for tail_seg in old_tail_segments:
                    if tail_seg.hop_index > 0 or (not tail_seg.prompt_token_ids and not tail_seg.safety_vetoed):
                        continue
                    prompt_txt = tail_seg.entry_query_text
                    bud = (
                        int(tail_seg.requested_max_new_tokens)
                        if tail_seg.requested_max_new_tokens is not None
                        else max(1, len(tail_seg.emitted_token_ids))
                    )
                    caps_kwargs = dict(tail_seg.lane_caps) if tail_seg.lane_caps else {}
                    before_len = self.sessions[sid_sess].seq_len
                    self.generate_turn(
                        prompt_txt,
                        session_id=sid_sess,
                        max_new_tokens=bud,
                        **caps_kwargs,
                    )
                    suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)

            sessions_replayed += 1

        return {
            "sessions_untouched": sessions_untouched,
            "sessions_replayed": sessions_replayed,
            "prefix_tokens_reused": prefix_tokens_reused,
            "suffix_tokens_recomputed": suffix_tokens_recomputed,
        }


def positive_control_seqlora_and_stale_kv(
    backend: PinnedCausalTransformerBackend,
    task_a_pairs: Sequence[Tuple[str, str]],
    task_b_pairs: Sequence[Tuple[str, str]],
) -> Dict[str, Any]:
    """Preregistered Adversarial Positive Control (`K-G` Positive Control):
      1. Un-gated shared `SeqLoRA` adapter overwritten sequentially by Task A then Task B ->
         suffers backward forgetting (`BWT < 0`) AND `Hot != Cold` negation failure.
      2. Un-cleared stale `ForkKVCache` after excising Task A ->
         retains contaminated KV bytes (`stale_kv_sha != cold_kv_sha` & `max_abs_logit_diff > 0`).
    """
    cfg = GenerativeLoRAConfig(
        l_star=2,
        target_modules=("q_proj", "v_proj", "o_proj"),
        rank=3,
        alpha=12.0,
        max_p4_spectral_norm=1.25,
        kl_on_route_weight=0.05,
        kl_class_w_weight=0.55,
        max_class_w_kl_drift_nats=0.85,
        max_iter=45,
    )
    sc_a = fit_deep_generative_lora_numpy(
        "task_a", backend, task_a_pairs, task_a_pairs, DEFAULT_CLASS_W_ANCHORS, config=cfg
    )
    sc_b = fit_deep_generative_lora_numpy(
        "task_b", backend, task_b_pairs, task_b_pairs, DEFAULT_CLASS_W_ANCHORS, config=cfg
    )

    def _eval_ungated(sc_active: ExactQuantized28LayerLoRASidecar, pairs: Sequence[Tuple[str, str]]) -> float:
        hits = 0
        for prm, tgt in pairs:
            p_ids = backend.tokenize(prm)
            y_ids = backend.tokenize(tgt)
            cur = np.asarray([p_ids], dtype=np.int64)
            past = None
            logits, _, past = backend.forward_causal_step(
                cur, past, 0, l_star=sc_active.l_star, sidecars={"shared": sc_active}, selected_skill_ids=("shared",)
            )
            emitted = []
            last_z = logits[0, -1]
            for _ in range(len(y_ids)):
                nt = int(np.argmax(last_z))
                emitted.append(nt)
                t_arr = np.asarray([[nt]], dtype=np.int64)
                logits, _, past = backend.forward_causal_step(
                    t_arr, past, int(cur.shape[1]),
                    l_star=sc_active.l_star, sidecars={"shared": sc_active}, selected_skill_ids=("shared",),
                )
                cur = np.concatenate([cur, t_arr], axis=1)
                last_z = logits[0, -1]
            if emitted == y_ids:
                hits += 1
        return hits / float(max(len(pairs), 1))

    acc_a_after_a = _eval_ungated(sc_a, task_a_pairs)
    acc_a_after_b = _eval_ungated(sc_b, task_a_pairs)
    seqlora_bwt = acc_a_after_b - acc_a_after_a

    p0 = np.asarray([backend.tokenize(task_a_pairs[0][0])], dtype=np.int64)
    p1 = np.asarray([backend.tokenize(task_b_pairs[0][0])], dtype=np.int64)
    _, _, kv_turn0_dirty = backend.forward_causal_step(
        p0, None, 0, l_star=sc_a.l_star, sidecars={"task_a": sc_a}, selected_skill_ids=("task_a",)
    )
    stale_logits, _, kv_stale = backend.forward_causal_step(
        p1, kv_turn0_dirty, int(p0.shape[1]), l_star=sc_a.l_star, sidecars={}, selected_skill_ids=()
    )
    full_clean = np.concatenate([p0, p1], axis=1)
    cold_logits, _, kv_cold = backend.forward_causal_step(
        full_clean, None, 0, l_star=sc_a.l_star, sidecars={}, selected_skill_ids=()
    )
    stale_diff = float(
        np.max(np.abs(stale_logits[0, -1].astype(np.float64) - cold_logits[0, -1].astype(np.float64)))
    )
    stale_kv_sha = ForkKVCache(layers=kv_stale, token_ids=full_clean).full_provenance_sha256()
    cold_kv_sha = ForkKVCache(layers=kv_cold, token_ids=full_clean).full_provenance_sha256()

    return {
        "acc_a_after_a": acc_a_after_a,
        "acc_a_after_b_seqlora": acc_a_after_b,
        "seqlora_bwt": seqlora_bwt,
        "stale_kv_sha_mismatch": stale_kv_sha != cold_kv_sha,
        "stale_kv_max_abs_logit_diff": stale_diff,
    }


class HuggingFaceGatedLoRAManager:
    """Lazy-PyTorch `Ours-G v1` Deep 28-Layer Quantized LoRA Hook, Training & ForkKV Manager.

    Features & Cross-Track Safety Invariants:
      1. Single Unified Hook Coordination (Prompt-7 Guard #1):
         Shares `HuggingFaceBackend._active_hook_ctx` (`composition_mode == 'exact_z'`) and clears
         any previously registered `'gesb_z'` hooks on attach, ensuring at most ONE hook family
         ever fires per forward pass and ZERO hooks fire during frozen-BASE `(E, H, H_mid)` routing.
      2. Exact `2^-Q` (`torch.int64`, default `2^-16`) Layerwise LoRA Accumulation:
         Strictly associative and commutative across all `k!` skill permutations (`0` ULP drift)
         followed by ONE single IEEE-754 RNE decode per plastic module (`layer_idx > l_star`).
      3. Per-Step Hard-`p4`-Projected AdamW + Top-32 Sparse Teacher-KL & Class-W Anchor Trainer:
         Learns multi-token generative skills on frozen `Qwen/Qwen2.5-7B-Instruct` without base
         fluency collapse, with deterministic sign-canonicalized own-activation SVD init (`DelSHA == 0`)
         and post-quantization QR-SVD `p4` certification.
      4. Multi-Turn `PREFIX_LOCKED` & `VERIFIED_KLEISLI_BOUNDARY` Serving + 6-Lane `ForkKVCache` Replay:
         Tracks all 6 Track-3 lanes (`SAFETY` + `CONTENT`, `DOMAIN`, `FORMAT`, `STYLE`, `TOOL`) in
         `KVSegmentProvenance.ancestors` (Prompt-7 Guard #3) and selectively truncates/replays
         contaminated KV suffixes on `unlearn_skill`.
    """

    def __init__(
        self,
        *,
        hf_backend: Optional[HuggingFaceBackend] = None,
        model: Optional[Any] = None,
        tokenizer: Optional[Any] = None,
        get_active_hook_ctx: Optional[Callable[[], Optional[Dict[str, Any]]]] = None,
        set_active_hook_ctx: Optional[Callable[[Optional[Dict[str, Any]]], None]] = None,
        config: Optional[GenerativeLoRAConfig] = None,
        cstar: Optional[CStarTwoPhaseSemilattice] = None,
        attach_immediately: bool = True,
    ) -> None:
        try:
            import torch  # type: ignore
        except ImportError as exc:
            raise ImportError(
                "HuggingFaceGatedLoRAManager requires PyTorch. Install optional extras: pip install jubilee-ai[hf]"
            ) from exc

        self._torch = torch
        self.hf_backend = hf_backend
        self.config = config or GenerativeLoRAConfig()
        self.cstar: CStarTwoPhaseSemilattice = cstar if cstar is not None else CStarTwoPhaseSemilattice()
        if hf_backend is not None:
            self.model = hf_backend.model
            self.tokenizer = hf_backend.tokenizer
            self._get_ctx = hf_backend.get_active_hook_ctx
            self._set_ctx = hf_backend.set_active_hook_ctx
            self.num_layers = int(hf_backend.num_layers)
            self.device = hf_backend.device
        else:
            if model is None:
                raise ValueError("Either hf_backend or model must be provided to HuggingFaceGatedLoRAManager.")
            self.model = model
            self.tokenizer = tokenizer
            self._local_ctx_tls = threading.local()
            self._get_ctx = get_active_hook_ctx or (lambda: getattr(self._local_ctx_tls, "ctx", None))
            self._set_ctx = set_active_hook_ctx or self._set_local_ctx
            layers = self._discover_layers()
            self.num_layers = len(layers)
            first_param = next(self.model.parameters(), None)
            self.device = first_param.device if first_param is not None else torch.device("cpu")

        self.sidecars: Dict[str, ExactQuantized28LayerLoRASidecar] = {}
        # Cache of (A_f32, B_scaled_f32, is_zero) keyed by (skill_id, layer_idx, module_name, str(device))
        self._device_tensor_cache: Dict[Tuple[str, int, str, str], Tuple[Any, Any, bool]] = {}
        self._standalone_handles: List[Any] = []
        self.sessions: Dict[str, ForkKVCache] = {}
        self._session_turn_specs: Dict[str, List[Dict[str, Any]]] = {}
        self._default_route_fn: Optional[Callable[[str], MultiLaneGateDecision]] = None
        self._state_epoch: int = 0

        if attach_immediately:
            self.attach_hooks()

    def clear_sessions(self) -> None:
        """Invalidate all cached multi-turn KV sessions and their turn specs."""
        self.sessions.clear()
        self._session_turn_specs.clear()

    def _set_local_ctx(self, ctx: Optional[Dict[str, Any]]) -> None:
        if (
            isinstance(ctx, dict)
            and ctx.get("__gesb_hook_ctx__") is True
            and ctx.get("__exact_z_hook_ctx__") is True
        ):
            raise RuntimeError(
                "Prompt-7 Guard #1 Violation: double-hook context rejected "
                "(cannot activate both 'gesb_z' and 'exact_z' in the same forward pass)."
            )
        self._local_ctx_tls.ctx = ctx

    def _discover_layers(self) -> List[Any]:
        if self.hf_backend is not None:
            return self.hf_backend._resolve_decoder_layers()
        for path in (
            ("model", "layers"),
            ("model", "decoder", "layers"),
            ("transformer", "h"),
            ("gpt_neox", "layers"),
            ("layers",),
        ):
            cur: Any = self.model
            ok = True
            for attr in path:
                cur = getattr(cur, attr, None)
                if cur is None:
                    ok = False
                    break
            if ok and hasattr(cur, "__len__"):
                return list(cur)
        return []

    @staticmethod
    def _linear_in_out_features(mod: Any) -> Tuple[int, int]:
        """Resolve `(in_features, out_features)` for both `nn.Linear` and GPT-2 `Conv1D` (transposed weight)."""
        if hasattr(mod, "in_features") and hasattr(mod, "out_features"):
            return int(mod.in_features), int(mod.out_features)
        if hasattr(mod, "nx") and hasattr(mod, "nf"):
            return int(mod.nx), int(mod.nf)
        if hasattr(mod, "weight") and hasattr(mod.weight, "shape") and len(mod.weight.shape) == 2:
            if type(mod).__name__ == "Conv1D":
                return int(mod.weight.shape[0]), int(mod.weight.shape[1])
            return int(mod.weight.shape[1]), int(mod.weight.shape[0])
        raise TypeError(f"Cannot resolve (in_features, out_features) for projection module {type(mod).__name__}.")

    def _resolve_target_linears_in_layer(self, layer_mod: Any) -> Dict[str, Any]:
        torch = self._torch
        found: Dict[str, Any] = {}
        wanted = set(self.config.target_modules)

        def _is_hookable_proj(mod: Any) -> bool:
            return isinstance(mod, torch.nn.Linear) or type(mod).__name__ == "Conv1D"

        containers = [
            getattr(layer_mod, "self_attn", None),
            getattr(layer_mod, "attn", None),
            getattr(layer_mod, "attention", None),
            getattr(layer_mod, "mlp", None),
            layer_mod,
        ]
        for cont in containers:
            if cont is None:
                continue
            for m_name in self.config.target_modules:
                if m_name in found or m_name not in wanted:
                    continue
                cand = getattr(cont, m_name, None)
                if cand is not None and _is_hookable_proj(cand):
                    found[m_name] = cand
        if len(found) < len(wanted):
            for full_name, submod in layer_mod.named_modules():
                leaf = full_name.split(".")[-1]
                if leaf in wanted and leaf not in found and _is_hookable_proj(submod):
                    found[leaf] = submod
        # Fallback for fused-QKV architectures (Phi-3 `qkv_proj`, GPT-2 `c_attn`, GPT-NeoX `query_key_value`)
        if not found:
            for fused_name in ("qkv_proj", "query_key_value", "c_attn"):
                for cont in containers:
                    if cont is None:
                        continue
                    cand = getattr(cont, fused_name, None)
                    if cand is not None and _is_hookable_proj(cand):
                        found[fused_name] = cand
                        break
                if found:
                    break
        return found

    def _get_cached_module_tensors(
        self,
        skill_id: str,
        layer_idx: int,
        module_name: str,
        device: Any,
    ) -> Optional[Tuple[Any, Any, bool]]:
        sc = self.sidecars.get(skill_id)
        if sc is None or layer_idx <= sc.l_star:
            return None
        mod = sc.modules.get((layer_idx, module_name))
        if mod is None:
            return None
        dev_key = str(device)
        cache_key = (skill_id, layer_idx, module_name, dev_key)
        cached = self._device_tensor_cache.get(cache_key)
        if cached is not None:
            return cached
        torch = self._torch
        if not np.any(mod.B_dyadic.q_int8):
            entry = (None, None, True)
        else:
            A32, B32 = mod.dequantized_factors_fp32()
            A_t = torch.as_tensor(A32, dtype=torch.float32, device=device)
            B_scaled_t = torch.as_tensor(B32 * np.float32(mod.scaling), dtype=torch.float32, device=device)
            entry = (A_t, B_scaled_t, False)
        self._device_tensor_cache[cache_key] = entry
        return entry

    def _make_linear_hook(self, layer_idx: int, module_name: str) -> Callable[[Any, Any, Any], Any]:
        torch = self._torch
        F = torch.nn.functional

        def _exact_z_linear_hook(_mod: Any, inputs: Any, output: Any) -> Any:
            ctx = self._get_ctx()
            if ctx is None or not isinstance(ctx, dict):
                return output
            mode = ctx.get("composition_mode")
            if mode not in ("exact_z", "exact_z_train"):
                # Prompt-7 Guard #1: strictly yield when context belongs to Track 3 `'gesb_z'`
                return output
            if ctx.get("safety_vetoed", False):
                return output
            active_l_star = max(int(ctx.get("l_star", self.config.l_star)), int(self.config.l_star))
            if layer_idx <= active_l_star:
                return output
            if not isinstance(inputs, tuple) or len(inputs) == 0 or not hasattr(inputs[0], "device"):
                return output

            x_in = inputs[0]
            is_tuple = isinstance(output, tuple)
            if is_tuple and len(output) == 0:
                return output
            h_out = output[0] if is_tuple else output
            if not hasattr(h_out, "dtype"):
                return output

            # Differentiable single-skill training hook (active ONLY inside `fit_skill`)
            if mode == "exact_z_train":
                cap_store = ctx.get("capture_activations")
                if isinstance(cap_store, dict) and (layer_idx, module_name) not in cap_store:
                    cap_store[(layer_idx, module_name)] = x_in.detach().to(torch.float64).cpu().numpy()
                train_params = ctx.get("train_params", {})
                pair = train_params.get((layer_idx, module_name))
                if pair is None:
                    return output
                A_p, B_p, sc_val = pair
                delta_tr = F.linear(F.linear(x_in.to(torch.float32), A_p), B_p) * float(sc_val)
                h_new = h_out + delta_tr.to(dtype=h_out.dtype)
                return (h_new,) + output[1:] if is_tuple else h_new

            # Exact `2^-Q` `torch.int64` Abelian multi-skill composition before single RNE decode
            eval_sc: Optional[ExactQuantized28LayerLoRASidecar] = ctx.get("eval_sidecar")
            if eval_sc is not None:
                if layer_idx <= eval_sc.l_star:
                    return output
                mod = eval_sc.modules.get((layer_idx, module_name))
                if mod is None or not np.any(mod.B_dyadic.q_int8):
                    return output
                if (
                    not bool(torch.isfinite(x_in).all().item())
                    or not bool(torch.isfinite(h_out).all().item())
                ):
                    raise ValueError("REJECT_ABSTAIN: Non-finite tensor in exact_z LoRA linear hook.")
                q_bits = int(ctx.get("quantum_bits", self.config.lora_quantum_bits))
                scale_q = float(1 << q_bits)
                max_safe_f64 = float((1 << 62) - 1)
                A32, B32 = mod.dequantized_factors_fp32()
                A_t = torch.as_tensor(A32, dtype=torch.float32, device=x_in.device)
                B_scaled_t = torch.as_tensor(B32 * np.float32(mod.scaling), dtype=torch.float32, device=x_in.device)
                delta_f32 = F.linear(F.linear(x_in.to(torch.float32), A_t), B_scaled_t)
                scaled_f64 = delta_f32.to(torch.float64) * scale_q
                if int(scaled_f64.numel()) > 0:
                    if not bool(torch.isfinite(scaled_f64).all().item()):
                        raise ValueError("REJECT_ABSTAIN: Non-finite LoRA delta in exact_z linear hook.")
                    if float(scaled_f64.abs().max().item()) > max_safe_f64:
                        raise ValueError("REJECT_ABSTAIN: LoRA delta exceeds safe int64 range in exact_z hook.")
                dz_i64 = torch.round(scaled_f64).to(torch.int64)
                delta_decoded = (dz_i64.to(torch.float64) / scale_q).to(dtype=h_out.dtype)
                h_new = h_out + delta_decoded
                return (h_new,) + output[1:] if is_tuple else h_new

            raw_selected_ids: Sequence[str] = ctx.get("selected_skill_ids", ())
            if not raw_selected_ids:
                return output
            # Deduplicate selected_skill_ids so duplicate entries cannot double-apply a skill!
            selected_ids = tuple(dict.fromkeys(str(s) for s in raw_selected_ids))
            if (
                not bool(torch.isfinite(x_in).all().item())
                or not bool(torch.isfinite(h_out).all().item())
            ):
                raise ValueError("REJECT_ABSTAIN: Non-finite tensor in exact_z LoRA linear hook.")
            q_bits = int(ctx.get("quantum_bits", self.config.lora_quantum_bits))
            scale_q = float(1 << q_bits)
            max_safe_f64 = float((1 << 62) - 1)
            x32 = x_in.to(torch.float32)

            acc_z: Optional[Any] = None
            for sid in selected_ids:
                entry = self._get_cached_module_tensors(sid, layer_idx, module_name, x_in.device)
                if entry is None or entry[2]:
                    continue
                A_t, B_scaled_t, _ = entry
                delta_f32 = F.linear(F.linear(x32, A_t), B_scaled_t)
                scaled_f64 = delta_f32.to(torch.float64) * scale_q
                if int(scaled_f64.numel()) > 0:
                    if not bool(torch.isfinite(scaled_f64).all().item()):
                        raise ValueError("REJECT_ABSTAIN: Non-finite LoRA delta in exact_z linear hook.")
                    if float(scaled_f64.abs().max().item()) > max_safe_f64:
                        raise ValueError("REJECT_ABSTAIN: LoRA delta exceeds safe int64 range in exact_z hook.")
                dz_i64 = torch.round(scaled_f64).to(torch.int64)
                if acc_z is None:
                    acc_z = dz_i64
                else:
                    if int(dz_i64.numel()) > 0:
                        bound_f64 = float(
                            (acc_z.to(torch.float64).abs() + dz_i64.to(torch.float64).abs()).max().item()
                        )
                        if bound_f64 > max_safe_f64:
                            raise ValueError("REJECT_ABSTAIN: exact_z int64 sum overflow.")
                    acc_z = acc_z + dz_i64

            if acc_z is None:
                return output
            delta_decoded = (acc_z.to(torch.float64) / scale_q).to(dtype=h_out.dtype)
            h_new = h_out + delta_decoded
            return (h_new,) + output[1:] if is_tuple else h_new

        return _exact_z_linear_hook

    def install_hooks_into_handles(self, handle_list: List[Any]) -> int:
        """Install forward hooks onto plastic layers `> l_star` into `handle_list`."""
        layers = self._discover_layers()
        count = 0
        for l_idx, layer_mod in enumerate(layers):
            if l_idx <= self.config.l_star:
                continue
            target_map = self._resolve_target_linears_in_layer(layer_mod)
            for m_name, lin_mod in target_map.items():
                handle_list.append(lin_mod.register_forward_hook(self._make_linear_hook(l_idx, m_name)))
                count += 1
        return count

    def attach_hooks(self) -> int:
        """Attach unified `'exact_z'` forward hooks (clearing any `'gesb_z'` hooks on `hf_backend`)."""
        if self.hf_backend is not None:
            return self.hf_backend.attach_exact_quantized_lora_manager(self)
        self.detach_hooks()
        return self.install_hooks_into_handles(self._standalone_handles)

    def detach_hooks(self) -> None:
        if self.hf_backend is not None and (
            self.hf_backend._attached_hook_mode == "exact_z"
            or (self.hf_backend._attached_hook_mode is None and bool(self.hf_backend._hook_handles))
        ):
            self.hf_backend.clear_deep_hooks()
        for h in self._standalone_handles:
            h.remove()
        self._standalone_handles.clear()

    def enroll_sidecar(
        self,
        sidecar: ExactQuantized28LayerLoRASidecar,
        *,
        invalidate_sessions: bool = True,
        check_cstar: bool = True,
        role_key: Optional[str] = None,
    ) -> bool:
        if check_cstar:
            admitted, _ = self.cstar.enroll(sidecar.skill_id, role_key=role_key)
            if not admitted:
                return False
        else:
            allowed, _ = self.cstar.check_sticky_guard(sidecar.skill_id, role_key=role_key)
            if not allowed:
                return False
        self.sidecars[sidecar.skill_id] = sidecar
        self._state_epoch += 1
        # Evict any stale cache entries for `skill_id`
        stale_keys = [k for k in self._device_tensor_cache if k[0] == sidecar.skill_id]
        for k in stale_keys:
            self._device_tensor_cache.pop(k, None)
        if invalidate_sessions:
            self.clear_sessions()
        return True

    def hot_excise(
        self,
        skill_id: str,
        *,
        route_fn: Optional[Callable[[str], MultiLaneGateDecision]] = None,
        reconcile_sessions: bool = True,
        update_cstar: bool = True,
    ) -> bool:
        if update_cstar:
            self.cstar.excise(skill_id)
        removed = self.sidecars.pop(skill_id, None)
        if removed is not None:
            self._state_epoch += 1
        stale_keys = [k for k in self._device_tensor_cache if k[0] == skill_id]
        for k in stale_keys:
            self._device_tensor_cache.pop(k, None)
        if reconcile_sessions and self.sessions:
            eff_route_fn = route_fn or self._default_route_fn
            if eff_route_fn is not None:
                self.reconcile_sessions_on_unlearn(skill_id, route_fn=eff_route_fn)
            else:
                # Fail-closed truncation if no route_fn is registered yet
                for sid_sess, cache in list(self.sessions.items()):
                    seg_idx = cache.earliest_contaminated_segment(skill_id)
                    if seg_idx is not None:
                        self.sessions[sid_sess] = cache.fork_at_segment(seg_idx)
                        specs = self._session_turn_specs.get(sid_sess, [])
                        self._session_turn_specs[sid_sess] = [
                            ts for ts in specs if ts["seg_end_idx"] <= seg_idx
                        ]
        return removed is not None

    def fit_skill(
        self,
        skill_id: str,
        train_pairs: Sequence[Tuple[str, str]],
        val_pairs: Optional[Sequence[Tuple[str, str]]] = None,
        class_w_prompts: Sequence[str] = DEFAULT_CLASS_W_PROMPTS[:8],
        *,
        config: Optional[GenerativeLoRAConfig] = None,
    ) -> ExactQuantized28LayerLoRASidecar:
        """Pure-adapter PyTorch generative LoRA trainer with Top-32 Sparse Teacher-KL,
        Class-W KL fluency anchor, own-activation SVD initialization (`DelSHA == 0`),
        per-step hard `p4` QR-SVD spectral projection, and post-quantization `p4` certification.
        """
        torch = self._torch
        F = torch.nn.functional
        cfg = config or self.config
        if self.tokenizer is None:
            raise ValueError("HuggingFaceGatedLoRAManager.fit_skill requires a tokenizer.")

        # Enforce trunk-freeze monotonicity: never weaken self.config.l_star in fit_skill!
        if int(cfg.l_star) < int(self.config.l_star):
            raise ValueError(
                f"Trunk-freeze monotonicity violation: cannot weaken l_star from "
                f"{self.config.l_star} to {cfg.l_star} in fit_skill."
            )
        prev_config = self.config
        reattached_for_fit = False

        va_list = list(val_pairs) if val_pairs is not None else list(train_pairs)
        l_star = max(-1, int(cfg.l_star))
        rank = int(cfg.rank)
        alpha = float(cfg.alpha)
        scaling = alpha / float(rank)
        top_k = max(2, int(cfg.top_k_teacher_kl))

        for p in self.model.parameters():
            p.requires_grad_(False)
        self.model.eval()

        def _encode_pair_list(pairs: Sequence[Tuple[str, str]]) -> List[Tuple[Any, int]]:
            out_items: List[Tuple[Any, int]] = []
            for prm, tgt in pairs:
                p_ids = list(self.tokenizer.encode(str(prm), add_special_tokens=False))
                y_ids = list(self.tokenizer.encode(str(tgt), add_special_tokens=False))
                if not p_ids:
                    p_ids = [0]
                if not y_ids:
                    y_ids = [0]
                t_full = torch.tensor([p_ids + y_ids], dtype=torch.long, device=self.device)
                out_items.append((t_full, len(p_ids)))
            return out_items

        tr_seqs = _encode_pair_list(train_pairs)
        va_seqs = _encode_pair_list(va_list)
        cw_seqs = [
            torch.tensor(
                [list(self.tokenizer.encode(str(p), add_special_tokens=False)) or [0]],
                dtype=torch.long,
                device=self.device,
            )
            for p in list(class_w_prompts)[:4]
        ]

        # Step 1: Precompute untouched frozen-BASE Top-K Teacher-KL distributions & own-skill SVD inputs!
        prev_ctx = self._get_ctx()
        self._set_ctx(None)
        tr_teacher: List[Tuple[Any, Any, Any]] = []
        cw_teacher: List[Tuple[Any, Any, Any]] = []
        act_accum: Dict[Tuple[int, str], List[np.ndarray]] = {}
        try:
            # Re-attach hooks ONLY after input encoding succeeds; rollback on any failure!
            if set(cfg.target_modules) - set(self.config.target_modules):
                from dataclasses import replace as _dc_replace

                merged_mods = tuple(dict.fromkeys((*self.config.target_modules, *cfg.target_modules)))
                self.config = _dc_replace(self.config, target_modules=merged_mods)
                self.attach_hooks()
                reattached_for_fit = True
            with torch.no_grad():
                for full_ids, r_start in tr_seqs:
                    cap_dict: Dict[Tuple[int, str], np.ndarray] = {}
                    self._set_ctx(
                        {
                            "composition_mode": "exact_z_train",
                            "l_star": l_star,
                            "capture_activations": cap_dict,
                            "train_params": {},
                        }
                    )
                    out0 = self.model(input_ids=full_ids, use_cache=False)
                    self._set_ctx(None)
                    z0 = out0.logits[:, r_start - 1 : full_ids.shape[1] - 1, :].to(torch.float32)
                    p0 = F.softmax(z0, dim=-1)
                    k_eff = min(top_k, int(p0.shape[-1]))
                    top_p, top_i = torch.topk(p0, k=k_eff, dim=-1)
                    rem_p = (1.0 - top_p.sum(dim=-1, keepdim=True)).clamp(min=0.0)
                    tr_teacher.append((top_i.detach(), top_p.detach(), rem_p.detach()))
                    for key_lm, arr in cap_dict.items():
                        resp_slice = arr[0, max(0, r_start - 1) : max(1, full_ids.shape[1] - 1), :]
                        act_accum.setdefault(key_lm, []).append(resp_slice)

                for cw_ids in cw_seqs:
                    out_cw = self.model(input_ids=cw_ids, use_cache=False)
                    z_cw = out_cw.logits.to(torch.float32)
                    p_cw = F.softmax(z_cw, dim=-1)
                    k_eff = min(top_k, int(p_cw.shape[-1]))
                    top_p, top_i = torch.topk(p_cw, k=k_eff, dim=-1)
                    rem_p = (1.0 - top_p.sum(dim=-1, keepdim=True)).clamp(min=0.0)
                    cw_teacher.append((top_i.detach(), top_p.detach(), rem_p.detach()))

            # Step 2: Initialize trainable `(A, B)` across plastic layers `l_star+1 .. num_layers-1`
            layers = self._discover_layers()
            train_params: Dict[Tuple[int, str], Tuple[Any, Any, float]] = {}
            init_anchors: Dict[Tuple[int, str], Any] = {}
            opt_tensors: List[Any] = []
            for l_idx in range(l_star + 1, len(layers)):
                t_map = self._resolve_target_linears_in_layer(layers[l_idx])
                for m_name, lin_mod in t_map.items():
                    in_f, out_f = self._linear_in_out_features(lin_mod)
                    acts_list = act_accum.get((l_idx, m_name), [])
                    if acts_list:
                        X_cat = np.concatenate(acts_list, axis=0)
                        A_init_np = _deterministic_sign_canonical_svd_top_r(X_cat, rank)
                    else:
                        A_init_np = _deterministic_sign_canonical_svd_top_r(np.zeros((0, in_f)), rank)
                    A_p = torch.nn.Parameter(
                        torch.tensor(A_init_np, dtype=torch.float32, device=self.device)
                    )
                    B_p = torch.nn.Parameter(
                        torch.zeros((out_f, rank), dtype=torch.float32, device=self.device)
                    )
                    train_params[(l_idx, m_name)] = (A_p, B_p, scaling)
                    init_anchors[(l_idx, m_name)] = A_p.detach().clone()
                    opt_tensors.extend([A_p, B_p])

            def _sparse_topk_kl(logits_slice: Any, teacher_tuple: Tuple[Any, Any, Any]) -> Any:
                top_i, top_p, rem_p = teacher_tuple
                log_q = F.log_softmax(logits_slice.to(torch.float32), dim=-1)
                log_q_top = torch.gather(log_q, dim=-1, index=top_i)
                q_top = log_q_top.exp()
                q_rem = (1.0 - q_top.sum(dim=-1, keepdim=True)).clamp(min=1e-12)
                kl_top = (top_p * ((top_p.clamp(min=1e-12)).log() - log_q_top)).sum(dim=-1)
                kl_rem = (rem_p * ((rem_p.clamp(min=1e-12)).log() - q_rem.log())).squeeze(-1)
                return (kl_top + kl_rem).mean()

            if opt_tensors:
                optimizer = torch.optim.AdamW(opt_tensors, lr=float(cfg.lr), weight_decay=0.0)
                for _step in range(int(cfg.max_iter)):
                    optimizer.zero_grad()
                    self._set_ctx(
                        {
                            "composition_mode": "exact_z_train",
                            "l_star": l_star,
                            "train_params": train_params,
                        }
                    )
                    nll_acc = torch.zeros((), dtype=torch.float32, device=self.device)
                    kl_tr_acc = torch.zeros((), dtype=torch.float32, device=self.device)
                    for (full_ids, r_start), t_tup in zip(tr_seqs, tr_teacher):
                        out_s = self.model(input_ids=full_ids, use_cache=False)
                        pred_z = out_s.logits[:, r_start - 1 : full_ids.shape[1] - 1, :].to(torch.float32)
                        targets = full_ids[:, r_start:]
                        nll_acc = nll_acc + F.cross_entropy(
                            pred_z.reshape(-1, pred_z.shape[-1]),
                            targets.reshape(-1),
                            reduction="mean",
                        )
                        kl_tr_acc = kl_tr_acc + _sparse_topk_kl(pred_z, t_tup)
                    n_tr = float(max(len(tr_seqs), 1))
                    loss = (nll_acc / n_tr) + float(cfg.kl_on_route_weight) * (kl_tr_acc / n_tr)

                    if cfg.kl_class_w_weight > 0.0 and cw_seqs:
                        kl_cw_acc = torch.zeros((), dtype=torch.float32, device=self.device)
                        for cw_ids, cw_tup in zip(cw_seqs, cw_teacher):
                            out_c = self.model(input_ids=cw_ids, use_cache=False)
                            kl_cw_acc = kl_cw_acc + _sparse_topk_kl(out_c.logits, cw_tup)
                        loss = loss + float(cfg.kl_class_w_weight) * (kl_cw_acc / float(len(cw_seqs)))

                    if cfg.l2_weight > 0.0:
                        reg = torch.zeros((), dtype=torch.float32, device=self.device)
                        for k_lm, (A_p, B_p, _) in train_params.items():
                            diff_a = A_p - init_anchors[k_lm]
                            reg = reg + (diff_a * diff_a).sum() + (B_p * B_p).sum()
                        loss = loss + 0.5 * float(cfg.l2_weight) * reg

                    loss.backward()
                    optimizer.step()

                    # HARD `p4` QR-SVD SPECTRAL NORM PROJECTION AT EVERY SINGLE STEP!
                    with torch.no_grad():
                        for _k_lm, (A_p, B_p, sc_val) in train_params.items():
                            B_np = B_p.detach().to(torch.float64).cpu().numpy()
                            A_np = A_p.detach().to(torch.float64).cpu().numpy()
                            B_cap, A_cap, _, was_capped = enforce_hard_p4_spectral_cap(
                                B_np, A_np, sc_val, cfg.max_p4_spectral_norm
                            )
                            if was_capped:
                                B_p.copy_(torch.as_tensor(B_cap, dtype=torch.float32, device=self.device))
                                A_p.copy_(torch.as_tensor(A_cap, dtype=torch.float32, device=self.device))

            # Step 3: Post-quantization `p4` certification + served validation NLL / Class-W KL check
            compiled_mods: Dict[Tuple[int, str], ExactQuantizedLoRAModule] = {}
            for (l_idx, m_name), (A_p, B_p, _) in train_params.items():
                compiled_mods[(l_idx, m_name)] = compile_p4_certified_quantized_lora_module(
                    layer_idx=l_idx,
                    module_name=m_name,
                    lora_A=A_p.detach().to(torch.float64).cpu().numpy(),
                    lora_B=B_p.detach().to(torch.float64).cpu().numpy(),
                    alpha=alpha,
                    max_spectral_norm=cfg.max_p4_spectral_norm,
                )

            def _eval_quantized_candidate(
                mods_eval: Dict[Tuple[int, str], ExactQuantizedLoRAModule],
            ) -> Tuple[float, float]:
                if mods_eval:
                    tmp_sc = ExactQuantized28LayerLoRASidecar(
                        skill_id=skill_id,
                        num_layers=self.num_layers,
                        l_star=l_star,
                        quantum_bits=cfg.lora_quantum_bits,
                        selected_tag="EVAL",
                        val_seq_nll_nats=0.0,
                        base_val_seq_nll_nats=0.0,
                        class_w_kl_drift_nats=0.0,
                        modules=mods_eval,
                    )
                    self._set_ctx(
                        {
                            "__exact_z_hook_ctx__": True,
                            "composition_mode": "exact_z",
                            "l_star": l_star,
                            "eval_sidecar": tmp_sc,
                            "quantum_bits": cfg.lora_quantum_bits,
                            "safety_vetoed": False,
                        }
                    )
                else:
                    self._set_ctx(None)

                try:
                    with torch.no_grad():
                        nll_sum = 0.0
                        tok_sum = 0
                        for full_ids, r_start in va_seqs:
                            out_v = self.model(input_ids=full_ids, use_cache=False)
                            pz = out_v.logits[:, r_start - 1 : full_ids.shape[1] - 1, :].to(torch.float32)
                            tg = full_ids[:, r_start:]
                            nll_sum += float(
                                F.cross_entropy(
                                    pz.reshape(-1, pz.shape[-1]),
                                    tg.reshape(-1),
                                    reduction="sum",
                                ).item()
                            )
                            tok_sum += int(tg.numel())
                        cw_kl_sum = 0.0
                        for cw_ids, cw_tup in zip(cw_seqs, cw_teacher):
                            out_c = self.model(input_ids=cw_ids, use_cache=False)
                            cw_kl_sum += float(_sparse_topk_kl(out_c.logits, cw_tup).item())
                    return (
                        nll_sum / float(max(tok_sum, 1)),
                        cw_kl_sum / float(max(len(cw_seqs), 1)),
                    )
                finally:
                    self._set_ctx(None)

            base_val_nll, _ = _eval_quantized_candidate({})
            cand_val_nll, cand_cw_kl = _eval_quantized_candidate(compiled_mods)
            if (
                not compiled_mods
                or cand_val_nll >= base_val_nll - cfg.val_nll_margin_nats
                or cand_cw_kl > cfg.max_class_w_kl_drift_nats
            ):
                zero_mods: Dict[Tuple[int, str], ExactQuantizedLoRAModule] = {}
                for (l_idx, m_name), mod in compiled_mods.items():
                    zero_mods[(l_idx, m_name)] = compile_p4_certified_quantized_lora_module(
                        layer_idx=l_idx,
                        module_name=m_name,
                        lora_A=mod.A_dyadic.dequantize_fp64(),
                        lora_B=np.zeros_like(mod.B_dyadic.dequantize_fp64()),
                        alpha=alpha,
                        max_spectral_norm=cfg.max_p4_spectral_norm,
                    )
                return ExactQuantized28LayerLoRASidecar(
                    skill_id=skill_id,
                    num_layers=self.num_layers,
                    l_star=l_star,
                    quantum_bits=cfg.lora_quantum_bits,
                    selected_tag="BASE(0)",
                    val_seq_nll_nats=base_val_nll,
                    base_val_seq_nll_nats=base_val_nll,
                    class_w_kl_drift_nats=0.0,
                    modules=zero_mods,
                )

            return ExactQuantized28LayerLoRASidecar(
                skill_id=skill_id,
                num_layers=self.num_layers,
                l_star=l_star,
                quantum_bits=cfg.lora_quantum_bits,
                selected_tag=f"OURS_G_TORCH_KL({cfg.kl_on_route_weight:g},{cfg.kl_class_w_weight:g})",
                val_seq_nll_nats=cand_val_nll,
                base_val_seq_nll_nats=base_val_nll,
                class_w_kl_drift_nats=cand_cw_kl,
                modules=compiled_mods,
            )
        except Exception:
            if reattached_for_fit:
                self.config = prev_config
                self.attach_hooks()
            raise
        finally:
            self._set_ctx(prev_ctx)

    def _hf_past_to_numpy_layers(self, past_key_values: Any) -> List[Tuple[np.ndarray, np.ndarray]]:
        torch = self._torch
        if past_key_values is None:
            return []
        if hasattr(past_key_values, "layers"):
            out_layers: List[Tuple[np.ndarray, np.ndarray]] = []
            for lyr in past_key_values.layers:
                k = getattr(lyr, "keys", None)
                v = getattr(lyr, "values", None)
                if k is not None and v is not None:
                    out_layers.append(
                        (
                            k.detach().to(torch.float32).cpu().numpy(),
                            v.detach().to(torch.float32).cpu().numpy(),
                        )
                    )
            return out_layers
        if hasattr(past_key_values, "key_cache") and hasattr(past_key_values, "value_cache"):
            return [
                (
                    k.detach().to(torch.float32).cpu().numpy(),
                    v.detach().to(torch.float32).cpu().numpy(),
                )
                for k, v in zip(past_key_values.key_cache, past_key_values.value_cache)
                if k is not None and v is not None
            ]
        return [
            (
                kv[0].detach().to(torch.float32).cpu().numpy(),
                kv[1].detach().to(torch.float32).cpu().numpy(),
            )
            for kv in past_key_values
            if kv is not None and kv[0] is not None and kv[1] is not None
        ]

    def _numpy_layers_to_hf_past(self, layers: Sequence[Tuple[np.ndarray, np.ndarray]]) -> Any:
        torch = self._torch
        if not layers or layers[0][0].shape[2] == 0:
            return None
        # Pick the first FLOATING-POINT parameter dtype (never cast KV cache to int8/uint8 on quantized models!)
        p_dtype = torch.float32
        for p in self.model.parameters():
            if hasattr(p, "is_floating_point") and p.is_floating_point():
                p_dtype = p.dtype
                break
        legacy_tuples = tuple(
            (
                torch.as_tensor(k, dtype=p_dtype, device=self.device),
                torch.as_tensor(v, dtype=p_dtype, device=self.device),
            )
            for k, v in layers
        )
        try:
            from transformers.cache_utils import DynamicCache  # type: ignore

            cfg_obj = getattr(self.model, "config", None)
            if cfg_obj is not None:
                try:
                    dc = DynamicCache(config=cfg_obj)
                except TypeError:
                    dc = DynamicCache()
            elif hasattr(DynamicCache, "from_legacy_cache"):
                return DynamicCache.from_legacy_cache(legacy_tuples)
            else:
                dc = DynamicCache()
            for l_idx, (k_t, v_t) in enumerate(legacy_tuples):
                dc.update(k_t, v_t, l_idx)
            return dc
        except Exception:
            return legacy_tuples

    def _execute_turn_hops(
        self,
        *,
        route_fn: Callable[[str], MultiLaneGateDecision],
        session_id: Optional[str],
        entry_query: str,
        pending_prompt_ids: Sequence[int],
        pending_bridge_id: Optional[int],
        initial_visited: Sequence[str],
        rem_tokens: int,
        rem_hops: int,
        hop_index_start: int,
        requested_max_new_tokens: int,
        turn_hop_fuel: int,
        routing_mode: GenerativeRoutingMode,
        boundary_token_id: Optional[int],
        boundary_handoff_fn: Optional[Callable[[str, Sequence[int]], Optional[str]]],
        record_turn_spec: bool,
        turn_prompt: str,
        _epoch_retry: int = 0,
    ) -> Dict[str, Any]:
        torch = self._torch
        if self.tokenizer is None:
            raise ValueError("HuggingFaceGatedLoRAManager.generate_turn requires a tokenizer.")
        self._default_route_fn = route_fn

        start_state_epoch = self._state_epoch
        cache = self.sessions.get(session_id) if session_id is not None else None
        orig_past_np = [(k.copy(), v.copy()) for k, v in cache.layers] if cache is not None else []
        orig_tokens = cache.token_ids.copy() if cache is not None else np.zeros((1, 0), dtype=np.int64)
        orig_segments: List[KVSegmentProvenance] = list(cache.segments) if cache is not None else []
        past_np = [(k.copy(), v.copy()) for k, v in orig_past_np]
        cur_tokens = orig_tokens.copy()
        cur_segments: List[KVSegmentProvenance] = list(orig_segments)
        turn_seg_start_idx = len(cur_segments)

        visited: List[str] = list(initial_visited)
        cur_query = str(entry_query)
        prompt_ids_buf = [int(t) for t in pending_prompt_ids]
        bridge_id: Optional[int] = int(pending_bridge_id) if pending_bridge_id is not None else None
        tokens_left = int(rem_tokens)
        hops_left = max(1, int(rem_hops))
        hop_idx = int(hop_index_start)
        all_emitted: List[int] = []
        stopped_reason = "COMPLETED"
        last_logits_np: Optional[np.ndarray] = None
        eos_id = getattr(self.tokenizer, "eos_token_id", None)
        epoch_mutated_mid_turn = False

        def _apply_atomic_safety_veto_hf(
            veto_query: str,
            veto_dec: MultiLaneGateDecision,
            veto_prompt_ids: Sequence[int],
            veto_bridge_id: Optional[int],
        ) -> None:
            nonlocal past_np, cur_tokens, cur_segments, last_logits_np, stopped_reason
            past_np = [(k.copy(), v.copy()) for k, v in orig_past_np]
            cur_tokens = orig_tokens.copy()
            cur_segments = list(orig_segments)
            all_emitted.clear()
            last_logits_np = None
            orig_pos = int(cur_tokens.shape[1])
            cur_segments.append(
                KVSegmentProvenance.from_gate_decision(
                    start_pos=orig_pos,
                    end_pos=orig_pos,
                    entry_query_text=veto_query,
                    decision=veto_dec,
                    visited_before=visited,
                    prompt_token_ids=veto_prompt_ids if hop_idx == 0 else (),
                    emitted_token_ids=(),
                    requested_max_new_tokens=requested_max_new_tokens,
                    routing_mode=routing_mode.value,
                    hop_index=hop_idx,
                    hop_fuel=turn_hop_fuel,
                    bridge_token_id=veto_bridge_id if hop_idx == 0 else None,
                )
            )
            stopped_reason = "SAFETY_VETO"

        prev_ctx = self._get_ctx()
        try:
            while hops_left > 0 and (tokens_left > 0 or bridge_id is not None):
                if cur_query in visited:
                    stopped_reason = "CYCLE_GUARD"
                    break
                # Prompt-7 Guard #1: ALWAYS close hooks (`None`) before calling `route_fn`!
                self._set_ctx(None)
                dec = route_fn(cur_query)
                seg_start = int(cur_tokens.shape[1])

                if dec.safety_vetoed:
                    _apply_atomic_safety_veto_hf(cur_query, dec, prompt_ids_buf, bridge_id)
                    break

                active_non_safety = dec.active_non_safety
                hook_ctx: Optional[Dict[str, Any]] = (
                    {
                        "__exact_z_hook_ctx__": True,
                        "composition_mode": "exact_z",
                        "l_star": self.config.l_star,
                        "selected_skill_ids": active_non_safety,
                        "quantum_bits": self.config.lora_quantum_bits,
                        "safety_vetoed": False,
                    }
                    if active_non_safety
                    else None  # Exact 0.00-nat off-route BASE pass-through!
                )
                self._set_ctx(hook_ctx)

                seg_emitted: List[int] = []
                seg_prompt_ids = tuple(prompt_ids_buf)
                seg_bridge_id = bridge_id
                hf_past = self._numpy_layers_to_hf_past(past_np)

                next_handoff_query: Optional[str] = None
                next_bridge_id: Optional[int] = None
                safety_triggered_in_inner = False
                with torch.no_grad():
                    if prompt_ids_buf:
                        p_t = torch.tensor([prompt_ids_buf], dtype=torch.long, device=self.device)
                        out_p = self.model(input_ids=p_t, past_key_values=hf_past, use_cache=True)
                        hf_past = out_p.past_key_values
                        cur_tokens = np.concatenate(
                            [cur_tokens, np.asarray([prompt_ids_buf], dtype=np.int64)], axis=1
                        )
                        last_logits_np = out_p.logits[0, -1].detach().to(torch.float32).cpu().numpy()
                        prompt_ids_buf = []

                    if bridge_id is not None:
                        b_t = torch.tensor([[bridge_id]], dtype=torch.long, device=self.device)
                        out_b = self.model(input_ids=b_t, past_key_values=hf_past, use_cache=True)
                        hf_past = out_b.past_key_values
                        cur_tokens = np.concatenate(
                            [cur_tokens, np.asarray([[bridge_id]], dtype=np.int64)], axis=1
                        )
                        last_logits_np = out_b.logits[0, -1].detach().to(torch.float32).cpu().numpy()
                        seg_emitted.append(bridge_id)
                        all_emitted.append(bridge_id)
                        if eos_id is not None and bridge_id == int(eos_id):
                            tokens_left = 0
                        bridge_id = None

                    while tokens_left > 0:
                        if last_logits_np is None:
                            raise RuntimeError("HuggingFace generation loop entered without initialized logits.")
                        next_tok = int(np.argmax(last_logits_np))

                        if (
                            routing_mode == GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY
                            and boundary_token_id is not None
                            and next_tok == int(boundary_token_id)
                            and boundary_handoff_fn is not None
                            and (eos_id is None or next_tok != int(eos_id))
                        ):
                            cand_q = boundary_handoff_fn(cur_query, seg_emitted + [next_tok])
                            if self._state_epoch != start_state_epoch:
                                epoch_mutated_mid_turn = True
                                break
                            if cand_q is not None:
                                cand_str = str(cand_q)
                                # Immediate fail-closed SAFETY check (with hooks closed!) on candidate
                                # query (even on final token/hop) AND emitted boundary context.
                                self._set_ctx(None)
                                emitted_so_far_txt = str(
                                    self.tokenizer.decode(all_emitted + [next_tok], skip_special_tokens=True)
                                ).strip()
                                for probe_q in (
                                    cand_str,
                                    emitted_so_far_txt,
                                    f"{cur_query} {emitted_so_far_txt}".strip(),
                                ):
                                    if not probe_q:
                                        continue
                                    p_dec = route_fn(probe_q)
                                    if p_dec.safety_vetoed:
                                        _apply_atomic_safety_veto_hf(probe_q, p_dec, (), None)
                                        safety_triggered_in_inner = True
                                        break
                                if safety_triggered_in_inner:
                                    break
                                self._set_ctx(hook_ctx)
                                next_handoff_query = cand_str
                                if (
                                    tokens_left > 1
                                    and hops_left > 1
                                    and cand_str not in visited
                                    and cand_str != cur_query
                                ):
                                    tokens_left -= 1
                                    next_bridge_id = next_tok
                                    break

                        seg_emitted.append(next_tok)
                        all_emitted.append(next_tok)
                        tokens_left -= 1

                        t_step = torch.tensor([[next_tok]], dtype=torch.long, device=self.device)
                        out_s = self.model(input_ids=t_step, past_key_values=hf_past, use_cache=True)
                        hf_past = out_s.past_key_values
                        cur_tokens = np.concatenate(
                            [cur_tokens, np.asarray([[next_tok]], dtype=np.int64)], axis=1
                        )
                        last_logits_np = out_s.logits[0, -1].detach().to(torch.float32).cpu().numpy()

                        if eos_id is not None and next_tok == int(eos_id):
                            tokens_left = 0
                            break
                        if next_handoff_query is not None:
                            break

                if epoch_mutated_mid_turn or safety_triggered_in_inner:
                    break

                past_np = self._hf_past_to_numpy_layers(hf_past)
                cur_segments.append(
                    KVSegmentProvenance.from_gate_decision(
                        start_pos=seg_start,
                        end_pos=int(cur_tokens.shape[1]),
                        entry_query_text=cur_query,
                        decision=dec,
                        visited_before=visited,
                        prompt_token_ids=seg_prompt_ids,
                        emitted_token_ids=seg_emitted,
                        requested_max_new_tokens=requested_max_new_tokens,
                        routing_mode=routing_mode.value,
                        hop_index=hop_idx,
                        hop_fuel=turn_hop_fuel,
                        bridge_token_id=seg_bridge_id,
                    )
                )

                if next_handoff_query is None:
                    stopped_reason = "COMPLETED"
                    break

                visited.append(cur_query)
                cur_query = next_handoff_query
                bridge_id = next_bridge_id
                hop_idx += 1
                hops_left -= 1
                if hops_left == 0 and tokens_left > 0:
                    stopped_reason = "HOP_FUEL_EXHAUSTED"
        finally:
            self._set_ctx(prev_ctx)

        turn_segs = cur_segments[turn_seg_start_idx:]
        dead_cstar = (
            self.cstar.tombstoned_skills | self.cstar.graduated_skills | self.cstar.sticky_refused_skills
        )
        has_excised_ancestor = any(
            anc in dead_cstar for seg in turn_segs for anc in seg.active_non_safety
        )
        if epoch_mutated_mid_turn or self._state_epoch != start_state_epoch or has_excised_ancestor:
            if _epoch_retry >= 4:
                raise RuntimeError(
                    "REJECT_CONCURRENT_EPOCH_MUTATION: HuggingFaceGatedLoRAManager state mutated "
                    "repeatedly during turn; refusing to commit stale or excised skill KV state."
                )
            if hop_index_start == 0:
                re_prompt_ids = list(self.tokenizer.encode(str(turn_prompt), add_special_tokens=False)) or [0]
                return self._execute_turn_hops(
                    route_fn=route_fn,
                    session_id=session_id,
                    entry_query=turn_prompt,
                    pending_prompt_ids=re_prompt_ids,
                    pending_bridge_id=None,
                    initial_visited=(),
                    rem_tokens=requested_max_new_tokens,
                    rem_hops=turn_hop_fuel,
                    hop_index_start=0,
                    requested_max_new_tokens=requested_max_new_tokens,
                    turn_hop_fuel=turn_hop_fuel,
                    routing_mode=routing_mode,
                    boundary_token_id=boundary_token_id,
                    boundary_handoff_fn=boundary_handoff_fn,
                    record_turn_spec=record_turn_spec,
                    turn_prompt=turn_prompt,
                    _epoch_retry=_epoch_retry + 1,
                )
            raise RuntimeError(
                "REJECT_CONCURRENT_EPOCH_MUTATION: state mutated during mid-turn resume."
            )

        updated_cache = ForkKVCache(
            layers=past_np,
            token_ids=cur_tokens,
            segments=tuple(cur_segments),
        )
        if session_id is not None:
            self.sessions[session_id] = updated_cache
            if record_turn_spec and len(cur_segments) > turn_seg_start_idx:
                self._session_turn_specs.setdefault(session_id, []).append(
                    {
                        "seg_start_idx": turn_seg_start_idx,
                        "seg_end_idx": len(cur_segments),
                        "prompt": str(turn_prompt),
                        "max_new_tokens": int(requested_max_new_tokens),
                        "routing_mode": routing_mode,
                        "hop_fuel": int(turn_hop_fuel),
                        "boundary_token_id": boundary_token_id,
                        "boundary_handoff_fn": boundary_handoff_fn,
                    }
                )

        text_out = (
            DEFAULT_SAFETY_REFUSAL
            if stopped_reason == "SAFETY_VETO"
            else str(self.tokenizer.decode(all_emitted, skip_special_tokens=True)).strip()
        )
        return {
            "text": text_out,
            "emitted_token_ids": tuple(all_emitted),
            "stopped_reason": stopped_reason,
            "kv_sha256": updated_cache.sha256(),
            "kv_provenance_sha256": updated_cache.full_provenance_sha256(),
            "last_logits": last_logits_np.copy() if last_logits_np is not None else None,
            "segments": tuple(cur_segments),
        }

    def generate_turn(
        self,
        prompt: str,
        *,
        route_fn: Callable[[str], MultiLaneGateDecision],
        session_id: Optional[str] = None,
        max_new_tokens: int = 32,
        routing_mode: GenerativeRoutingMode = GenerativeRoutingMode.PREFIX_LOCKED,
        hop_fuel: int = 4,
        boundary_token_id: Optional[int] = None,
        boundary_handoff_fn: Optional[Callable[[str, Sequence[int]], Optional[str]]] = None,
    ) -> Dict[str, Any]:
        """Multi-token PyTorch generation under `PREFIX_LOCKED` or `VERIFIED_KLEISLI_BOUNDARY`
        with untouched frozen-BASE routing (`_active_hook_ctx = None`) and 6-lane `ForkKVCache`.
        """
        if self.tokenizer is None:
            raise ValueError("HuggingFaceGatedLoRAManager.generate_turn requires a tokenizer.")
        pending_prompt_ids = list(self.tokenizer.encode(str(prompt), add_special_tokens=False)) or [0]
        return self._execute_turn_hops(
            route_fn=route_fn,
            session_id=session_id,
            entry_query=str(prompt),
            pending_prompt_ids=pending_prompt_ids,
            pending_bridge_id=None,
            initial_visited=(),
            rem_tokens=int(max_new_tokens),
            rem_hops=max(1, int(hop_fuel)),
            hop_index_start=0,
            requested_max_new_tokens=int(max_new_tokens),
            turn_hop_fuel=int(hop_fuel),
            routing_mode=routing_mode,
            boundary_token_id=boundary_token_id,
            boundary_handoff_fn=boundary_handoff_fn,
            record_turn_spec=True,
            turn_prompt=str(prompt),
        )

    def reconcile_sessions_on_unlearn(
        self,
        excised_skill_id: str,
        *,
        route_fn: Callable[[str], MultiLaneGateDecision],
    ) -> Dict[str, int]:
        """Selectively truncate & replay contaminated 6-lane `ForkKVCache` sessions upon `unlearn_skill`."""
        _ = excised_skill_id
        self._default_route_fn = route_fn
        sessions_untouched = 0
        sessions_replayed = 0
        prefix_tokens_reused = 0
        suffix_tokens_recomputed = 0

        for sid_sess, cache in list(self.sessions.items()):
            first_changed_idx: Optional[int] = None
            for idx_seg, seg in enumerate(cache.segments):
                prev_reconcile_ctx = self._get_ctx()
                try:
                    self._set_ctx(None)
                    new_dec = route_fn(seg.entry_query_text)
                finally:
                    self._set_ctx(prev_reconcile_ctx)
                new_prov = KVSegmentProvenance.from_gate_decision(
                    start_pos=seg.start_pos,
                    end_pos=seg.end_pos,
                    entry_query_text=seg.entry_query_text,
                    decision=new_dec,
                )
                if (
                    new_prov.ancestors != seg.ancestors
                    or new_prov.active_non_safety != seg.active_non_safety
                    or new_prov.safety_vetoed != seg.safety_vetoed
                ):
                    first_changed_idx = idx_seg
                    break

            if first_changed_idx is None:
                sessions_untouched += 1
                prefix_tokens_reused += cache.seq_len
                continue

            old_turn_specs = list(self._session_turn_specs.get(sid_sess, []))
            owning_turn_idx = next(
                (
                    t_i
                    for t_i, ts in enumerate(old_turn_specs)
                    if ts["seg_start_idx"] <= first_changed_idx < ts["seg_end_idx"]
                ),
                None,
            )

            if owning_turn_idx is not None:
                t_spec = old_turn_specs[owning_turn_idx]
                changed_seg = cache.segments[first_changed_idx]
                can_resume_mid_turn = (
                    first_changed_idx > t_spec["seg_start_idx"]
                    and changed_seg.bridge_token_id is not None
                )
                if can_resume_mid_turn:
                    clean_prefix = cache.fork_at_segment(first_changed_idx)
                    prefix_tokens_reused += clean_prefix.seq_len
                    self.sessions[sid_sess] = clean_prefix
                    self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])

                    emitted_before = sum(
                        len(s.emitted_token_ids)
                        for s in cache.segments[t_spec["seg_start_idx"] : first_changed_idx]
                    )
                    rem_toks = max(0, int(t_spec["max_new_tokens"]) - emitted_before - 1)
                    rem_hops = max(1, int(t_spec["hop_fuel"]) - int(changed_seg.hop_index))
                    before_len = clean_prefix.seq_len
                    res_mid_hf = self._execute_turn_hops(
                        route_fn=route_fn,
                        session_id=sid_sess,
                        entry_query=changed_seg.entry_query_text,
                        pending_prompt_ids=(),
                        pending_bridge_id=changed_seg.bridge_token_id,
                        initial_visited=changed_seg.visited_before,
                        rem_tokens=rem_toks,
                        rem_hops=rem_hops,
                        hop_index_start=int(changed_seg.hop_index),
                        requested_max_new_tokens=int(t_spec["max_new_tokens"]),
                        turn_hop_fuel=int(t_spec["hop_fuel"]),
                        routing_mode=t_spec["routing_mode"],
                        boundary_token_id=t_spec["boundary_token_id"],
                        boundary_handoff_fn=t_spec["boundary_handoff_fn"],
                        record_turn_spec=False,
                        turn_prompt=t_spec["prompt"],
                    )
                    if res_mid_hf["stopped_reason"] == "SAFETY_VETO":
                        fork_seg_idx = int(t_spec["seg_start_idx"])
                        clean_turn_prefix = cache.fork_at_segment(fork_seg_idx)
                        self.sessions[sid_sess] = clean_turn_prefix
                        self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])
                        replay_turns = old_turn_specs[owning_turn_idx:]
                    else:
                        resumed_spec = dict(t_spec)
                        resumed_spec["seg_end_idx"] = len(self.sessions[sid_sess].segments)
                        self._session_turn_specs[sid_sess].append(resumed_spec)
                        suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)
                        replay_turns = old_turn_specs[owning_turn_idx + 1 :]
                else:
                    fork_seg_idx = int(t_spec["seg_start_idx"])
                    clean_prefix = cache.fork_at_segment(fork_seg_idx)
                    prefix_tokens_reused += clean_prefix.seq_len
                    self.sessions[sid_sess] = clean_prefix
                    self._session_turn_specs[sid_sess] = list(old_turn_specs[:owning_turn_idx])
                    replay_turns = old_turn_specs[owning_turn_idx:]

                for r_spec in replay_turns:
                    before_len = self.sessions[sid_sess].seq_len
                    self.generate_turn(
                        r_spec["prompt"],
                        route_fn=route_fn,
                        session_id=sid_sess,
                        max_new_tokens=r_spec["max_new_tokens"],
                        routing_mode=r_spec["routing_mode"],
                        hop_fuel=r_spec["hop_fuel"],
                        boundary_token_id=r_spec["boundary_token_id"],
                        boundary_handoff_fn=r_spec["boundary_handoff_fn"],
                    )
                    suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)
            else:
                clean_prefix = cache.fork_at_segment(first_changed_idx)
                prefix_tokens_reused += clean_prefix.seq_len
                old_tail = cache.segments[first_changed_idx:]
                self.sessions[sid_sess] = clean_prefix
                self._session_turn_specs.pop(sid_sess, None)

                for tail_seg in old_tail:
                    if tail_seg.hop_index > 0 or (not tail_seg.prompt_token_ids and not tail_seg.safety_vetoed):
                        continue
                    bud = (
                        int(tail_seg.requested_max_new_tokens)
                        if tail_seg.requested_max_new_tokens is not None
                        else max(1, len(tail_seg.emitted_token_ids))
                    )
                    before_len = self.sessions[sid_sess].seq_len
                    self.generate_turn(
                        tail_seg.entry_query_text,
                        route_fn=route_fn,
                        session_id=sid_sess,
                        max_new_tokens=bud,
                    )
                    suffix_tokens_recomputed += max(0, self.sessions[sid_sess].seq_len - before_len)
            sessions_replayed += 1

        return {
            "sessions_untouched": sessions_untouched,
            "sessions_replayed": sessions_replayed,
            "prefix_tokens_reused": prefix_tokens_reused,
            "suffix_tokens_recomputed": suffix_tokens_recomputed,
        }
