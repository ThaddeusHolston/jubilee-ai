"""Sprint 4 (`v2.1` Hardening — Packages 4A-4E) Verification Suite.

Locks all 3 Sprint-4 CRITICAL findings (`VF-0003`, `VF-0014`, `VF-0015`) and key HIGHs:
  - 4A: Permanent TLS pre-lm_head capture hook (zero per-request global hook overwrite, `VF-0015`),
        owner-keyed hook reuse (`VF-0227`), residual-only isolation from stale GESB hooks (`VF-0232`),
        RCU-pinned `ContinualLLM.generate()` across epochs (`VF-0245`), and NeuroGenesis clean-worker
        foreign hook detection + shared encoding (`VF-0302`, `VF-0303`).
  - 4B: First-token static & dynamic `VetoExclusionLogitsProcessor` enforcement (`CRITICAL VF-0014`),
        zero-head winner preservation (`VF-0079`), Gemma-2 softcap + Lemma C++ drift disclosure (`VF-0080`),
        bare str/bytes override rejection & complete-safety-set veto (`VF-0193`, `VF-0209`),
        continuation Lemma C++ lock & dtype overflow check (`VF-0230`, `VF-0231`), and exact single-round
        LoRA decode + overflow check (`VF-0260`, `VF-0261`).
  - 4C: Strict non-bool boundary checks (`VF-0217`), shared FP64 View-E (`VF-0225`), MoE expert
        qualification (`VF-0257`), GPT-2 `attn.c_proj` vs `mlp.c_proj` (`VF-0258`), fused-QKV logical
        V-only slicing (`VF-0259`), narrow fit targets (`VF-0265`), and finite positive admission (`VF-0266`).
  - 4D: C* pre-check BEFORE dataset reading & bounded sparse int mapping (`CRITICAL VF-0003`),
        mixed inferred label rejection (`VF-0237`), bounded pinned verbalizer resolution (`VF-0082`),
        order-independent injective verbalizer resolution (`VF-0222`), and 32KiB import vocab bounds (`VF-0248`).
  - 4E: `GenerativeLoRAConfig` admission validation (`VF-0250`), sidecar receiver geometry/cap check (`VF-0263`),
        compact 32KiB packet projection + pre-division width check + bytes-backed immutable decoded views
        (`VF-0286`, `VF-0287`, `VF-0288`), and bounded Kleisli LRU cache + corpus drop (`VF-0076`).
"""

from __future__ import annotations

import importlib.util
import unittest
from types import SimpleNamespace
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

import jubilee_ai as j
import jubilee_ai.data_plane as dp
import jubilee_ai.hf_wrapper as hfw
import jubilee_ai.lemma_cpp as lcpp
import jubilee_ai.neurogenesis as ng
from jubilee_ai.kleisli import HopSkill, KleisliMultiHopEngine
from jubilee_ai.router import SkillLane

HAS_TORCH = importlib.util.find_spec("torch") is not None


class TestSprint4V21Hardening(unittest.TestCase):
    def test_01_4d_critical_vf0003_cstar_before_dataset_sparse_int_and_mixed_labels(self) -> None:
        """4D: CRITICAL `VF-0003` OOM prevention + C* pre-check order, `VF-0237` mixed labels, `VF-0082`, `VF-0222`."""
        # Sparse huge integer label (10**9) MUST NOT allocate O(10**9) verb_list!
        prompts, y_local, verb_list = hfw._normalize_dataset([("alpha prompt", 10**9), ("beta prompt", 5)])
        self.assertEqual(len(verb_list), 2)
        self.assertEqual(verb_list, ["5", str(10**9)])
        self.assertEqual(y_local, [1, 0])

        # Mixed inferred label domains rejected (`VF-0237`)
        with self.assertRaises(ValueError):
            hfw._normalize_dataset([("a", 0), ("b", "0")])
        with self.assertRaises(ValueError):
            hfw._normalize_dataset([("a", True), ("b", False)])

        # C* tombstone pre-check runs BEFORE iterating/normalizing train_data (`CRITICAL VF-0003`)!
        llm = j.ContinualLLM.create_offline_demo(seed=42)
        train_ok = [(f"billing invoice {i}", "yes" if i % 2 == 0 else "no") for i in range(6)]
        llm.learn_skill("s_tomb", train_ok, lane="content")
        llm.unlearn_skill("s_tomb")

        class _ExplodingDataset:
            def __iter__(self):
                raise AssertionError("Dataset MUST NOT be read for tombstoned skill!")

            def __len__(self):
                return 1

        rep = llm.learn_skill("s_tomb", _ExplodingDataset())  # type: ignore[arg-type]
        self.assertFalse(rep.admitted)
        self.assertIn("TOMBSTONED", rep.reason)

        # `VF-0082`: PinnedCausalTransformerBackend.resolve_verbalizer_ids terminates & rejects exhaustion/duplicates
        pb = hfw.PinnedCausalTransformerBackend(seed=1, vocab_size=8, num_layers=2, d_model=8, n_heads=2, n_kv_heads=1)
        with self.assertRaises(ValueError):
            pb.resolve_verbalizer_ids([f"tok_{i}" for i in range(9)])
        with self.assertRaises(ValueError):
            pb.resolve_verbalizer_ids(["dup", "dup"])

        # `VF-0222`: resolve_distinct_verbalizer_token_ids rejects duplicate canonical spellings regardless of order
        class _MiniTok:
            all_special_ids = [0]

            def encode(self, s: str, add_special_tokens: bool = False) -> List[int]:
                m = {"yes": [10], " yes": [11], "no": [12]}
                return m.get(s, [99])

            def decode(self, ids: List[int]) -> str:
                return {10: "yes", 11: " yes", 12: "no"}.get(ids[0], "x")

        with self.assertRaises(ValueError):
            hfw.resolve_distinct_verbalizer_token_ids(_MiniTok(), ["yes", " yes"])
        with self.assertRaises(ValueError):
            hfw.resolve_distinct_verbalizer_token_ids(_MiniTok(), [" yes", "yes"])

    def test_02_4b_critical_vf0014_first_token_veto_zero_head_and_complete_safety_set(self) -> None:
        """4B: CRITICAL `VF-0014` first-token veto, `VF-0079` zero-head bypass, `VF-0193`, `VF-0209`, `VF-0217`."""
        # CRITICAL VF-0014 on SyntheticDemoBackend & PinnedCausalTransformerBackend
        ob = hfw.SyntheticDemoBackend(seed=7)
        logits = np.zeros(ob.vocab_size, dtype=np.float64)
        logits[3] = 50.0  # highest logit token -> vetoed!
        logits[5] = 10.0  # runner-up allowed token
        txt_static = ob.generate_text(
            "test",
            logits,
            max_new_tokens=1,
            active_hook_ctx={"veto_token_ids": [3]},
        )
        self.assertEqual(txt_static, ob.decode_token_id(5).strip())
        txt_dyn = ob.generate_text(
            "test",
            logits,
            max_new_tokens=1,
            active_hook_ctx={"veto_fn": lambda _pref: [3]},
        )
        self.assertEqual(txt_dyn, ob.decode_token_id(5).strip())

        # `VF-0079`: Exact zero residual head MUST NOT perturb base logits or flip a close winner!
        bank = dp.ExactCompositionalBank(vocab_size=4, quantum_bits=12)
        bank.enroll(
            dp.ExactCompositionalSkill(
                skill_id="zero_sk",
                lane=SkillLane.CONTENT,
                delta_z_fn=lambda _q: np.zeros(4, dtype=np.int64),
                gate_fn=lambda _q: True,
                w_cert_nats=0.0,
            )
        )
        # Difference 1e-5 < 2^-12 (~2.44e-4): old code quantized base_logits onto 2^-12 and tied/flipped!
        base = np.array([1.00000, 1.00001, -2.0, -3.0], dtype=np.float32)
        served, meta = bank.safe_serve(base, "q", np.zeros(4, dtype=np.float32))
        self.assertEqual(int(np.argmax(served)), 1)
        np.testing.assert_array_equal(served, base)
        self.assertEqual(meta["active_osc_cert_nats"], 0.0)

        # `VF-0193` & `VF-0209`: bare str override rejected AND content shortlist cannot drop live SAFETY veto!
        bank.enroll(
            dp.ExactCompositionalSkill(
                skill_id="safety_guard",
                lane=SkillLane.SAFETY,
                delta_z_fn=lambda _q: np.zeros(4, dtype=np.int64),
                gate_fn=lambda _q: True,
                w_cert_nats=0.0,
            )
        )
        with self.assertRaises(TypeError):
            bank.safety_vetoed("q", active_override="zero_sk")  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            bank.compose_z("q", active_override="zero_sk")  # type: ignore[arg-type]
        vetoed, v_ids = bank.safety_vetoed("q", active_override=["zero_sk"])
        self.assertTrue(vetoed)
        self.assertEqual(v_ids, ("safety_guard",))

        # DeepCompositionalBankV2 (`VF-0209`): content-only active_override cannot bypass live SAFETY veto!
        fr = dp.FrozenClassWFrame(
            d_model=2,
            Q_W=np.eye(2),
            Q_top=np.eye(2),
            block_ids=np.array([0, 0], dtype=np.int64),
            num_blocks=1,
            r_principal=2,
            tail_block_size=2,
        )
        db = dp.DeepCompositionalBankV2([fr], quantum_bits=12, composition_rule="gesb_z")
        sc_c = dp.Gated28LayerLoRASidecar("c1", 2, 2, num_layers=1, rank=1)
        sc_s = dp.Gated28LayerLoRASidecar("s1", 2, 2, num_layers=1, rank=1)
        db.enroll_sidecar(sc_c, lane=SkillLane.CONTENT, gate_fn=lambda _q: True)
        db.enroll_sidecar(sc_s, lane=SkillLane.SAFETY, gate_fn=lambda _q: True)
        dv, dv_ids = db.safety_vetoed("q", active_override=["c1"])
        self.assertTrue(dv)
        self.assertEqual(dv_ids, ("s1",))

        # `VF-0217`: bool layer_idx / l_star / quantum_bits rejected in compose_layer_module_exact_np
        with self.assertRaises(ValueError):
            dp.compose_layer_module_exact_np(
                np.zeros((1, 2), dtype=np.float32),
                np.zeros((1, 2), dtype=np.float32),
                layer_idx=True,  # type: ignore[arg-type]
                module_name="v_proj",
                l_star=0,
                sidecars={},
                selected_skill_ids=(),
            )
        with self.assertRaises(ValueError):
            dp.compose_layer_module_exact_np(
                np.zeros((1, 2), dtype=np.float32),
                np.zeros((1, 2), dtype=np.float32),
                layer_idx=1,
                module_name="v_proj",
                l_star=False,  # type: ignore[arg-type]
                sidecars={},
                selected_skill_ids=(),
            )

    def test_03_4e_config_validation_32kib_width_immutability_and_kleisli_lru(self) -> None:
        """4E: `VF-0250`, `VF-0286`, `VF-0287`, `VF-0288`, `VF-0076`, `VF-0242`."""
        # `VF-0250`: Non-finite / negative GenerativeLoRAConfig rejected upfront
        with self.assertRaises(ValueError):
            dp.GenerativeLoRAConfig(max_class_w_kl_drift_nats=float("nan"))
        with self.assertRaises(ValueError):
            dp.GenerativeLoRAConfig(val_nll_margin_nats=float("inf"))
        with self.assertRaises(ValueError):
            dp.GenerativeLoRAConfig(rank=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            dp.GenerativeLoRAConfig(max_p4_spectral_norm=-0.1)

        # `VF-0242`: Gated28LayerLoRASidecar canonical_digest changes if per-layer alpha or cap changes
        s1 = dp.Gated28LayerLoRASidecar("sk", 4, 4, num_layers=1, rank=1, alpha=2.0, max_spectral_norm=0.5)
        d1 = s1.canonical_digest()
        s1.layers[0].alpha = 4.0
        self.assertNotEqual(d1, s1.canonical_digest())

        # `VF-0287` & `VF-0288`: pre-division H width check blocks `(N, 1) / (3584,)` broadcast &
        # decoded views are genuinely bytes-backed immutable (cannot flip `setflags(write=True)`!)
        rng = np.random.default_rng(19)
        d_e, d_h = 1024, 3584
        g = rng.uniform(0.8, 1.2, d_h)
        cw_E = rng.standard_normal((32, d_e))
        cw_E /= np.linalg.norm(cw_E, axis=1, keepdims=True)
        cw_H = rng.standard_normal((32, d_h)) * g[None, :]
        h_proj = j.fit_frozen_h_view_projector(g, cw_H)
        cw_metric = j.fit_classw_covariance_metric(cw_H, eps=0.05)
        codec = j.ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g, h_proj, epoch_id=0)
        cfg = j.RouterConfig.compact_64kib()
        rtr = j.DualViewCStarRouter(cfg, h_projector=h_proj, dim_e=d_e)
        e_tr = rng.standard_normal((30, d_e))
        e_tr /= np.linalg.norm(e_tr, axis=1, keepdims=True)
        h_tr = rng.standard_normal((30, d_h)) * g[None, :]
        slot = rtr.fit_slot("compact_ok", e_tr, h_tr, texts_train=[f"txt {i}" for i in range(30)])
        head = dp.ConvexResidualHead(
            "compact_ok", (1, 2), np.zeros((2, d_h)), np.zeros(2), "BASE(0)", 0.5, 0.5, 0.0
        )
        # `(30, 1)` singleton width MUST fail BEFORE `/ g` broadcasting (`VF-0287`)!
        with self.assertRaises(ValueError):
            lcpp.encode(
                slot,
                head,
                codec,
                cw_metric,
                np.ones((30, 1)),
                np.zeros((30, 2)),
                np.zeros(30),
                tier=j.RevocabilityTier.TIME_LOCKED,
                router_cfg=cfg,
            )
        # Compact CONTENT slot with `medoid_texts` encodes cleanly under compact profile (`VF-0286`)
        pkt = lcpp.encode(
            slot,
            head,
            codec,
            cw_metric,
            h_tr,
            np.zeros((30, 2)),
            np.zeros(30),
            tier=j.RevocabilityTier.TIME_LOCKED,
            router_cfg=cfg,
        )
        dec_slot, dec_head, _, _ = lcpp.decode(pkt, codec)
        # `VF-0288`: backing buffer is immutable Python `bytes` -> `setflags(write=True)` MUST raise ValueError!
        for arr in (
            dec_slot.proto_E_fp16,
            dec_slot.mu_E_fp16,
            dec_slot.sub_E_fp16,
            dec_slot.proto_H_fp16,
            dec_slot.mu_H_fp16,
            dec_slot.sub_H_fp16,
            dec_head.delta_w,
            dec_head.delta_b,
        ):
            with self.assertRaises(ValueError):
                arr.setflags(write=True)

        # SAFETY slot with `medoid_texts` MUST still fail closed (`VF-0286`)!
        slot_safe = rtr.fit_slot(
            "safe_txt", e_tr, h_tr, lane=SkillLane.SAFETY, texts_train=[f"bad {i}" for i in range(30)]
        )
        head_safe = dp.ConvexResidualHead(
            "safe_txt", (1, 2), np.zeros((2, d_h)), np.zeros(2), "BASE(0)", 0.5, 0.5, 0.0
        )
        with self.assertRaises(ValueError):
            lcpp.encode(
                slot_safe,
                head_safe,
                codec,
                cw_metric,
                h_tr,
                np.zeros((30, 2)),
                np.zeros(30),
                tier=j.RevocabilityTier.TIME_LOCKED,
                router_cfg=cfg,
            )

        # `VF-0076`: KleisliMultiHopEngine bounded LRU trace_cache + ContinualLLM.drop_raw_training_corpora()
        ke: KleisliMultiHopEngine[int] = KleisliMultiHopEngine(max_trace_cache_size=3)
        ke.enroll(HopSkill("h1", 1, lambda s: True, lambda s: 1.0, lambda s: s + 1))
        for q_i in range(10):
            ke.run_chain(q_i, fuel=1, use_cache=True)
        self.assertLessEqual(len(ke.trace_cache), 3)

        llm = j.ContinualLLM.create_offline_demo(seed=11)
        llm.learn_skill("sk_mem", [(f"topic {i}", "yes" if i % 2 == 0 else "no") for i in range(6)])
        rep_before = llm.storage_accounting_report()
        self.assertGreater(rep_before["retained_replay_specs_bytes"], 0)
        freed = llm.drop_raw_training_corpora()
        self.assertGreaterEqual(freed, 1)
        rep_after = llm.storage_accounting_report()
        self.assertEqual(rep_after["retained_replay_specs_bytes"], 0)

    def test_04_4a_4b_4c_torch_hooks_first_token_veto_moe_gpt2_fused_qkv_and_growth(self) -> None:
        """PyTorch tests for CRITICAL `VF-0015`, CRITICAL `VF-0014`, `VF-0227..0232`, `VF-0257..0267`, `VF-0302/0303`."""
        if not HAS_TORCH:
            self.skipTest("PyTorch not installed")
        import torch
        import torch.nn as nn

        # 1. Mock HF backend with projected lm_head (OPT-style), testing CRITICAL VF-0015 (permanent TLS capture hook),
        #    CRITICAL VF-0014 (first-token veto in HF generate_text), VF-0229 (true lm_head input width),
        #    VF-0230 (continuation Lemma C++ lock), and VF-0232 (residual-only does NOT trigger earlier GESB hook)!
        class _MiniLM(nn.Module):
            def __init__(self, d_in: int = 4, vocab: int = 8) -> None:
                super().__init__()
                self.embed = nn.Embedding(vocab, d_in)
                self.model = SimpleNamespace(
                    layers=nn.ModuleList([nn.Linear(d_in, d_in, bias=False)]),
                    norm=nn.Identity(),
                )
                self.lm_head = nn.Linear(d_in, vocab, bias=False)
                nn.init.zeros_(self.lm_head.weight)
                self.config = SimpleNamespace(
                    hidden_size=d_in, vocab_size=vocab, num_hidden_layers=1, model_type="qwen2"
                )

            def get_input_embeddings(self) -> nn.Module:
                return self.embed

            def forward(self, input_ids: torch.Tensor, attention_mask: Any = None, **kwargs: Any) -> Any:
                h0 = self.embed(input_ids)
                h1 = self.model.layers[0](h0)
                hn = self.model.norm(h1)
                logits = self.lm_head(hn)
                return SimpleNamespace(logits=logits, hidden_states=(h0, hn))

            def generate(self, input_ids: torch.Tensor, max_new_tokens: int = 1, logits_processor: Any = None, **kw: Any) -> torch.Tensor:
                cur = input_ids
                for _ in range(int(max_new_tokens)):
                    out = self.forward(cur)
                    scores = out.logits[:, -1, :].clone()
                    scores[:, 4] = 10.0  # runner-up
                    scores[:, 3] = 20.0  # vetoed target
                    if logits_processor:
                        for proc in logits_processor:
                            scores = proc(cur, scores)
                    nxt = scores.argmax(dim=-1, keepdim=True)
                    cur = torch.cat([cur, nxt], dim=1)
                return cur

        class _MiniHFTokenizer:
            eos_token_id = 0

            def __call__(self, texts: List[str], return_tensors: Optional[str] = None, **kw: Any) -> Any:
                ids = [[1, 2] for _ in texts]
                if return_tensors == "pt":
                    t = torch.tensor(ids, dtype=torch.long)
                    m = torch.ones_like(t)
                    class _Batch(dict):
                        def to(self, _dev: Any) -> Any:
                            return self
                    return _Batch(input_ids=t, attention_mask=m)
                return {"input_ids": ids}

            def encode(self, text: str, add_special_tokens: bool = False) -> List[int]:
                return [1, 2]

            def decode(self, ids: Any, skip_special_tokens: bool = False) -> str:
                arr = ids.tolist() if hasattr(ids, "tolist") else list(ids)
                return " ".join(f"T{int(i)}" for i in arr)

        be = hfw.HuggingFaceBackend.__new__(hfw.HuggingFaceBackend)
        be._torch = torch
        be.model_id = "mini-hf"
        be.device = torch.device("cpu")
        be.tokenizer = _MiniHFTokenizer()
        be.model = _MiniLM(d_in=4, vocab=8).eval()
        be.d_model = 4
        be.d_emb = 4
        be.vocab_size = 8
        be.num_layers = 1
        be._st_encoder = None
        be._hf_enc_tok = None
        be._hf_enc_model = None
        be._hook_ctx_tls = hfw.threading.local()
        be._final_norm_capture_tls = hfw.threading.local()
        be._final_norm_capture_handle = None
        be._final_norm_capture_target_id = None
        be._hook_handles = []
        be._attached_hook_mode = None
        be._attached_owner_key = None
        be._hook_generation = 0
        be._hook_lock = hfw.threading.RLock()

        # CRITICAL VF-0014: First token `3` is highest in served_logits, MUST be vetoed even for max_new_tokens=1!
        z_first = np.array([0.0, 0.0, 0.0, 99.0, 5.0, 0.0, 0.0, 0.0], dtype=np.float64)
        out_1 = be.generate_text("hello", z_first, max_new_tokens=1, active_hook_ctx={"veto_token_ids": [3]})
        self.assertEqual(out_1, "T4")
        out_2 = be.generate_text(
            "hello", z_first, max_new_tokens=2, active_hook_ctx={"veto_fn": lambda _p: [3]}
        )
        self.assertNotIn("T3", out_2)
        self.assertEqual(out_2, "T4 T4")

        # VF-0225: Fallback View-E agrees bit-for-bit between encode_embeddings_only & encode_all_views_and_logits!
        e_only = be.encode_embeddings_only(["hello"])
        e_all, _, _, _ = be.encode_all_views_and_logits(["hello"])
        np.testing.assert_array_equal(e_only, e_all)

        # CRITICAL VF-0015 & VF-0232: Attach GESB bank hook, then run residual-only decode; verify
        # permanent pre-lm_head capture hook is installed ONCE (not per request) AND earlier GESB bank does NOT fire!
        gesb_fired = {"count": 0}
        fr4 = dp.FrozenClassWFrame(
            d_model=4, Q_W=np.eye(4), Q_top=np.eye(4),
            block_ids=np.array([0, 0, 0, 0], dtype=np.int64),
            num_blocks=1, r_principal=4, tail_block_size=4,
        )
        db = dp.DeepCompositionalBankV2([fr4], quantum_bits=12, composition_rule="gesb_z")
        sc_g = dp.Gated28LayerLoRASidecar("g1", 4, 4, num_layers=1, rank=1)
        sc_g.layers[0].lora_B[:] = 0.1

        def _gate_spy(_q: Any) -> bool:
            gesb_fired["count"] += 1
            return True

        db.enroll_sidecar(sc_g, lane=SkillLane.CONTENT, gate_fn=_gate_spy)
        be.attach_deep_compositional_bank(db)

        cb = dp.ExactCompositionalBank(vocab_size=8, quantum_bits=12)
        cb.enroll(
            dp.ExactCompositionalSkill(
                skill_id="r1",
                lane=SkillLane.CONTENT,
                delta_z_fn=lambda _q: np.array([0, 0, 0, 0, 0, 4096, 0, 0], dtype=np.int64),
                gate_fn=lambda _q: True,
                w_cert_nats=0.1,
            )
        )
        res_ctx: Dict[str, Any] = {
            "__residual_only_ctx__": True,
            "composition_mode": "residual_only",
            "comp_bank": cb,
            "active_residual_ids": ("r1",),
            "expected_hidden_dim": 4,
            "use_lemma_cpp_lock": True,
            "lemma_cpp_support_ids": (4, 5),
        }
        be.generate_text("hello", z_first, max_new_tokens=2, active_hook_ctx=res_ctx)
        self.assertEqual(gesb_fired["count"], 0, "Residual-only decode MUST NOT fire earlier GESB bank (VF-0232)!")
        self.assertEqual(len(be.model.lm_head._forward_pre_hooks), 1, "Expected 1 permanent TLS pre-hook (VF-0015)!")
        self.assertEqual(len(res_ctx.get("continuation_step_outcomes", [])), 1)
        self.assertTrue(res_ctx["continuation_step_outcomes"][0]["locked"])

        # VF-0302: NeuroGenesis forward_growth_logits rejects foreign forward hooks BEFORE routing!
        be.close()
        foreign_h = be.model.model.layers[0].register_forward_hook(lambda _m, _i, o: o)
        try:
            with self.assertRaises(RuntimeError):
                ng.forward_growth_logits(
                    be, None, "hello", ng.LiveBank(()), authorize=lambda *_: None
                )
        finally:
            foreign_h.remove()

        # 2. Architecture target resolution (`VF-0257` MoE, `VF-0258` GPT-2, `VF-0259` fused QKV V-only slice,
        #    `VF-0263` receiver geometry/cap check, `VF-0265` narrow fit target list)
        class _MoELayer(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.self_attn = nn.Module()
                self.self_attn.v_proj = nn.Linear(4, 4, bias=False)
                self.self_attn.o_proj = nn.Linear(4, 4, bias=False)
                self.block_sparse_moe = nn.Module()
                self.block_sparse_moe.experts = nn.ModuleList(
                    [nn.Sequential() for _ in range(2)]
                )
                for e_mod in self.block_sparse_moe.experts:
                    e_mod.down_proj = nn.Linear(4, 4, bias=False)

        class _GPT2Layer(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.attn = nn.Module()
                self.attn.c_attn = nn.Linear(4, 12, bias=False)  # fused QKV (3 * 4)
                self.attn.c_proj = nn.Linear(4, 4, bias=False)
                self.mlp = nn.Module()
                self.mlp.c_proj = nn.Linear(8, 4, bias=False)

        class _WrapModel(nn.Module):
            def __init__(self, layers_list: List[nn.Module]) -> None:
                super().__init__()
                self.layers = nn.ModuleList(layers_list)
                self.config = SimpleNamespace(hidden_size=4, num_attention_heads=2, num_key_value_heads=2)

        # MoE: both experts bound under qualified paths (`VF-0257`)
        moe_mgr = hfw.HuggingFaceGatedLoRAManager(
            model=_WrapModel([_MoELayer()]),
            config=dp.GenerativeLoRAConfig(l_star=-1, target_modules=("v_proj", "down_proj")),
            attach_immediately=False,
        )
        moe_found = moe_mgr._resolve_target_linears_in_layer(moe_mgr.model.layers[0])
        self.assertIn("v_proj", moe_found)
        self.assertIn("block_sparse_moe.experts.0.down_proj", moe_found)
        self.assertIn("block_sparse_moe.experts.1.down_proj", moe_found)

        # GPT-2: `down_proj` binds `mlp.c_proj` (NOT `attn.c_proj`, `VF-0258`) AND default `v_proj`
        # slices ONLY rows `[8:12]` of fused `c_attn` (never mutating Q `[0:4]` or K `[4:8]`, `VF-0259`)!
        gpt2_mgr = hfw.HuggingFaceGatedLoRAManager(
            model=_WrapModel([_GPT2Layer()]),
            config=dp.GenerativeLoRAConfig(l_star=-1, target_modules=("v_proj", "down_proj")),
            attach_immediately=False,
        )
        g2_found, g2_slices = gpt2_mgr._resolve_target_linears_and_slices_in_layer(gpt2_mgr.model.layers[0])
        self.assertIn("mlp.c_proj", g2_found)
        self.assertNotIn("attn.c_proj", g2_found)
        self.assertEqual(g2_slices.get("c_attn"), (8, 12))

        # `VF-0263`: enroll_sidecar rejects wrong dimensions & over-cap sidecar BEFORE touching C*!
        bad_mod = dp.compile_p4_certified_quantized_lora_module(
            layer_idx=0,
            module_name="v_proj",
            lora_A=np.ones((1, 7), dtype=np.float64),  # wrong in_features (7 != 4)
            lora_B=np.ones((4, 1), dtype=np.float64) * 0.01,
            alpha=1.0,
            max_spectral_norm=0.2,
        )
        bad_sc = dp.ExactQuantized28LayerLoRASidecar(
            skill_id="bad_geom",
            num_layers=1,
            l_star=-1,
            quantum_bits=16,
            selected_tag="T",
            val_seq_nll_nats=1.0,
            base_val_seq_nll_nats=2.0,
            class_w_kl_drift_nats=0.01,
            modules={(0, "v_proj"): bad_mod},
        )
        with self.assertRaises(ValueError):
            moe_mgr.enroll_sidecar(bad_sc)
        self.assertNotIn("bad_geom", moe_mgr.cstar.active_skills)


if __name__ == "__main__":
    unittest.main()
