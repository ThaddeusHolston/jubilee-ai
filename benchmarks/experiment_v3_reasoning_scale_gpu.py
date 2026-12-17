"""V3-A08. Default fixture path is entirely local. Live mode requires an explicit flag."""
from __future__ import annotations
import argparse
import hashlib
import json
import math
import os
import re
import string
import sys
import time
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from jubilee_ai.foundation_arch_v3 import Factors, compose, require
from jubilee_ai.data_plane import (compute_subspace_coherence_mu, dare_merging_contrast,
                                   ties_merging_contrast)
from jubilee_ai.lemma_cpp import support_split

HERE = Path(__file__).resolve().parent
ENGINE = Path(os.environ.get("JUBILEE_ENGINE", str(Path(__file__).resolve().parents[1])))
sys.path.insert(0, str(ENGINE / "benchmarks"))
import _olora_15task_loader as olora

MODELS = ("Qwen/Qwen2.5-7B-Instruct", "NousResearch/Meta-Llama-3.1-8B-Instruct")
SUITES = ("MMLU", "GSM8K", "ARC-Challenge", "HellaSwag", "HumanEval")
SOURCES = (("cais/mmlu", "all", "test"), ("openai/gsm8k", "main", "test"),
           ("allenai/ai2_arc", "ARC-Challenge", "test"),
           ("Rowan/hellaswag", None, "validation"), ("openai/openai_humaneval", None, "test"))
TASKS = tuple(olora.TASK_ORDERS[1])
KS = (2, 3, 5, 10, 25, 50)
METHODS = ("gesb", "add", "ties", "dare")
SLUG = "v3_a08_foundation_scale_reasoning_retention"
LETTERS = string.ascii_uppercase[:14]
def digest(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def encode(o):
    return json.dumps(o, ensure_ascii=False, sort_keys=True, allow_nan=False, separators=(",", ":"))


def engine_hash():
    from jubilee_ai.silicon import compute_engine_source_tree_sha256
    return compute_engine_source_tree_sha256()


TREE = os.environ.get("JUBILEE_EXPECTED_TREE_SHA256") or engine_hash()


def mc(text, opts, index):
    require(2 <= len(opts) <= len(LETTERS) and 0 <= index < len(opts), "invalid options")
    prompt = text + "\n" + "\n".join(f"{c}. {t.strip()}" for c, t in zip(LETTERS, opts))
    return dict(prompt=prompt + "\nAnswer with one letter:", n=len(opts), gold=LETTERS[index])


def numeric(s):
    hits = re.findall(r"(?<![\d.])-?\d+(?:\.\d+)?", s.replace(",", "").split("####")[-1])
    if not hits:
        return None
    from decimal import Decimal
    return str(Decimal(hits[-1]).normalize())


def item(name, row, i):
    if name == "MMLU":
        q = mc(row["question"], row["choices"], int(row["answer"]))
    elif name == "ARC-Challenge":
        ch = row["choices"]
        q = mc(row["question"], ch["text"], list(ch["label"]).index(row["answerKey"]))
    elif name == "HellaSwag":
        q = mc("Choose the most plausible continuation.\n" + row["ctx"],
               row["endings"], int(row["label"]))
    elif name == "GSM8K":
        q = dict(prompt=row["question"] + "\nShow your work. End with #### followed by the number.\n",
                 n=0, gold=numeric(row["answer"]))
        require(q["gold"] is not None, "missing numeric answer")
    else:
        q = dict(prompt=row["prompt"], n=0, gold="pass", test=row["test"],
                 entry=row["entry_point"])
    return dict(q, suite=name, id=f"{name}/{i}", source_id=str(row.get("task_id", row.get("id", i))))


def general(load, cap):
    items, versions = [], {}
    for name, (repo, subset, split) in zip(SUITES, SOURCES):
        ds = load(repo, subset, split=split)
        versions[name] = [repo, subset, split, getattr(ds, "_fingerprint", None), len(ds)]
        count = len(ds) if cap == 0 else min(len(ds), cap)
        require(count > 0, "empty split")
        items.extend(item(name, ds[i], i) for i in range(count))
    return items, versions


def fixture_load(repo, subset, split):
    rows = [dict(question="Question", choices=["a","b","c","d"], answer=1),
            dict(question="Two plus one?", answer="#### 3"),
            dict(question="Which?", choices=dict(label=["1","2","3"], text=["x","y","z"]), answerKey="2"),
            dict(ctx="At the lake", endings=["a","b","c","d"], label="0"),
            dict(prompt="def f():\n", test="def check(fn):\n    return fn()", entry_point="f")]
    r = rows[SOURCES.index((repo, subset, split))]
    key = "ctx" if "ctx" in r else ("prompt" if "prompt" in r else "question")
    return [dict(r, **{key: tag + r[key]}) for tag in ("related ", "unseen ")]


def skills():
    extra = [(t, j) for t in TASKS if len(olora.TASK_SPECS[t]["verbalizers"]) > 2
             for j in range(len(olora.TASK_SPECS[t]["verbalizers"]))]
    return [(t, None) for t in TASKS] + extra[:35]


def specialist(t, j, pair):
    s, label = pair
    verbs = olora.TASK_SPECS[t]["verbalizers"]
    require(0 <= label < len(verbs), "invalid task label")
    if j is not None:
        s += f"\nIs the correct class {verbs[j].strip()}?"
        verbs, label = ["No", "Yes"], int(label == j)
    return mc(s, verbs, label)


def read_tasks(live, seed):
    if live:
        cfg = olora.ExperimentA2V2Config(mode="gpu", profile="full", seed=seed,
                                         allow_synthetic_fallback=False)
        cfg.apply_mode_defaults()
        raw, _, _, _, failed = olora.load_real_15task_texts(cfg)
        require(not failed, "no fallback permitted")
    else:
        raw = {}
        for t in TASKS:
            n = len(olora.TASK_SPECS[t]["verbalizers"])
            raw[t] = {"repo_source": "fixture", **{
                k: [(f"related {t} {k} {i}", i % n) for i in range(count)]
                for k, count in (("train", 2*n), ("val", 2), ("test", 3))}}
    require(set(raw) == set(TASKS), "task coverage")
    norm = lambda x: " ".join(x.lower().split())
    held = {norm(p) for d in raw.values() for p, _ in d["test"]}
    for t, d in raw.items():
        require(d["train"] and d["val"] and d["test"] and
                not any(norm(p) in held for p, _ in d["train"] + d["val"]), "split or leakage")
        require(not live or (len(d["test"]) >= 20 and len(d["train"]) >= 40 and
                            d["repo_source"] != "fixture"), "short task or fixture")
    return raw


class TinyTokenizer:
    eos_token_id = 31
    def encode(self, text, add_special_tokens=True):
        if not add_special_tokens and len(text) == 2:
            return [LETTERS.index(text[1]) + 1]
        return [16 if "unseen " in text else 17,
                18 + int(digest(text)[:6], 16) % 11]
    def decode(self, ids, **kwargs):
        return "3" if ids else ""


def load_model(model_id, live, nf4):
    import torch
    if live:
        import transformers as tr
        require(torch.cuda.is_available() and torch.cuda.is_bf16_supported(), "BF16 CUDA required")
        opts = dict(device_map="auto", torch_dtype=torch.bfloat16, attn_implementation="sdpa",
                    trust_remote_code=False)
        if nf4:
            opts["quantization_config"] = tr.BitsAndBytesConfig(
                load_in_4bit=True, bnb_4bit_quant_type="nf4", bnb_4bit_compute_dtype=torch.bfloat16)
        tok = tr.AutoTokenizer.from_pretrained(model_id, trust_remote_code=False)
        m = tr.AutoModelForCausalLM.from_pretrained(model_id, **opts)
        require(all(p.device.type == "cuda" for p in m.parameters()), "CPU/disk spill")
        return m.eval().requires_grad_(False), tok

    class Body(torch.nn.Module):
        def forward(self, input_ids, past_key_values=None, use_cache=False):
            x = torch.nn.functional.one_hot(input_ids, 32).float().cumsum(1)
            x[..., 16:18] *= 12
            return SimpleNamespace(last_hidden_state=x, past_key_values=1 if use_cache else None)

    class Tiny(torch.nn.Module):
        def __init__(self):
            super().__init__()
            self.model, self.lm_head = Body(), torch.nn.Linear(32, 32, bias=False)
            self.config = SimpleNamespace(max_position_embeddings=65536)
        def get_input_embeddings(self):
            return self.lm_head
    return Tiny().eval().requires_grad_(False), TinyTokenizer()


def unit(x):
    norm = np.linalg.norm(x, axis=-1, keepdims=True)
    require(np.isfinite(norm).all() and np.all(norm > 0), "undefined direction")
    return x / norm


class Decoder:
    """Shared prefill and incremental path. No cross-request KV reuse."""
    def __init__(self, m, tok, live):
        import torch
        self.m, self.tok, self.live = m, tok, live
        self.device = m.get_input_embeddings().weight.device
        letters = [tok.encode(" " + c, add_special_tokens=False) for c in LETTERS]
        require(all(len(z) == 1 for z in letters) and len(set(z[0] for z in letters)) == 14,
                "need 14 distinct letter tokens")
        self.ids = [z[0] for z in letters]
        eos = getattr(getattr(m, "generation_config", None), "eos_token_id", tok.eos_token_id)
        self.stop = set(eos if isinstance(eos, list) else [eos])
        self.stats = Counter()
        self.torch = torch

    def tokens(self, text):
        return self.tok.encode(text, add_special_tokens=True)

    def forward(self, tokens, positions=(-1,), cache=False, past=None, support_only=False):
        torch = self.torch
        require(tokens and len(tokens) <= self.m.config.max_position_embeddings, "context overflow")
        self.stats["decode" if past is not None else "prefill"] += 1
        self.stats["tokens"] += len(tokens)
        with torch.inference_mode():
            out = self.m.model(input_ids=torch.tensor([tokens], device=self.device),
                               use_cache=cache, past_key_values=past)
            h = out.last_hidden_state[0, list(positions)].to(self.m.lm_head.weight.device)
            y = self.m.lm_head(h).float()
            if support_only:
                y = y[:, self.ids]
            y = y.cpu().numpy()
            x = unit(h.float().cpu().numpy().astype(np.float64))
        require(np.isfinite(y).all(), "nonfinite base")
        return x, y, out.past_key_values if cache else None

    def features(self, rows):
        h, z = [], []
        for q in rows:
            x, logits, _ = self.forward(self.tokens(q["prompt"]), support_only=True)
            h.append(x[0])
            z.append(logits[0])
        return np.stack(h), np.stack(z)


class Bank:
    def __init__(self, threshold):
        self.threshold, self.live, self.edits = threshold, {}, []

    def add(self, sid, factor, center):
        require(sid not in self.live, "duplicate")
        self.live[sid] = (factor, center)
        self.edits.append(["add", sid, digest(factor.a.tobytes()+factor.b.tobytes()+center.tobytes())])

    def excise(self, sid):
        del self.live[sid]
        self.edits.append(["excise", sid])

    def route(self, x):
        if not self.live:
            return [], None
        score, sid = max((float(x @ c), key) for key, (_, c) in self.live.items())
        return ([sid] if score >= self.threshold else []), score

    def apply(self, h, logits, ids):
        if not ids:
            return logits
        d = compose({i: self.live[i][0](h) for i in ids})[0]
        y, _ = support_split(np.r_[logits.astype(np.float64), 0.0], list(range(14)),
                             d, lock=True, strict_lock=True)
        # Dummy outside coordinate. Shift is computed only from the edit support.
        y = y[:-1].astype("<f4")
        require(np.isfinite(y).all(), "FP32 overflow")
        return y


def fit(x, z, labels, n):
    """Train a rank <= 4 sparse LM-head LoRA on the frozen unit hidden representation."""
    require(len(set(labels)) >= 2, "degenerate training set")
    target = np.eye(n)[labels] * 6.
    resid = target - z[:, :n].astype(np.float64)
    resid -= resid.mean(1, keepdims=True)
    coef = x.T @ np.linalg.solve(x @ x.T + .05 * np.eye(len(x)), resid)
    u, s, v = np.linalg.svd(coef, full_matrices=False)
    r = min(4, n)
    b = np.zeros((r, len(LETTERS)))
    b[:, :n] = s[:r, None] * v[:r]
    return Factors(u[:, :r], b), unit(x.mean(0))


def score_task(bank, features, q):
    h, z = features
    ids, score = bank.route(h)
    y = bank.apply(h, z, ids)
    pred = LETTERS[int(np.argmax(y[:q["n"]]))]
    return dict(mask=ids, score=score, pred=pred, correct=pred == q["gold"], logits=y.tolist())


def trace(dec, bank, q, judge, limit):
    tokens = dec.tokens(q["prompt"])
    multi = not q["n"]
    require(not multi or len(tokens)+limit <= dec.m.config.max_position_embeddings, "generation overflow")
    history, produced, past = [], [], None
    for j in range(limit if multi else 1):
        x, y, past = dec.forward(tokens, cache=multi, past=past)
        z, h = y[0], x[0]
        if j == 0:
            ids, score = bank.route(h)
        z[dec.ids] = bank.apply(h, z[dec.ids], ids)
        picked = int(z.argmax()) if multi else dec.ids[int(z[dec.ids[:q["n"]]].argmax())]
        history.append([picked, digest(z.astype("<f4", copy=False).tobytes()), z[dec.ids].tolist(),
                        float(z[picked])])
        if picked in dec.stop:
            break
        produced.append(picked)
        tokens = [picked]
    if multi:
        answer = dec.tok.decode(produced, skip_special_tokens=True, clean_up_tokenization_spaces=False)
        if q["suite"] == "HumanEval":
            result = judge(q, answer)
            require(result in ("pass", "fail", "timeout"), "judge unavailable")
        else:
            result = numeric(answer)
    else:
        answer = result = LETTERS[dec.ids.index(picked)]
    return dict(mask=ids, score=score, pred=result, text=answer, correct=result == q["gold"],
                steps=history)


def train(dec, raw, bank, records, count, checkpoint):
    tests, meta, trained = {}, {}, {}
    for s, (tid, label) in enumerate(skills()[:count], 1):
        sid = tid if label is None else f"{tid}.{label}"
        task = raw[tid]
        examples = [specialist(tid, label, p) for p in task["train"]]
        x, z = dec.features(examples)
        factor, center = fit(x, z, [LETTERS.index(a["gold"]) for a in examples], examples[0]["n"])
        trained[sid] = factor, center
        bank.add(sid, factor, center)
        meta[sid] = dict(source=task["repo_source"], train=len(examples), n=examples[0]["n"],
                         train_sha=digest(encode(examples)), val=len(task["val"]), test=len(task["test"]),
                         bytes=factor.a.nbytes + factor.b.nbytes + center.nbytes, rank=factor.b.shape[0])
        if s > 15:
            continue
        rows = [specialist(tid, None, p) for p in task["test"]]
        x, z = dec.features(rows)
        tests[tid] = list(zip(rows, x, z))
        for t, probes in tests.items():
            for i, (q, h, logits) in enumerate(probes):
                k = f"{t}/{i}"
                if k not in records:
                    records[k] = dict(task=t, id=k, gold=q["gold"], n=q["n"],
                                      prompt_sha=digest(q["prompt"]), stages={},
                                      base=score_task(Bank(1.), (h, logits), q))
                records[k]["stages"][str(s)] = score_task(bank, (h, logits), q)
        if s == 15:
            checkpoint('15')
    return meta, trained


def compound(dec, raw, trained, reps, seed):
    """One causal prompt, K scored positions, all K adapters open at every position."""
    rows = []
    for k in KS:
        keys = list(trained)[:k]
        factors = [trained[s][0] for s in keys]
        weights = [f.a @ f.b for f in factors]
        mu = min(compute_subspace_coherence_mu(a.b.T, b.b.T)
                 for i, a in enumerate(factors) for b in factors[:i])
        merges = dict(add=np.sum(weights, axis=0), ties=ties_merging_contrast(weights)[1],
                      dare=dare_merging_contrast(weights, seed=seed))
        for r in range(reps):
            prompts, pos, tokens, gold, ns, picked = [], [], [], [], [], []
            used = Counter()
            for t, j in skills()[:k]:
                test = raw[t]["test"]
                idx = (r + used[t]) % len(test)
                used[t] += 1
                q = specialist(t, j, test[idx])
                picked.append(f"{t}/{idx}")
                prompts.append(q["prompt"])
                seg = dec.tokens(q["prompt"]) if not tokens else dec.tok.encode(
                    "\n\n" + q["prompt"], add_special_tokens=False)
                tokens.extend(seg)
                pos.append(len(tokens)-1)
                gold.append(q["gold"])
                ns.append(q["n"])
            x, z, _ = dec.forward(tokens, positions=pos, support_only=True)
            deltas = {m: x @ w for m, w in merges.items()}
            deltas["gesb"] = compose({s: f(x) for s, f in zip(keys, factors)})[0]
            outcomes = {}
            for m in ("base", *METHODS):
                logits = (z + deltas.get(m, 0)).astype("<f4")
                pred = [LETTERS[int(v[:n].argmax())] for v, n in zip(logits, ns)]
                outcomes[m] = dict(pred=pred, joint=pred == gold, logits=logits.tolist())
            rows.append(dict(k=k, rep=r, mask=keys, gold=gold, n=ns, positions=pos, items=picked,
                             tokens_sha=digest(encode(tokens)), mu_min=mu, outcomes=outcomes,
                             merged_bytes={m: w.nbytes for m,w in merges.items()}))
    return rows


def mean(a):
    return sum(a) / len(a) if a else None


def metrics(r):
    stats = {}
    for suite in SUITES:
        items = [q for q in r["general"] if q["suite"] == suite]
        for stage in ("15", "50", "recovered"):
            cells = {}
            for name in ("all", "base_route", "false_positive"):
                pairs = [(q["base"], q[stage]) for q in items
                         if name == "all" or bool(q[stage]["mask"]) == (name == "false_positive")]
                n = len(pairs)
                losses = sum(a["correct"] and not b["correct"] for a,b in pairs)
                gains = sum(b["correct"] and not a["correct"] for a,b in pairs)
                cells[name] = dict(n=n, before=mean([a["correct"] for a,b in pairs]),
                                   after=mean([b["correct"] for a,b in pairs]),
                                   losses=losses, gains=gains, drop=(losses-gains)/n if n else None,
                                   changed=sum(a["steps"] != b["steps"] for a,b in pairs))
            cells["beta"] = cells["false_positive"]["n"] / len(items)
            stats[suite + "/" + stage] = cells
    matrix = {}
    for i, t in enumerate(TASKS, 1):
        items = [v for v in r["tasks"].values() if v["task"] == t]
        matrix[t] = {"base": mean([v["base"]["correct"] for v in items])}
        for s in range(i, 16):
            matrix[t][str(s)] = mean([v["stages"][str(s)]["correct"] for v in items])
    kc = {}
    for k in KS:
        rows = [c for c in r["composition"] if c["k"] == k]
        rates = {m: mean([c["outcomes"][m]["joint"] for c in rows]) for m in ("base", *METHODS)}
        gap = rates["gesb"] - max(rates[m] for m in METHODS[1:])
        kc[str(k)] = dict(joint=rates, gap=gap, mu_min=rows[0]["mu_min"],
                          eligible=rows[0]["mu_min"] >= .3,
                          meets_bars=rows[0]["mu_min"] >= .3 and rates["gesb"] >= .9 and gap >= .1-1e-12)
    return dict(general=stats, matrix=matrix, composition=kc,
                final_macro=mean([v["15"] for v in matrix.values()]),
                bwt=mean([matrix[t]["15"]-matrix[t][str(i)] for i,t in enumerate(TASKS[:-1], 1)]))


def validate(r):
    require(r["schema"] == "V3-A08/1" and r["model"] in MODELS and r["engine"] == TREE, "identity")
    require(r["mode"] in ("fixture","gpu") and r["live"] is (r["mode"] == "gpu"), "mode")
    require(r["tag"] == ("[UNMEASURED - ABSTAIN]" if r["live"] else "[EMPIRICAL CPU]"), "tag")
    require(len(set(r["support"])) == 14 and r["base_bytes"] > 0 and
            r["adapter_bytes"] == sum(d["bytes"] for d in r["training"].values()), "storage")
    for suite in SUITES:
        size = r["versions"][suite][-1]
        require(r["counts"][suite] == (min(size,r["cap"]) if r["cap"] else size), "split count")
    keys = [t if j is None else f"{t}.{j}" for t,j in skills()]
    require(len(set(keys)) == 50 and set(keys) == set(r["training"]), "skills")
    require([(e[0], e[1]) for e in r["edits"]] ==
            [("add",k) for k in keys] + [("excise",k) for k in reversed(keys)], "edit trace")
    expected = {f"{name}/{i}" for name in SUITES for i in range(r["counts"][name])}
    require(all(r["counts"][n] > 0 for n in SUITES) and len(expected) == len(r["general"])
            and expected == {q["id"] for q in r["general"]}, "missing pair")
    def mask(record, k):
        ids, score = record["mask"], record["score"]
        require(isinstance(ids,list) and len(ids) <= 1 and set(ids) <= set(keys[:k]), "mask")
        require((score is None) if not k else (isinstance(score, float) and
                (score >= r["threshold"]) == bool(ids)), "gate")
    def vec(v):
        require(len(v) == 14 and all(type(x) is float and math.isfinite(x) for x in v), "logits")
    for q in r["general"]:
        require(q["id"].split("/")[0] == q["suite"] and q["base"] == q["recovered"], "recovery")
        for stage,k in (("base",0), ("15",15), ("50",50), ("recovered",0)):
            a = q[stage]
            mask(a, k)
            require(a["correct"] is (a["pred"] == q["gold"]) and a["steps"], "outcome")
            for token, sha, z, picked in a["steps"]:
                vec(z)
                require(type(token) is int and re.fullmatch("[a-f0-9]{64}",sha) and
                        math.isfinite(picked), "step")
            if q["n"]:
                winner = int(np.argmax(a["steps"][0][2][:q["n"]]))
                require(len(a["steps"]) == 1 and LETTERS[winner] == a["pred"] and
                        a["steps"][0][0] == r["support"][winner], "choice")
            elif q["suite"] == "GSM8K":
                require(numeric(a["text"]) == a["pred"], "number")
            else:
                require(a["pred"] in ("pass","fail","timeout"), "code result")
            if not a["mask"]:
                require(all(a[key] == q["base"][key] for key in ("steps","pred","text")), "off drift")
    expected = {f"{t}/{i}" for t in TASKS for i in range(r["training"][t]["test"])}
    require(set(r["tasks"]) == expected, "task coverage")
    for key, v in r["tasks"].items():
        require(v["id"] == key and v["task"] == key.split("/")[0], "task id")
        require(set(v["stages"]) == {str(i) for i in range(TASKS.index(v["task"])+1,16)}, "stages")
        for s,a in [("0",v["base"]), *v["stages"].items()]:
            mask(a, int(s))
            vec(a["logits"])
            require(a["pred"] == LETTERS[int(np.argmax(a["logits"][:v["n"]]))] and
                    a["correct"] is (a["pred"] == v["gold"]), "task outcome")
            if not a["mask"]:
                require(a["logits"] == v["base"]["logits"], "task drift")
    require(r["reps"] > 0 and len(r["composition"]) == len(KS)*r["reps"] and
            {(v["k"],v["rep"]) for v in r["composition"]} ==
            {(k,i) for k in KS for i in range(r["reps"])}, "K coverage")
    for c in r["composition"]:
        k = c["k"]
        require(c["mask"] == keys[:k] and len(c["gold"]) == k == len(c["positions"]) and
                0 <= c["mu_min"] <= 1 and set(c["outcomes"]) == {"base", *METHODS}, "joint")
        for a in c["outcomes"].values():
            require(len(a["logits"]) == k == len(c["n"]), "K rows")
            for row in a["logits"]:
                vec(row)
            require(a["pred"] == [LETTERS[int(np.argmax(z[:n]))] for z,n in zip(a["logits"],c["n"])]
                    and a["joint"] is (a["pred"] == c["gold"]), "joint scores")
    require(r["metrics"] == metrics(r), "stale aggregates")
    for v in r["metrics"]["general"].values():
        require(v["all"]["losses"] <= v["false_positive"]["n"], "retention violation")
    require(all(re.fullmatch("[a-f0-9]{64}",e[2]) for e in r["edits"][:50]), "edit hash")
    encode(r)
    return r


def run(model_id, live=False, seed=42, cap=0, reps=20, threshold=.98, nf4=False, judge=None):
    import torch
    start = time.perf_counter()
    require(engine_hash() == TREE and model_id in MODELS, "unexpected engine/model")
    require(-1 <= threshold <= 1 and 0 <= cap and 1 <= reps <= 100 and 0 <= seed < 2**31,
            "invalid configuration")
    require(not nf4 or live, "no simulated NF4 scores")
    if live:
        require(callable(judge), "live HumanEval requires isolated grader, use Modal entry")
        from datasets import load_dataset
        torch.cuda.init()
        torch.backends.cuda.enable_flash_sdp(False)
        torch.backends.cuda.enable_mem_efficient_sdp(False)
        torch.backends.cuda.enable_math_sdp(True)
        for device in range(torch.cuda.device_count()):
            _init_t = torch.empty(1, device=f"cuda:{device}")
            del _init_t
            torch.cuda.reset_peak_memory_stats(device)
    else:
        load_dataset = fixture_load
        judge = lambda q, answer: "pass" if answer else "fail"
    torch.random.default_generator.manual_seed(seed)
    if live:
        torch.cuda.manual_seed_all(seed)
    torch.use_deterministic_algorithms(True)
    items, versions = general(load_dataset, cap)
    raw = read_tasks(live, seed)
    norm = lambda s: " ".join(s.lower().split())
    general_keys = {norm(q["prompt"]) for q in items}
    for t,j in skills():
        require(all(norm(specialist(t,j,p)["prompt"]) not in general_keys for p in raw[t]["train"]),
                "direct general leakage")
    m, tok = load_model(model_id, live, nf4)
    dec, bank = Decoder(m, tok, live), Bank(threshold)
    records = [dict(id=q["id"], suite=q["suite"], source_id=q["source_id"], n=q["n"],
                    gold=q["gold"], prompt_sha=digest(q["prompt"]), item_sha=digest(encode(q))) for q in items]
    grades = {}
    def grade(q, answer):
        key = (q["id"], digest(answer))
        if key not in grades:
            grades[key] = judge(q, answer)
        return grades[key]
    def checkpoint(name):
        for record,q in zip(records, items):
            record[name] = trace(dec, bank, q, grade, 384 if live else 3)
    checkpoint("base")
    tasks = {}
    training, trained = train(dec, raw, bank, tasks, 50, checkpoint)
    checkpoint("50")
    joint = compound(dec, raw, trained, reps, seed)
    for key in reversed(list(bank.live)):
        bank.excise(key)
    checkpoint("recovered")
    import importlib.metadata as md
    r = dict(schema="V3-A08/1", model=model_id, mode="gpu" if live else "fixture", live=live,
             tag="[UNMEASURED - ABSTAIN]" if live else "[EMPIRICAL CPU]",
             revision=getattr(m.config, "_commit_hash", None), versions=versions, seed=seed,
             packages={p:md.version(p) for p in (["torch","numpy","transformers","datasets",
                      "accelerate"] if live else ["torch","numpy"])},
             engine=engine_hash(), threshold=threshold, cap=cap, reps=reps, nf4=nf4,
             support=dec.ids, counts=dict(Counter(q["suite"] for q in items)), edits=bank.edits,
             general=records, training=training, tasks=tasks, composition=joint,
             graph=dict(dec.stats), replay_hist={"0":len(records)*4}, block_hist={"14":sum(
                 len(a["steps"]) for v in records for a in (v["15"],v["50"]) if a["mask"])},
             device=[torch.cuda.get_device_name(i) for i in range(torch.cuda.device_count())] if live else ["cpu"],
             peak=[torch.cuda.max_memory_allocated(i) for i in range(torch.cuda.device_count())] if live else [],
             base_bytes=sum(p.numel()*p.element_size() for p in m.parameters()),
             adapter_bytes=sum(t["bytes"] for t in training.values()), elapsed_s=time.perf_counter()-start,
             sources={p.name:digest(p.read_bytes()) for p in
                      [Path(__file__),ENGINE/"src"/"jubilee_ai"/"foundation_arch_v3.py",Path(olora.__file__)]})
    r["metrics"] = metrics(r)
    try:
        return validate(r)
    except (ValueError, KeyError, TypeError, IndexError):
        if live and os.getenv("A08_REJECTED"):
            with Path(os.environ["A08_REJECTED"]).open("x", encoding="utf-8") as f:
                json.dump(r,f,allow_nan=False)
        raise


def save(r, folder):
    p = folder / f"{r['mode']}-{MODELS.index(r['model'])}-{r['seed']}.json"
    with p.open("x", encoding="utf-8") as handle:
        json.dump(validate(r), handle, allow_nan=False, ensure_ascii=False, separators=(",",":"))
    with p.open(encoding="utf-8") as handle:
        validate(json.load(handle))
    return p


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--model", choices=(*MODELS, "both"), default="both")
    p.add_argument("--seed", type=int, default=42)
    p.add_argument("--cap", type=int, default=0, help="first N per suite, zero for all")
    p.add_argument("--reps", type=int, default=2)
    p.add_argument("--threshold", type=float, default=.98)
    p.add_argument("--save", action="store_true")
    p.add_argument("--dry-run", action="store_true", help="local fixture path (default)")
    return p


def main(argv=None):
    args = parser().parse_args(argv)
    for name in MODELS if args.model == "both" else [args.model]:
        receipt = run(name, seed=args.seed, cap=args.cap, reps=args.reps, threshold=args.threshold)
        if args.save:
            save(receipt, HERE)
        print("[EMPIRICAL CPU]", name, "fixture pairs", len(receipt["general"]),
              "tasks",len(receipt["tasks"]), "joint",len(receipt["composition"]), "schema OK")


if __name__ == "__main__":
    main()
