"""Run Sprint 7 Prompt 2 (Adversarial Cross-Examination Gate) on Claude Fable 5.2 Max.

Configured to the absolute maximum official Anthropic API limits for `claude-fable-5-2`:
  - Model ID:          `claude-fable-5-2` (1M context window)
  - Max output tokens: `128000` (absolute ceiling; internal thinking tokens count toward this cap)
  - Adaptive thinking: `{"type": "adaptive", "display": "summarized"}` (legacy `budget_tokens` is
                       rejected with HTTP 400 on 5-series models)
  - Effort level:      `output_config: {"effort": "max"}` (unconstrained deepest reasoning)
  - Transport:         Native Server-Sent Events (`stream: true`) over pure Python stdlib
                       `urllib.request` — zero external packages, zero SDK version mismatch,
                       required for `max_tokens=128000`, with live incremental output saving.

Assembles:
  1. `META_SYNTHESIS_BUNDLE.md` (all 20 Lean 4.36.0 modules + Wave 1-4 live A100 receipts)
  2. `JubileeGrandMetaUnification.lean` (candidate Sprint-7 pure-Init master kernel)
  3. `SPRINT7_META_UNIFICATION_REPORT.md` (first-pass pattern-mining report)
  4. Optional `--astra-output <file>` (GPT-6.3 Astra Prompt 1 response to cross-examine)
  5. `PROMPT_2_FABLE_ADVERSARIAL_CROSS_EXAM.md` (hostile red-team instructions)

Reads `ANTHROPIC_API_KEY` strictly from the environment — never hardcode secrets!

Usage (PowerShell):
    $env:ANTHROPIC_API_KEY = "sk-ant-..."
    python -B research/sprint7_meta_unification/run_claude_cross_exam.py
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import sys
import time
import urllib.error
import urllib.request
from typing import Any

SPRINT7_DIR = pathlib.Path(__file__).resolve().parent
API_URL = "https://api.anthropic.com/v1/messages"
ANTHROPIC_VERSION = "2023-06-01"

FABLE_5_2_MODEL = "claude-fable-5-2"
FABLE_5_2_MAX_OUTPUT_TOKENS = 128_000
VALID_EFFORTS = ("low", "medium", "high", "xhigh", "max")
VALID_DISPLAYS = ("summarized", "omitted", "updates")


def extract_prompt_block(md_path: pathlib.Path) -> str:
    """Extract the fenced prompt block from `PROMPT_2_FABLE_ADVERSARIAL_CROSS_EXAM.md`."""
    raw = md_path.read_text(encoding="utf-8")
    m = re.search(r"```(?:text|markdown)?\r?\n(.*?)\r?\n```", raw, flags=re.S)
    return m.group(1).strip() if m else raw.strip()


def build_messages_payload(
    *,
    model: str,
    max_tokens: int,
    effort: str,
    thinking_display: str,
    astra_output_paths: list[pathlib.Path],
    prior_thinking_path: pathlib.Path | None = None,
) -> dict[str, Any]:
    prompt_text = extract_prompt_block(SPRINT7_DIR / "PROMPT_2_FABLE_ADVERSARIAL_CROSS_EXAM.md")
    lean_text = (SPRINT7_DIR / "JubileeGrandMetaUnification.lean").read_text(encoding="utf-8")
    report_text = (SPRINT7_DIR / "SPRINT7_META_UNIFICATION_REPORT.md").read_text(encoding="utf-8")
    bundle_text = (SPRINT7_DIR / "META_SYNTHESIS_BUNDLE.md").read_text(encoding="utf-8")

    # Ephemeral prompt caching on the static context bundle cuts repeat-run input cost ~90%
    content_blocks: list[dict[str, Any]] = [
        {
            "type": "text",
            "text": (
                "### ATTACHED FILE 1: `META_SYNTHESIS_BUNDLE.md`\n\n"
                f"{bundle_text}\n\n"
                "### ATTACHED FILE 2: `JubileeGrandMetaUnification.lean`\n\n"
                f"```lean\n{lean_text}\n```\n\n"
                "### ATTACHED FILE 3: `SPRINT7_META_UNIFICATION_REPORT.md`\n\n"
                f"{report_text}"
            ),
            "cache_control": {"type": "ephemeral"},
        }
    ]

    if astra_output_paths:
        astra_chunks: list[str] = []
        for idx, ap in enumerate(astra_output_paths, start=4):
            raw = ap.read_text(encoding="utf-8")
            fence = "lean" if ap.suffix == ".lean" else ("python" if ap.suffix == ".py" else "")
            body = f"```{fence}\n{raw}\n```" if fence else raw
            astra_chunks.append(f"### ATTACHED FILE {idx}: GPT-6.3 ASTRA DELIVERABLE (`{ap.name}`)\n\n{body}")
        content_blocks.append(
            {
                "type": "text",
                "text": "\n\n".join(astra_chunks),
                "cache_control": {"type": "ephemeral"},
            }
        )
    else:
        content_blocks.append(
            {
                "type": "text",
                "text": (
                    "NOTE: No external GPT-6.3 Astra output file was attached for this run. "
                    "Execute Attacks 1, 2, 3, 5, and 6 ruthlessly against `JubileeGrandMetaUnification.lean`, "
                    "`SPRINT7_META_UNIFICATION_REPORT.md`, and `META_SYNTHESIS_BUNDLE.md` directly."
                ),
            }
        )

    if prior_thinking_path is not None:
        prior_text = prior_thinking_path.read_text(encoding="utf-8")
        content_blocks.append(
            {
                "type": "text",
                "text": (
                    f"### PRIOR AUDIT WORKPAD (`{prior_thinking_path.name}`)\n"
                    "Your prior 128K-token deep audit completed Attacks 1–5 and started Attack 6 before hitting "
                    "`max_tokens`. Use this workpad directly: DO NOT re-derive arithmetic or proof checks already "
                    "completed below. Quickly complete the remaining Attack 6 Promotion verdicts for Astra's 32 "
                    "`JubileeCrossProof.lean` theorems and immediately write the COMPLETE, authoritative Markdown "
                    "Cross-Examination Report (Attacks 1–6 + full Go/No-Go Promotion Table).\n\n"
                    f"{prior_text}"
                ),
            }
        )

    content_blocks.append({"type": "text", "text": prompt_text})

    return {
        "model": model,
        "max_tokens": int(max_tokens),
        "stream": True,
        "thinking": {
            "type": "adaptive",
            "display": thinking_display,
        },
        "output_config": {
            "effort": effort,
        },
        "system": (
            "You are a ruthless NeurIPS Reviewer #2 and formal-methods adversary. "
            "Never flatter. Hunt for vacuous Lean hypotheses, floating-point counterexamples, "
            "statistical noise, and Python-to-Lean refinement gaps."
        ),
        "messages": [{"role": "user", "content": content_blocks}],
    }


def stream_messages_sse(
    *,
    api_key: str,
    payload: dict[str, Any],
    out_path: pathlib.Path,
    think_path: pathlib.Path,
    show_thinking: bool,
    timeout_sec: int,
) -> dict[str, Any]:
    """Stream Anthropic Messages API via Server-Sent Events (stdlib urllib, zero SDK skew)."""
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        API_URL,
        data=body,
        method="POST",
        headers={
            "x-api-key": api_key,
            "anthropic-version": ANTHROPIC_VERSION,
            "content-type": "application/json",
            "accept": "text/event-stream",
        },
    )

    meta: dict[str, Any] = {
        "id": None,
        "model": payload["model"],
        "effort": payload["output_config"]["effort"],
        "max_tokens": payload["max_tokens"],
        "thinking_display": payload["thinking"]["display"],
        "stop_reason": None,
        "usage": {},
        "transport": "stdlib_urllib_sse",
    }

    in_thinking = False
    in_text = False
    thinking_chars = 0
    answer_chars = 0

    try:
        with (
            urllib.request.urlopen(req, timeout=timeout_sec) as resp,
            out_path.open("w", encoding="utf-8") as f_out,
            think_path.open("w", encoding="utf-8") as f_think,
        ):
            for raw_line in resp:
                line = raw_line.decode("utf-8", errors="replace").strip()
                if not line or line.startswith(":") or line.startswith("event:"):
                    continue
                if not line.startswith("data:"):
                    continue
                data_str = line[5:].strip()
                if not data_str or data_str == "[DONE]":
                    continue

                evt = json.loads(data_str)
                etype = evt.get("type", "")

                if etype == "message_start":
                    msg = evt.get("message", {})
                    meta["id"] = msg.get("id")
                    meta["model"] = msg.get("model", meta["model"])
                    if isinstance(msg.get("usage"), dict):
                        meta["usage"].update(msg["usage"])

                elif etype == "content_block_start":
                    cb = evt.get("content_block", {})
                    btype = cb.get("type", "")
                    if btype == "thinking":
                        in_thinking = True
                        if show_thinking:
                            sys.stdout.write("\n[FABLE THINKING SUMMARY]\n")
                            sys.stdout.flush()
                    elif btype == "text":
                        if in_thinking:
                            in_thinking = False
                            sys.stdout.write("\n\n[FABLE FINAL VERDICT]\n")
                            sys.stdout.flush()
                        in_text = True

                elif etype == "content_block_delta":
                    delta = evt.get("delta", {})
                    dtype = delta.get("type", "")
                    if dtype == "thinking_delta":
                        chunk = delta.get("thinking", "")
                        if chunk:
                            thinking_chars += len(chunk)
                            f_think.write(chunk)
                            f_think.flush()
                            if show_thinking:
                                sys.stdout.write(chunk)
                                sys.stdout.flush()
                    elif dtype == "text_delta":
                        chunk = delta.get("text", "")
                        if chunk:
                            answer_chars += len(chunk)
                            f_out.write(chunk)
                            f_out.flush()
                            sys.stdout.write(chunk)
                            sys.stdout.flush()

                elif etype == "message_delta":
                    delta = evt.get("delta", {})
                    if delta.get("stop_reason") is not None:
                        meta["stop_reason"] = delta["stop_reason"]
                    if isinstance(evt.get("usage"), dict):
                        meta["usage"].update(evt["usage"])

                elif etype == "error":
                    raise RuntimeError(f"Anthropic SSE error event: {json.dumps(evt)}")

    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Anthropic API HTTP {exc.code}: {err_body}") from exc

    if in_text or in_thinking:
        sys.stdout.write("\n")
        sys.stdout.flush()

    meta["thinking_chars_saved"] = thinking_chars
    meta["answer_chars_saved"] = answer_chars
    return meta


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run Sprint 7 Prompt 2 Adversarial Cross-Exam on Claude Fable 5.2 Max"
    )
    parser.add_argument(
        "--model",
        default=os.environ.get("ANTHROPIC_MODEL", FABLE_5_2_MODEL),
        help=f"Anthropic model ID (default: {FABLE_5_2_MODEL}).",
    )
    parser.add_argument(
        "--effort",
        choices=VALID_EFFORTS,
        default="max",
        help="Adaptive thinking effort level (default: max — unconstrained deepest reasoning).",
    )
    parser.add_argument(
        "--max-tokens",
        type=int,
        default=FABLE_5_2_MAX_OUTPUT_TOKENS,
        help=f"Max output+thinking tokens (default: {FABLE_5_2_MAX_OUTPUT_TOKENS}, Fable 5.2 ceiling).",
    )
    parser.add_argument(
        "--thinking-display",
        choices=VALID_DISPLAYS,
        default="summarized",
        help="Thinking display mode on Fable 5.2 (default: summarized).",
    )
    parser.add_argument(
        "--hide-thinking-stdout",
        action="store_true",
        help="Still save thinking summary to file, but only print final answer text to terminal.",
    )
    parser.add_argument(
        "--astra-output",
        type=pathlib.Path,
        default=None,
        help="Optional file OR directory containing GPT-6.3 Astra deliverables (auto-attaches `cross_proof_synthesis/` if present).",
    )
    parser.add_argument(
        "--no-astra",
        action="store_true",
        help="Explicitly disable auto-attaching `cross_proof_synthesis/`.",
    )
    parser.add_argument(
        "--finalize-from-thinking",
        type=pathlib.Path,
        default=None,
        help="Attach a prior thinking summary workpad so Fable finishes Attack 6 and emits the full Markdown report without repeating 128K thinking (never overwrites the input thinking file).",
    )
    parser.add_argument(
        "--timeout-sec",
        type=int,
        default=3600,
        help="Socket timeout in seconds for streaming chunks (default: 3600).",
    )
    parser.add_argument(
        "--out",
        type=pathlib.Path,
        default=SPRINT7_DIR / "CLAUDE_FABLE_5_2_CROSS_EXAM.md",
        help="Output markdown file path.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build payload and print exact request parameters/estimates without any network call.",
    )
    args = parser.parse_args(argv)

    astra_paths: list[pathlib.Path] = []
    if not args.no_astra:
        target = args.astra_output
        if target is None:
            default_dir = SPRINT7_DIR / "cross_proof_synthesis"
            if default_dir.is_dir():
                target = default_dir
        if target is not None:
            if not target.exists():
                print(f"ERROR: --astra-output path not found: {target}", file=sys.stderr)
                return 2
            if target.is_dir():
                astra_paths = sorted(
                    p for p in target.iterdir() if p.is_file() and p.suffix in (".md", ".lean", ".py")
                )
            else:
                astra_paths = [target]

    if args.finalize_from_thinking is not None and not args.finalize_from_thinking.exists():
        print(f"ERROR: --finalize-from-thinking file not found: {args.finalize_from_thinking}", file=sys.stderr)
        return 2

    payload = build_messages_payload(
        model=args.model,
        max_tokens=args.max_tokens,
        effort=args.effort,
        thinking_display=args.thinking_display,
        astra_output_paths=astra_paths,
        prior_thinking_path=args.finalize_from_thinking,
    )
    payload_bytes = len(json.dumps(payload).encode("utf-8"))
    est_tokens = payload_bytes // 4

    if args.dry_run:
        print(
            json.dumps(
                {
                    "dry_run": True,
                    "model": payload["model"],
                    "max_tokens": payload["max_tokens"],
                    "stream": payload["stream"],
                    "thinking": payload["thinking"],
                    "output_config": payload["output_config"],
                    "astra_files_attached": [p.name for p in astra_paths],
                    "prior_thinking_attached": args.finalize_from_thinking.name if args.finalize_from_thinking else None,
                    "payload_bytes": payload_bytes,
                    "estimated_input_tokens": est_tokens,
                    "out_path": str(args.out),
                },
                indent=2,
            )
        )
        return 0

    api_key = os.environ.get("ANTHROPIC_API_KEY", "").strip()
    if not api_key:
        print("ERROR: ANTHROPIC_API_KEY environment variable is not set.", file=sys.stderr)
        print('In PowerShell, set it first:  $env:ANTHROPIC_API_KEY = "sk-ant-..."', file=sys.stderr)
        return 2

    think_suffix = "_finalize_thinking.md" if args.finalize_from_thinking is not None else "_thinking.md"
    think_path = args.out.with_name(args.out.stem + think_suffix)
    if args.finalize_from_thinking is not None and think_path.resolve() == args.finalize_from_thinking.resolve():
        think_path = args.out.with_name(args.out.stem + "_thinking_round2.md")
    meta_path = args.out.with_suffix(".meta.json")

    print(
        f"[FABLE 5.2] Streaming Sprint 7 Prompt 2 -> model={args.model} | effort={args.effort} "
        f"| max_tokens={args.max_tokens:,} | display={args.thinking_display} "
        f"| ~{est_tokens:,} input tokens...",
        flush=True,
    )
    t0 = time.monotonic()
    meta = stream_messages_sse(
        api_key=api_key,
        payload=payload,
        out_path=args.out,
        think_path=think_path,
        show_thinking=not args.hide_thinking_stdout,
        timeout_sec=args.timeout_sec,
    )
    elapsed = round(time.monotonic() - t0, 2)
    meta["elapsed_sec"] = elapsed
    meta["astra_files_attached"] = [p.name for p in astra_paths]
    meta["out_file"] = args.out.name
    meta["thinking_file"] = think_path.name
    meta_path.write_text(json.dumps(meta, indent=2, sort_keys=True), encoding="utf-8")

    print(
        f"\n[DONE] Saved -> {args.out} + {think_path.name} ({elapsed}s | stop={meta['stop_reason']} | usage={meta['usage']})",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
