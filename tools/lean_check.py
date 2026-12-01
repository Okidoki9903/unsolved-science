#!/usr/bin/env python3
"""Pass/fail checker for Lean 4 proof files (used locally and by .github/workflows/lean-verify.yml).

A file PASSES only if all of these hold:
  1. static scan (comments and string literals stripped): no `sorry`, no `admit`, no `axiom`
     or `opaque` declarations, no `unsafe` / `implemented_by` / `extern` / `debug.skipKernelTC` /
     `#exit` escape hatches, no elaboration-time execution or metaprogramming (`run_cmd`, `#eval`,
     `initialize`, `builtin_initialize`, `macro`, `elab`, `syntax`, `IO.Process`, `IO.FS`,
     `open ... IO`, or check-disabling `set_option`), no syntactically vacuous or tautological
     statements (`True`, `¬False`, `False → ...`, `P → P`, `x = x`, `0 = 0`, or a `False` / `¬True` /
     `0 = 1` binder *inside a theorem/lemma statement* — the same text is a legitimate type
     ascription in a proof body), at least one `theorem`/`lemma` declaration, and imports limited to Lean
     core, Std, Batteries, Mathlib, Aesop, Qq, Plausible;
  2. Lean compiles it to an inert `.olean` with exit code 0 (toolchain from formal/lean-toolchain,
     Mathlib from formal/). With `--sandbox` (used in CI), compilation runs inside a network-isolated,
     read-only Docker container with no secrets and read-only toolchain/Mathlib mounts;
  3. an independent kernel recheck (`leanchecker`, built into Lean >= 4.28) replays every exported
     declaration in the `.olean` through the kernel, and a separate out-of-band audit module imports
     the inert `.olean` and calls `Lean.collectAxioms` on every exported constant: the only axioms
     allowed are propext, Classical.choice and Quot.sound. The audit prints a fresh random nonce.

Usage
  python tools/lean_check.py Proof.lean [more.lean ...]     check files (full compile when Lean is installed)
  python tools/lean_check.py --static-only Proof.lean        no toolchain needed (what verify-pr.yml runs)
  python tools/lean_check.py --changed origin/main           every .lean added/changed vs a git ref
  python tools/lean_check.py --all                           every .lean under submissions/ and formal/ (except formal/selftest)
  python tools/lean_check.py --expect-fail formal/selftest/should_fail/*.lean
                                                             self-test: each file MUST be rejected

Exit code 0 = every file passed (or, with --expect-fail, every file was rejected).
Install Lean: https://lean-lang.org/install  (elan; the toolchain is pinned in formal/lean-toolchain)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROJECT = ROOT / "formal"
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
ALLOWED_IMPORT_ROOTS = {"Init", "Lean", "Std", "Batteries", "Mathlib", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
MATHLIB_ROOTS = {"Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
SCAN_ROOTS = ("submissions", "formal")
SKIP_PARTS = {"selftest", ".lake"}
COMPILE_TIMEOUT_S = int(os.environ.get("UNSOLVED_LEAN_TIMEOUT", "1500"))
MAX_BYTES = 2 * 1024 * 1024
SANDBOX_IMAGE = os.environ.get("UNSOLVED_LEAN_SANDBOX_IMAGE", "ubuntu:24.04")
SANDBOX_MEMORY = os.environ.get("UNSOLVED_LEAN_SANDBOX_MEMORY", "6g")
SANDBOX_PIDS = os.environ.get("UNSOLVED_LEAN_SANDBOX_PIDS", "256")

# Legacy submission predating the `macro` ban: its two local tactic macros (`evalf`, `evalg`)
# only expand `unfold`/`generalize`/`revert`/`split`/`omega`. Keyed by LF-normalized SHA-256
# so any edit immediately removes the exemption; no new file may use `macro`.
GRANDFATHERED_MACRO_SHA256 = frozenset({
    "6d3a82fbd67c89a00a7b7bdc5c07ac8fc56470daa8dd7ee2222c9640507cf43d",
})

FORBIDDEN = [
    (re.compile(r"(?<![\w.'])sorry(?![\w'])"), "`sorry` (unfinished proof)"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "`admit` (unfinished proof)"),
    (re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*axiom(?![\w'])"),
     "custom `axiom` declaration (only propext, Classical.choice, Quot.sound are allowed)"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "`unsafe` code"),
    (re.compile(r"(?<![\w.'])implemented_by(?![\w'])"), "`implemented_by` attribute"),
    (re.compile(r"(?<![\w.'])extern(?![\w'])"), "`extern` attribute"),
    (re.compile(r"debug\.skipKernelTC"), "`debug.skipKernelTC` (skips the kernel check)"),
    (re.compile(r"(?<![\w.'])#exit(?![\w'])"), "`#exit` (stops checking early)"),
    (re.compile(r"(?m)^[ \t]*prelude(?![\w'])"), "`prelude` (files must build on Lean core)"),
    (re.compile(r"(?<![\w.'])native_decide(?![\w'])"), "`native_decide` (trusts compiled code: adds the Lean.ofReduceBool axiom)"),
    (re.compile(r"(?<![\w.'])run_cmd(?![\w'])"), "`run_cmd` (elaboration-time code execution)"),
    (re.compile(r"(?<![\w.'])#eval(?![\w'])"), "`#eval` (elaboration-time code execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|unsafe|scoped|local|noncomputable)[ \t]+)*initialize(?![\w'])"),
     "`initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?<![\w.'])builtin_initialize(?![\w'])"), "`builtin_initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:macro|macro_rules)(?![\w'])"),
     "`macro` / `macro_rules` (untrusted metaprogramming)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:elab|elab_rules|elab_without_expected_type)(?![\w'])"),
     "`elab` (custom elaborator execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:syntax|declare_syntax_cat)(?![\w'])"),
     "`syntax` (custom syntax extension)"),
    (re.compile(r"(?<![\w.'])IO\.Process(?![\w'])"), "`IO.Process` (subprocess execution)"),
    (re.compile(r"(?<![\w.'])IO\.FS(?![\w'])"), "`IO.FS` (filesystem access)"),
    (re.compile(r"(?<![\w.'])open[ \t]+[^\n;]*(?<![\w.'])(?:_root_\.)?IO(?:\.[\w.]+)?(?![\w'])"),
     "`open ... IO` (IO namespace import)"),
    (re.compile(r"(?<![\w.'])set_option[ \t]+(?:debug\.[\w.]+|warn\.sorry\b|sorryAsError\b|warningAsError[ \t]+false\b|kernel\.[\w.]+|compiler\.[\w.]+|checkBinderAnnotations\b|tactic\.skipAssignedInstances\b|[Ee]lab\.async\b|linter\.all[ \t]+false\b)"),
     "check-disabling `set_option`"),
    (re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*opaque(?![\w'])"),
     "`opaque` declaration (hides the definition: a theorem about an opaque constant says nothing checkable)"),
]

# Unified opaque/vacuity/tautology gate (merged with PR #2439 rather than duplicating it).
# Rejects syntactically vacuous hypotheses, bare `True` conclusions (including
# `theorem audit_trivial : True := trivial`), and trivial syntactic tautologies.
_FALSE_PROP = r"(?:False|¬[ \t]*True|0[ \t]*=[ \t]*1|1[ \t]*=[ \t]*0|\([ \t]*0[ \t]*:[ \t]*\w+[ \t]*\)[ \t]*=[ \t]*1)"
_THM_HDR = (
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+[^\s:({\[]+(?:\s*[({\[][^(){}\[\]]*[)}\]])*\s*:"
)
_THEOREM_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*(?:theorem|lemma)[ \t]+([^\s:({\[]+)"
)
# A vacuous-hypothesis binder only disqualifies a proof when it appears inside a
# theorem/lemma *statement*. The same text is a legitimate type ascription in a
# proof body, e.g. `exact absurd (hN : (0 : I) = 1) zero_ne_one` (FORM-20305 / Linz15):
# there `(hN : (0 : I) = 1)` *uses* an already proven hypothesis at a specialised
# type instead of assuming a false one.
_VACUOUS_HYPOTHESIS_RE = re.compile(
    r"[(\[{][ \t]*(?:[^():\[\]{}\n]+:)?[ \t]*(?:Fact[ \t]+)?\(?" + _FALSE_PROP + r"\)?[ \t]*[)\]}]"
)
_ASSIGN_RE = re.compile(r":=")


def _statement_spans(code: str) -> list[tuple[int, int]]:
    """(start, end) span of every theorem/lemma statement: declaration to the proof's `:=`."""
    spans: list[tuple[int, int]] = []
    for m in _THEOREM_DECL_RE.finditer(code):
        assign = _ASSIGN_RE.search(code, m.end())
        end = assign.start() if assign else code.find("\n", m.end())
        spans.append((m.start(), end if end > m.start() else len(code)))
    return spans


def _vacuous_hypothesis_hits(code: str) -> list[int]:
    """Line numbers of vacuous-hypothesis binders inside theorem/lemma statements only."""
    hits: list[int] = []
    for start, end in _statement_spans(code):
        for m in _VACUOUS_HYPOTHESIS_RE.finditer(code, start, end):
            hits.append(code.count("\n", 0, m.start()) + 1)
    return sorted(set(hits))


VACUOUS = [
    (re.compile(_THM_HDR + r"\s*(?:(?:∀[^\n:=]*,|[^\n:=]+→)\s*)*\(?True(?:\s*∧\s*True)*\)?\s*:="),
     "vacuous conclusion (a theorem whose statement is `True` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*(?:¬|Not\s+)\s*\(?False\)?\s*:="),
     "tautological conclusion (`¬ False` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*\(?False\)?\s*→"),
     "vacuous implication (`False → ...` proves anything trivially)"),
    (re.compile(_THM_HDR + r"\s*([A-Za-z_][\w']*)\s*(?:→|↔|=)\s*\1\s*:="),
     "tautological identity (`P → P`, `P ↔ P`, or `x = x` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*(\d+)\s*=\s*\1\s*:="),
     "tautological numeric identity (`n = n` proves nothing)"),
]

AUDIT = """-- Unsolved Science out-of-band axiom audit over the inert exported `.olean`.
import Lean
import Submission

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Submission
    | throwError "module Submission not found in environment"
  let modData := env.header.moduleData[modIdx]!
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  for c in modData.constNames do
    n := n + 1
    let axs ← _root_.Lean.collectAxioms c
    for a in axs do
      unless allowed.contains a do
        bad := bad.push s!"{c} uses {a}"
  if bad.isEmpty then
    IO.println s!"UNSOLVED_AXIOMS_OK __NONCE__ decls={n}"
  else
    for b in bad do
      IO.println s!"UNSOLVED_BAD_AXIOM __NONCE__ {b}"
"""


@dataclass
class LeanResult:
    path: str
    ok: bool = True
    compiled: bool | None = None
    kernel_rechecked: bool | None = None
    sandboxed: bool = False
    errors: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    declarations: int | None = None

    def fail(self, msg: str) -> None:
        self.ok = False
        self.errors.append(msg)


_CORE_INTERP_0 = frozenset({"s!", "f!", "println!", "dbg_trace"})
_CORE_INTERP_1 = frozenset({"throwNamedError", "logNamedError", "logNamedWarning"})
_CORE_INTERP_2 = frozenset({"throwNamedErrorAt", "logNamedErrorAt", "logNamedWarningAt"})
_CORE_TRACE_PREFIXES = frozenset({"Macro.trace"})

_LEAN_INTERP_0 = frozenset({
    "m!", "throwError", "throwPRError", "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!",
})
_LEAN_INTERP_1 = frozenset({"throwErrorAt"})
_LEAN_TRACE_PREFIXES = frozenset({"trace", "trace_goal", "aesop_trace!"})
_ALL_LEAN_INTERP_TOKENS = _LEAN_INTERP_0 | _LEAN_INTERP_1 | _LEAN_TRACE_PREFIXES


def _lex_lean(src: str, *, lean_interp: bool = True) -> tuple[str, list[str]]:
    """Strip Lean comments (`--`, nested `/- -/`) and string/raw-string/char literals, keeping newlines.

    Tracks Lean 4 guillemet identifiers (`«...»`), raw string literals (`r"..."`, `r#"..."#`), and
    interpolated strings (`s!`, `f!`, `m!`, `dbg_trace`, `println!`, `throwError*`, `logNamed*`,
    `trace[...]`) so comment or quote characters inside identifier escapes or string literals cannot
    desynchronize static scanning.
    """
    interp_0 = _CORE_INTERP_0 | (_LEAN_INTERP_0 if lean_interp else frozenset())
    interp_1 = _CORE_INTERP_1 | (_LEAN_INTERP_1 if lean_interp else frozenset())
    interp_2 = _CORE_INTERP_2
    trace_prefixes = _CORE_TRACE_PREFIXES | (_LEAN_TRACE_PREFIXES if lean_interp else frozenset())

    out: list[str] = []
    lex_errors: list[str] = []
    interp_stack: list[list[int]] = []  # [brace_depth, open_line]
    i, n = 0, len(src)
    last_tok = ""
    ready_for_interp = False
    interp_args_left = 0
    arg_bracket_depth = 0
    in_arg_atom = False
    trace_bracket_depth = 0

    def _reset_prefix_state() -> None:
        nonlocal last_tok, ready_for_interp, interp_args_left, arg_bracket_depth, in_arg_atom, trace_bracket_depth
        last_tok = ""
        ready_for_interp = False
        interp_args_left = 0
        arg_bracket_depth = 0
        in_arg_atom = False
        trace_bracket_depth = 0

    def _finish_arg_on_sep() -> None:
        nonlocal ready_for_interp, interp_args_left, in_arg_atom
        if interp_args_left > 0 and arg_bracket_depth == 0 and in_arg_atom:
            in_arg_atom = False
            interp_args_left -= 1
            if interp_args_left == 0:
                ready_for_interp = True

    def _consume_non_kw_atom(tok: str, prev_ch: str) -> None:
        nonlocal last_tok, ready_for_interp, interp_args_left, in_arg_atom, trace_bracket_depth
        trace_bracket_depth = 0
        if arg_bracket_depth > 0:
            last_tok = tok
            return
        if interp_args_left > 0:
            if in_arg_atom and prev_ch != ".":
                interp_args_left -= 1
                if interp_args_left == 0:
                    in_arg_atom = False
                    ready_for_interp = False
                    last_tok = tok
                    return
            in_arg_atom = True
            ready_for_interp = False
        else:
            ready_for_interp = False
        last_tok = tok

    def _scan_interp_chunk(pos: int, open_line: int) -> int:
        j = pos
        nl = 0
        while j < n:
            ch = src[j]
            if ch == '"':
                out.append('"' + ("\n" * nl) + '"')
                return j + 1
            if ch == "{":
                out.append('"' + ("\n" * nl) + '" (')
                interp_stack.append([1, open_line])
                _reset_prefix_state()
                return j + 1
            if ch == "\n":
                nl += 1
                j += 1
            elif ch == "\\" and j + 1 < n:
                if src[j + 1] == "\n":
                    nl += 1
                j += 2
            else:
                j += 1
        lex_errors.append(f"unterminated interpolated string literal starting at line {open_line}")
        return n

    while i < n:
        ch = src[i]
        two = src[i:i + 2]

        if ch.isspace():
            _finish_arg_on_sep()
            out.append(ch)
            i += 1
            continue

        if two == "/-":
            _finish_arg_on_sep()
            start_line = src.count("\n", 0, i) + 1
            depth = 1
            i += 2
            while i < n and depth > 0:
                t2 = src[i:i + 2]
                if t2 == "/-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif t2 == "-/":
                    depth -= 1
                    i += 2
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            if depth > 0:
                lex_errors.append(f"unterminated block comment `/-` starting at line {start_line}")
            continue

        if two == "--":
            _finish_arg_on_sep()
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue

        prev = src[i - 1] if i > 0 else " "

        if ch == "\u00ab":  # «...» identifier escape (never a syntax keyword in Lean 4)
            start_line = src.count("\n", 0, i) + 1
            j = src.find("\u00bb", i + 1)
            if j < 0:
                lex_errors.append(f"unterminated `«...»` identifier starting at line {start_line}")
                break
            inner = src[i + 1:j]
            if i > 0 and not prev.isspace() and prev not in ".`([{⟨⦃":
                out.append(" ")
            norm = "".join("\n" if c == "\n" else (c if (c.isalnum() or c in "_'") else "_") for c in inner) or "_"
            out.append(norm)
            after = src[j + 1] if j + 1 < n else " "
            if not after.isspace() and after not in ".)]}⟩⦄,:":
                out.append(" ")
            _consume_non_kw_atom("«»", prev)
            i = j + 1
            continue

        at_tok_start = not (prev.isalnum() or prev in "_'!?.\u00bb")

        if ch == "r" and at_tok_start:
            k = i + 1
            while k < n and src[k] == "#":
                k += 1
            if k < n and src[k] == '"':
                start_line = src.count("\n", 0, i) + 1
                close_delim = '"' + ("#" * (k - i - 1))
                end_idx = src.find(close_delim, k + 1)
                if end_idx < 0:
                    lex_errors.append(f"unterminated raw string literal starting at line {start_line}")
                    break
                out.append('"' + ("\n" * src.count("\n", k + 1, end_idx)) + '"')
                _consume_non_kw_atom('""', prev)
                i = end_idx + len(close_delim)
                continue

        if ch == "'" and at_tok_start and i + 2 < n:
            if src[i + 1] not in "\\'\n" and src[i + 2] == "'":
                out.append("' '")
                _consume_non_kw_atom("' '", prev)
                i += 3
                continue
            if src[i + 1] == "\\":
                end_q = src.find("'", i + 3, min(n, i + 8))
                if end_q > 0 and "\n" not in src[i:end_q]:
                    out.append("' '")
                    _consume_non_kw_atom("' '", prev)
                    i = end_q + 1
                    continue

        if ch == '"':
            start_line = src.count("\n", 0, i) + 1
            if interp_args_left == 1 and arg_bracket_depth == 0 and in_arg_atom:
                interp_args_left = 0
                in_arg_atom = False
                ready_for_interp = True
            if ready_for_interp:
                _reset_prefix_state()
                i = _scan_interp_chunk(i + 1, start_line)
                last_tok = '""'
                continue
            j = i + 1
            nl = 0
            while j < n and src[j] != '"':
                if src[j] == "\n":
                    nl += 1
                if src[j] == "\\" and j + 1 < n:
                    if src[j + 1] == "\n":
                        nl += 1
                    j += 2
                else:
                    j += 1
            if j >= n:
                lex_errors.append(f"unterminated string literal starting at line {start_line}")
                break
            out.append('"' + ("\n" * nl) + '"')
            _consume_non_kw_atom('""', prev)
            i = j + 1
            continue

        if interp_stack and ch in "{}" and arg_bracket_depth == 0 and trace_bracket_depth == 0:
            if ch == "{":
                interp_stack[-1][0] += 1
                out.append("{")
                _reset_prefix_state()
                i += 1
                continue
            interp_stack[-1][0] -= 1
            if interp_stack[-1][0] > 0:
                out.append("}")
                _reset_prefix_state()
                i += 1
                continue
            _, open_line = interp_stack.pop()
            out.append(") ")
            _reset_prefix_state()
            i = _scan_interp_chunk(i + 1, open_line)
            last_tok = '""'
            continue

        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] in "_'."):
                j += 1
            if j < n and src[j] in "!?":
                j += 1
            tok = src[i:j]
            out.append(tok)
            if arg_bracket_depth == 0 and trace_bracket_depth == 0:
                if tok in interp_0:
                    _reset_prefix_state()
                    ready_for_interp = True
                    last_tok = tok
                elif tok in interp_1:
                    _reset_prefix_state()
                    interp_args_left = 1
                    last_tok = tok
                elif tok in interp_2:
                    _reset_prefix_state()
                    interp_args_left = 2
                    last_tok = tok
                elif tok in trace_prefixes and j < n and src[j] == "[":
                    _reset_prefix_state()
                    last_tok = tok
                else:
                    _consume_non_kw_atom(tok, prev)
            else:
                last_tok = tok
            i = j
            continue

        out.append(ch)
        if trace_bracket_depth > 0 or (last_tok in trace_prefixes and ch == "["):
            if ch == "[":
                trace_bracket_depth += 1
                ready_for_interp = False
            elif ch == "]":
                trace_bracket_depth -= 1
                if trace_bracket_depth == 0:
                    ready_for_interp = True
        elif interp_args_left > 0:
            if ch in "([{⟨":
                if arg_bracket_depth == 0 and in_arg_atom and prev.isspace():
                    interp_args_left -= 1
                    in_arg_atom = False
                if interp_args_left > 0:
                    arg_bracket_depth += 1
                else:
                    ready_for_interp = False
            elif ch in ")]}⟩" and arg_bracket_depth > 0:
                arg_bracket_depth -= 1
                if arg_bracket_depth == 0:
                    in_arg_atom = True
            elif arg_bracket_depth == 0:
                if in_arg_atom and ch in ".!?":
                    pass  # postfix projection / bang / question stays on same term:max atom
                elif not in_arg_atom:
                    in_arg_atom = True
                else:
                    _reset_prefix_state()
        else:
            ready_for_interp = False

        last_tok = ch
        i += 1

    if interp_stack:
        lex_errors.append(f"unterminated interpolated string `{{...}}` starting at line {interp_stack[-1][1]}")
    return "".join(out), lex_errors


def strip_comments_and_strings(src: str) -> str:
    """Remove Lean comments (`--`, nested `/- -/`) and string/char literals, keeping newlines."""
    code, _ = _lex_lean(src)
    return code


def imports_of(code: str) -> list[str]:
    mods: list[str] = []
    for m in re.finditer(r"(?m)^[ \t]*import[ \t]+([^\n]+)", code):
        mods += m.group(1).split()
    return mods


def static_scan(path: pathlib.Path, res: LeanResult, audit_only: bool = False) -> str | None:
    if not path.is_file():
        res.fail("file not found")
        return None
    if path.suffix != ".lean":
        res.fail("not a .lean file")
        return None
    if path.stat().st_size > MAX_BYTES:
        res.fail("file larger than 2 MB")
        return None
    try:
        src = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        res.fail("file is not UTF-8 text")
        return None
    code, lex_errors = _lex_lean(src, lean_interp=True)
    scan_codes = [code]
    if any(tok in src for tok in _ALL_LEAN_INTERP_TOKENS):
        code_core, lex_errors_core = _lex_lean(src, lean_interp=False)
        if code_core != code:
            scan_codes.append(code_core)
        if not lex_errors_core:
            lex_errors = []
    if not audit_only:
        for le in lex_errors:
            res.fail(f"lexical scan error ({le})")
    src_sha256 = hashlib.sha256(src.replace("\r\n", "\n").encode("utf-8")).hexdigest()
    for rx, label in ([] if audit_only else FORBIDDEN + VACUOUS):
        if "`macro`" in label and src_sha256 in GRANDFATHERED_MACRO_SHA256:
            continue
        hits = sorted({sc.count("\n", 0, m.start()) + 1 for sc in scan_codes for m in rx.finditer(sc)})
        if hits:
            res.fail(f"forbidden {label} at line(s) {', '.join(map(str, hits[:8]))}")
    if not audit_only:
        hyp_hits = sorted({ln for sc in scan_codes for ln in _vacuous_hypothesis_hits(sc)})
        if hyp_hits:
            res.fail("forbidden vacuous hypothesis (a binder of type `False`, `¬True` or `0 = 1` "
                     f"makes any statement provable) at line(s) {', '.join(map(str, hyp_hits[:8]))}")
    if not audit_only and not _THEOREM_DECL_RE.search(code):
        res.fail("Lean proof contains no `theorem` or `lemma` declaration")
    for mod in imports_of(code):
        if mod.split(".")[0] not in ALLOWED_IMPORT_ROOTS:
            res.fail(f"import `{mod}` not allowed (allowed roots: {', '.join(sorted(ALLOWED_IMPORT_ROOTS))})")
    return src


def lean_bin() -> str | None:
    for cand in (shutil.which("lake"), str(pathlib.Path.home() / ".elan" / "bin" / "lake")):
        if cand and pathlib.Path(cand).exists():
            return cand
    return None


def mathlib_ready() -> bool:
    return (PROJECT / ".lake" / "packages" / "mathlib" / ".lake" / "build").is_dir()


def needs_mathlib_src(src: str) -> bool:
    return any(m.split(".")[0] in MATHLIB_ROOTS for m in imports_of(strip_comments_and_strings(src)))


def lean_toolchain_prefix(lake: str) -> pathlib.Path | None:
    """Resolve the active Lean toolchain prefix directory (e.g. ~/.elan/toolchains/<tc>)."""
    lean = str(pathlib.Path(lake).with_name("lean"))
    try:
        proc = subprocess.run([lean, "--print-prefix"], cwd=PROJECT, capture_output=True, text=True, timeout=30, check=False)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0 or not proc.stdout.strip():
        return None
    return pathlib.Path(proc.stdout.strip()).resolve()


def formal_lean_path(lake: str, needs_mathlib: bool) -> str:
    """Resolve LEAN_PATH from the trusted formal/ workspace before touching any submission."""
    if not needs_mathlib:
        return ""
    proc = subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=PROJECT, capture_output=True, text=True, timeout=60, check=False)
    if proc.returncode != 0:
        return ""
    return proc.stdout.strip()


def build_docker_sandbox_cmd(
    *,
    toolchain_dir: pathlib.Path,
    work_dir: pathlib.Path,
    lean_exe: str,
    lean_args: list[str],
    lean_path: str,
    formal_dir: pathlib.Path | None = None,
    image: str = SANDBOX_IMAGE,
    uid_gid: str | None = None,
) -> list[str]:
    """Build a network-isolated, read-only Docker invocation with no host secrets.

    The toolchain and formal/.lake cache are mounted read-only at their host paths so
    LEAN_PATH entries and symlinks resolve identically while preventing cache poisoning.
    Only `work_dir` is writable; only PATH, HOME and LEAN_PATH enter the container.
    """
    cmd = [
        "docker", "run", "--rm",
        "--network=none",
        "--read-only",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        f"--pids-limit={SANDBOX_PIDS}",
        f"--memory={SANDBOX_MEMORY}",
        "--tmpfs", "/tmp:rw,nosuid,size=512m",
    ]
    if uid_gid:
        cmd += ["-u", uid_gid]
    tc = str(toolchain_dir)
    wd = str(work_dir)
    cmd += ["-v", f"{tc}:{tc}:ro"]
    if formal_dir is not None:
        fd = str(formal_dir)
        cmd += ["-v", f"{fd}:{fd}:ro"]
    cmd += ["-v", f"{wd}:{wd}:rw", "-w", wd]
    cmd += ["-e", f"PATH={toolchain_dir / 'bin'}:/usr/bin:/bin"]
    cmd += ["-e", f"HOME={wd}"]
    if lean_path:
        cmd += ["-e", f"LEAN_PATH={lean_path}"]
    cmd += [image, lean_exe, *lean_args]
    return cmd


def _clean_host_env(lean_path: str, toolchain_dir: pathlib.Path | None = None) -> dict[str, str]:
    """Minimal environment for host-side Lean steps (strips CI tokens and secrets)."""
    keep = ("PATH", "HOME", "USERPROFILE", "SYSTEMROOT", "TEMP", "TMP", "ELAN_HOME", "LANG", "LC_ALL")
    env = {k: v for k, v in os.environ.items() if k in keep}
    if toolchain_dir is not None:
        tc_bin = str(toolchain_dir / "bin")
        env["PATH"] = f"{tc_bin}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else tc_bin
        env["LEAN_SYSROOT"] = str(toolchain_dir)
    if lean_path:
        env["LEAN_PATH"] = lean_path
    else:
        env.pop("LEAN_PATH", None)
    return env


def _join_lean_path(first: str, rest: str) -> str:
    return f"{first}{os.pathsep}{rest}" if rest else first


def compile_and_audit(
    path: pathlib.Path,
    src: str,
    res: LeanResult,
    lake: str,
    soft_missing_mathlib: bool = False,
    sandbox: bool = False,
    require_kernel_recheck: bool = False,
) -> None:
    needs_mathlib = needs_mathlib_src(src)
    if needs_mathlib and not mathlib_ready():
        msg = "this file imports Mathlib: run `cd formal && lake exe cache get` once (downloads prebuilt Mathlib), then re-run"
        if soft_missing_mathlib:
            res.notes.append(msg + "; static scan passed, lean-verify CI will compile it")
        else:
            res.fail(msg)
        return

    tc_dir = lean_toolchain_prefix(lake)
    lean_exe = str(tc_dir / "bin" / ("lean.exe" if os.name == "nt" else "lean")) if tc_dir else str(pathlib.Path(lake).with_name("lean"))
    checker_exe = (tc_dir / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")) if tc_dir else None
    base_lean_path = formal_lean_path(lake, needs_mathlib)
    if needs_mathlib and not base_lean_path:
        res.fail("could not resolve Mathlib LEAN_PATH from formal/")
        return

    if sandbox:
        if not shutil.which("docker"):
            res.fail("--sandbox requested but `docker` is not installed")
            return
        if tc_dir is None:
            res.fail("--sandbox requested but could not resolve Lean toolchain prefix")
            return

    nonce = secrets.token_hex(16)
    with tempfile.TemporaryDirectory(prefix="unsolved-lean-") as td:
        td_path = pathlib.Path(td).resolve()
        sub_lean = td_path / "Submission.lean"
        sub_olean = td_path / "Submission.olean"
        sub_lean.write_text(src.rstrip() + "\n", encoding="utf-8")

        # Step 1: Compile submission to an inert .olean (no audit code in the untrusted file).
        compile_args = [f"--root={td_path}", "-o", str(sub_olean), str(sub_lean)]
        if sandbox:
            uid_gid = f"{os.getuid()}:{os.getgid()}" if hasattr(os, "getuid") else None
            # Ensure temp dir is accessible to the container user
            os.chmod(td_path, 0o755)
            cmd = build_docker_sandbox_cmd(
                toolchain_dir=tc_dir,
                work_dir=td_path,
                lean_exe=lean_exe,
                lean_args=compile_args,
                lean_path=base_lean_path,
                formal_dir=PROJECT.resolve() if needs_mathlib else None,
                uid_gid=uid_gid,
            )
            run_env = None
            res.sandboxed = True
        else:
            cmd = [lean_exe, *compile_args]
            run_env = _clean_host_env(base_lean_path, tc_dir)

        try:
            proc = subprocess.run(cmd, cwd=td_path, env=run_env, capture_output=True, text=True, timeout=COMPILE_TIMEOUT_S, check=False)
        except subprocess.TimeoutExpired:
            res.compiled = False
            res.fail(f"Lean timed out after {COMPILE_TIMEOUT_S}s")
            return

        out = (proc.stdout or "") + (proc.stderr or "")
        out_clean = out.replace(str(sub_lean), path.name)
        res.compiled = proc.returncode == 0
        if proc.returncode != 0:
            errs = [ln for ln in out_clean.splitlines() if "error" in ln.lower()][:12]
            res.fail(f"Lean exited with code {proc.returncode}: " + (" | ".join(errs) or out_clean[-1500:]))
            return
        if re.search(r"declaration uses 'sorry'", out):
            res.fail("Lean reports: declaration uses 'sorry'")
        if not sub_olean.is_file():
            res.fail("Lean did not produce an inert Submission.olean export")
            return

        # Step 2: Independent inert-export kernel recheck (`leanchecker`).
        export_lean_path = _join_lean_path(str(td_path), base_lean_path)
        audit_env = _clean_host_env(export_lean_path, tc_dir)
        if checker_exe is not None and checker_exe.is_file():
            try:
                chk = subprocess.run(
                    [str(checker_exe), "Submission"],
                    cwd=td_path,
                    env=audit_env,
                    capture_output=True,
                    text=True,
                    timeout=COMPILE_TIMEOUT_S,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                res.kernel_rechecked = False
                res.fail(f"leanchecker timed out after {COMPILE_TIMEOUT_S}s")
                return
            if chk.returncode != 0:
                res.kernel_rechecked = False
                chk_out = ((chk.stdout or "") + (chk.stderr or ""))[-1200:]
                res.fail(f"leanchecker kernel recheck failed (exit {chk.returncode}): {chk_out}")
                return
            res.kernel_rechecked = True
            res.notes.append("inert-export kernel recheck passed (leanchecker)")
        elif require_kernel_recheck:
            res.kernel_rechecked = False
            res.fail("leanchecker binary not found in toolchain, but --require-kernel-recheck was requested")
            return

        # Step 3: Out-of-band axiom audit importing the inert Submission.olean.
        audit_lean = td_path / "Audit.lean"
        audit_lean.write_text(AUDIT.replace("__NONCE__", nonce), encoding="utf-8")
        try:
            aproc = subprocess.run(
                [lean_exe, str(audit_lean)],
                cwd=td_path,
                env=audit_env,
                capture_output=True,
                text=True,
                timeout=COMPILE_TIMEOUT_S,
                check=False,
            )
        except subprocess.TimeoutExpired:
            res.fail(f"axiom audit timed out after {COMPILE_TIMEOUT_S}s")
            return
        aout = (aproc.stdout or "") + (aproc.stderr or "")
        bad = re.findall(rf"UNSOLVED_BAD_AXIOM {nonce} (.+)", aout)
        okm = re.search(rf"UNSOLVED_AXIOMS_OK {nonce} decls=(\d+)", aout)
        if bad:
            res.fail("non-standard axioms: " + "; ".join(bad[:10]))
        elif aproc.returncode != 0 or not okm:
            res.fail("axiom audit did not run to completion on inert export: " + aout[-1000:])
        else:
            res.declarations = int(okm.group(1))
            mode = "sandboxed Docker + " if res.sandboxed else ""
            res.notes.append(f"{mode}axiom audit passed on {res.declarations} declarations: only {', '.join(ALLOWED_AXIOMS)}")


def check_file(
    path: pathlib.Path,
    static_only: bool = False,
    audit_only: bool = False,
    soft_missing_mathlib: bool = False,
    sandbox: bool = False,
    require_kernel_recheck: bool = False,
) -> LeanResult:
    try:
        shown = path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        shown = str(path)
    res = LeanResult(path=shown)
    src = static_scan(path, res, audit_only)
    if src is None or not res.ok:
        return res
    if static_only:
        res.notes.append("static scan only: full compile + axiom audit runs in lean-verify CI")
        return res
    lake = lean_bin()
    if not lake:
        res.notes.append("Lean toolchain not installed: static scan passed, full compile + axiom audit runs in lean-verify CI "
                         "(install elan: https://lean-lang.org/install)")
        res.compiled = None
        return res
    compile_and_audit(
        path, src, res, lake,
        soft_missing_mathlib=soft_missing_mathlib,
        sandbox=sandbox,
        require_kernel_recheck=require_kernel_recheck,
    )
    return res


def changed_lean(base: str) -> list[pathlib.Path]:
    def run(*a: str) -> str:
        return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    try:
        out = run("diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD")
    except subprocess.CalledProcessError:
        out = run("diff", "--name-only", "--diff-filter=AMR", base, "HEAD")
    return [ROOT / p for p in out.split() if p.endswith(".lean") and p.startswith(SCAN_ROOTS)
            and not SKIP_PARTS.intersection(pathlib.PurePosixPath(p).parts)]


def all_lean() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for r in SCAN_ROOTS:
        files += [p for p in (ROOT / r).rglob("*.lean") if not SKIP_PARTS.intersection(p.relative_to(ROOT).parts)]
    return sorted(files)


def print_result(r: LeanResult, expect_fail: bool = False) -> None:
    tag = ("REJECTED (expected)" if not r.ok else "PASSED (should have failed)") if expect_fail else ("PASS" if r.ok else "FAIL")
    print(f"[{tag}] {r.path}")
    for e in r.errors:
        print(f"   x {e}")
    for nte in r.notes:
        print(f"   - {nte}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--changed", metavar="REF", help="check .lean files added/changed vs REF")
    ap.add_argument("--all", action="store_true", help="check every .lean under submissions/ and formal/")
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--expect-fail", action="store_true", help="self-test: every file must be rejected")
    ap.add_argument("--require-compile", action="store_true", help="fail if the Lean toolchain is missing (CI)")
    ap.add_argument("--sandbox", action="store_true",
                    help="compile submission inside a network-isolated, read-only Docker container with no secrets")
    ap.add_argument("--require-kernel-recheck", action="store_true",
                    help="fail if leanchecker is missing (require independent inert-export kernel replay)")
    ap.add_argument("--audit-only", action="store_true",
                    help="self-test the in-Lean audit: skip the keyword scan so only compile + axiom audit can reject")
    ap.add_argument("--plan", metavar="GITHUB_OUTPUT", help="CI: write files=<n> and mathlib=true|false to this file, then exit")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    paths = [pathlib.Path(f).resolve() for f in a.files]
    if a.changed:
        paths += changed_lean(a.changed)
    if a.all:
        paths += all_lean()
    paths = sorted(set(paths))
    if a.plan:
        mathlib = any(needs_mathlib_src(p.read_text(encoding="utf-8", errors="replace")) for p in paths if p.is_file())
        with open(a.plan, "a", encoding="utf-8") as fh:
            fh.write(f"files={len(paths)}\nmathlib={'true' if mathlib else 'false'}\n")
        print(f"plan: {len(paths)} .lean file(s), Mathlib needed: {mathlib}")
        for p in paths:
            print("  " + (p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else str(p)))
        return 0
    if not paths:
        print("No .lean files to check.")
        return 0
    if a.require_compile and not a.static_only and not lean_bin():
        print("Lean toolchain (lake) not found but --require-compile was given", file=sys.stderr)
        return 2
    results = [
        check_file(
            p,
            static_only=a.static_only,
            audit_only=a.audit_only,
            sandbox=a.sandbox,
            require_kernel_recheck=a.require_kernel_recheck,
        )
        for p in paths
    ]
    if a.json:
        print(json.dumps([r.__dict__ for r in results], indent=2))
    else:
        for r in results:
            print_result(r, a.expect_fail)
    if a.expect_fail:
        ok = all(not r.ok for r in results)
        print(f"\nSelf-test: {sum(not r.ok for r in results)}/{len(results)} bad files rejected.")
        return 0 if ok else 1
    if a.require_compile and any(r.ok and r.compiled is not True for r in results):
        print("Some files were not compiled.", file=sys.stderr)
        return 1
    n_ok = sum(r.ok for r in results)
    print(f"\n{n_ok}/{len(results)} Lean file(s) passed.")
    return 0 if n_ok == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
