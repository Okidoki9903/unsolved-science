#!/usr/bin/env python3
"""Unified Triage + Domain Verifier Runner with Hard Timeout & Golden Rule Enforcement.

Pipeline:
  1. System-1 Decision Gate (`triage/decision_gate.py`) -> PASS_TO_VERIFIER | REJECT_GAMING | DUPLICATE | DEAD_END
  2. Dispatch to matching domain verifier plugin (`verifiers/registry.py`) under a hard timeout
  3. Enforce Golden Rule: 0 points for intermediate lemmas or modified statements; a problem
     transitions to `solved` ONLY when `verdict == "PASS"` AND `strictly_beats_record == True`.

Usage:
  python verifiers/runner.py --problem-id CS-0001 --submission-dir verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import signal
import subprocess
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from triage.decision_gate import DecisionGate  # noqa: E402
from verifiers.base import VerificationResult  # noqa: E402
from verifiers.registry import PLUGINS, resolve_plugin  # noqa: E402


def _run_verifier(
    problem_id: str, submission_dir: pathlib.Path, plugin_name: str, timeout_seconds: int
) -> dict[str, Any]:
    command = [
        sys.executable, str(pathlib.Path(__file__).resolve()), "--verify-only",
        "--problem-id", problem_id, "--submission-dir", str(submission_dir), "--plugin", plugin_name,
    ]
    separate_group = os.name == "posix"
    with subprocess.Popen(command, stdout=subprocess.PIPE, text=True, start_new_session=separate_group) as worker:
        try:
            stdout, _ = worker.communicate(timeout=timeout_seconds)
        except BaseException:
            # Stop the verifier and any local commands it launched before reaping the worker.
            try:
                if separate_group:
                    os.killpg(worker.pid, signal.SIGKILL)
                else:
                    worker.kill()
            except ProcessLookupError:
                pass
            worker.wait()
            raise
        if worker.returncode:
            raise subprocess.CalledProcessError(worker.returncode, command)
    return json.loads(stdout)


def run_pipeline(
    problem_id: str,
    submission_dir: pathlib.Path,
    plugin_override: str | None = None,
    triage_backend: str | None = None,
    record_graveyard: bool = False,
    timeout_seconds: int = 120,
) -> dict[str, Any]:
    gate = DecisionGate(backend=triage_backend)
    decision = gate.evaluate(problem_id=problem_id, submission_dir=submission_dir, record_graveyard=record_graveyard)
    if decision.verdict != "PASS_TO_VERIFIER":
        return {
            "stage": "triage",
            "triage": decision.to_dict(),
            "verification": None,
            "can_mark_solved": False,
            "points_eligible": False,
        }

    plugin = resolve_plugin(problem_id, plugin_override=plugin_override)
    try:
        verification = _run_verifier(problem_id, submission_dir, plugin.name, timeout_seconds)
    except subprocess.TimeoutExpired:
        verification = VerificationResult(
            problem_id=problem_id,
            domain_plugin=plugin.name,
            verdict="FAIL",
            metric_name="timeout",
            logs=[f"Hard timeout exceeded ({timeout_seconds}s) in plugin `{plugin.name}`."],
        ).to_dict()

    return {
        "stage": "verified",
        "triage": decision.to_dict(),
        "verification": verification,
        "can_mark_solved": verification["can_mark_solved"],
        "points_eligible": verification["points_eligible"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Unsolved Science Universal Triage + Verifier Runner")
    parser.add_argument("--problem-id", required=True)
    parser.add_argument("--submission-dir", required=True)
    parser.add_argument("--plugin", default=None, choices=sorted(PLUGINS.keys()))
    parser.add_argument("--backend", default=None, choices=["hf", "jev", "local"])
    parser.add_argument("--record-graveyard", action="store_true")
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--verify-only", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if args.verify_only:
        plugin = resolve_plugin(args.problem_id, plugin_override=args.plugin)
        result = plugin.verify(args.problem_id, pathlib.Path(args.submission_dir))
        print(json.dumps(result.to_dict()))
        return 0

    out = run_pipeline(
        problem_id=args.problem_id,
        submission_dir=pathlib.Path(args.submission_dir),
        plugin_override=args.plugin,
        triage_backend=args.backend,
        record_graveyard=args.record_graveyard,
        timeout_seconds=args.timeout,
    )
    print(json.dumps(out, indent=2, ensure_ascii=False))
    return 0 if out["can_mark_solved"] else 1


if __name__ == "__main__":
    sys.exit(main())
