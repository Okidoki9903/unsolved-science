"""Verify the stored PHYS-0001 evidence, or repeat the four-round physical study.

`--stored` needs only Python. The default repeats the grid with requirements.txt
and writes fresh evidence to --work, or to a new temporary directory printed
at startup. The calendar enumeration also uses a C++20 compiler when present.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
VERIFIER = Path("verifiers/phys-0001-qldpc/verify.py")
VERIFIER_SHA256 = "a03b8d3e7cc970ca192944077c13d02f3926bbd092c692f3e0365bb5a43ff8f4"
PAYLOAD_SHA256 = "a44b73b127b0acb34cba10e6786328dfb881321c03ca21cbaaf8b266fc379d25"


def load(path):
    with path.open(encoding="utf-8") as stream:
        return json.load(stream)


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def run(script, *args):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    subprocess.run([sys.executable, "-B", str(HERE / script), *map(str, args)],
                   env=env, check=True)


def registered_repo(explicit):
    if explicit is not None:
        repo = explicit.expanduser().resolve()
        if not (repo / VERIFIER).is_file():
            raise ValueError(f"No registered PHYS-0001 verifier found in {repo}")
        return repo
    return next((p for p in (HERE, *HERE.parents) if (p / VERIFIER).is_file()), None)


def verify_stored(repo):
    entries = load(HERE / "repro.json")["files"]
    paths = set()
    for entry in entries:
        relative = Path(entry["path"])
        path = (HERE / relative).resolve()
        if relative.is_absolute() or ".." in relative.parts or HERE not in path.parents or path in paths:
            raise ValueError(f"Invalid or duplicate manifest path: {relative}")
        paths.add(path)
        if sha256(path) != entry["sha256"]:
            raise ValueError(f"Bundled SHA-256 differs for {relative}")
    required = {HERE / name for name in ("solution.json.gz", "measured.json", "summary.json",
                                         "main_stats.py", "design.json", "static_controls.json")}
    if not required <= paths:
        raise ValueError(f"Missing manifest entries: {sorted(str(p.name) for p in required - paths)}")

    with tempfile.TemporaryDirectory(prefix="phys0001-stored-") as folder:
        work = Path(folder)
        solution = work / "solution.json"
        with gzip.open(HERE / "solution.json.gz", "rb") as compressed, solution.open("wb") as out:
            shutil.copyfileobj(compressed, out)
        if sha256(solution) != PAYLOAD_SHA256:
            raise ValueError("Expanded native matrix differs from the pinned SHA-256")
        if repo is not None:
            verifier = repo / VERIFIER
            if sha256(verifier) != VERIFIER_SHA256:
                raise ValueError(f"Registered verifier revision differs at {verifier}; expected {VERIFIER_SHA256}")
            result = subprocess.run([sys.executable, "-B", str(verifier), str(solution)],
                                    capture_output=True, text=True, check=True)
            report = json.loads(result.stdout)
            static = load(HERE / "static_controls.json")
            recorded = next(row["official"] for row in static["periods"] if row["period"] == 10)
            if report.get("verified") is not True or report != recorded:
                raise ValueError("Registered verifier output differs from the period-10 receipt")
            print("Registered verifier accepted the 2750-qubit native payload.", flush=True)
        else:
            print("Registered verifier not run. Use --repo PATH to supply the upstream checkout.", flush=True)

        measured = load(HERE / "measured.json")
        if measured["design"] != load(HERE / "design.json"):
            raise ValueError("Recorded design differs from design.json")
        run("main_stats.py", "--raw", HERE / "measured.json", "--output", work / "summary.json")
        if load(work / "summary.json") != load(HERE / "summary.json"):
            raise ValueError("Recomputed statistics differ from summary.json")
    print(f"Verified the bundled input, {len(paths)} file hashes and the independent shot statistics.", flush=True)
    return measured


def cell_key(cell):
    return cell["period"], cell["basis"], cell["p"], cell["schedule"]


def replay(measured, work, workers):
    work.mkdir(parents=True, exist_ok=True)
    grid = work / "grid"
    raw = work / "replayed_measured.json"
    summary = work / "replayed_summary.json"
    controls = work / "concurrent_fault_receipt.json"
    paths = (grid, raw, summary, controls)
    if any(p.exists() for p in paths):
        raise ValueError(f"Existing replay output in {work}. Supply a fresh --work directory.")
    print(f"Fresh grid and statistics will be written to {work}", flush=True)
    run("run_grid.py", "--workers", workers, "--out", grid)
    run("main_stats.py", "--cells", grid, "--save-raw", raw, "--output", summary)
    fresh = load(raw)
    if fresh["schema"] != measured["schema"] or fresh["design"] != measured["design"]:
        raise ValueError("Fresh measurement envelope differs in schema or design")
    generated = fresh["cells"]
    by_key = {cell_key(cell): cell for cell in generated}
    expected_keys = [cell_key(cell) for cell in measured["cells"]]
    if (len(generated) != len(by_key) or len(set(expected_keys)) != len(expected_keys)
            or by_key.keys() != set(expected_keys)):
        raise ValueError("Fresh grid has missing, duplicate or unexpected cells")
    observed = [by_key[key] for key in expected_keys]
    same_summary = load(summary) == load(HERE / "summary.json")

    same_streams = same_banks = total = 0
    changed_models, changed_versions, changed_outcomes = [], [], []
    for old, new in zip(measured["cells"], observed):
        key = cell_key(old)
        if old.get("versions") != new.get("versions"):
            changed_versions.append(key)
        if ({k: v for k, v in old.items() if k not in ("banks", "versions")} !=
                {k: v for k, v in new.items() if k not in ("banks", "versions")}):
            changed_models.append(key)
        if [b["seed"] for b in old["banks"]] != [b["seed"] for b in new["banks"]]:
            raise ValueError(f"Different seed bank list for {key}")
        for before, after in zip(old["banks"], new["banks"]):
            total += 1
            same_stream = all(before[k] == after[k] for k in ("detector_sha256", "raw_terminal_sha256"))
            same_streams += same_stream
            same_banks += before == after
            if same_stream and before != after:
                changed_outcomes.append((key, before["seed"]))
    print(f"Replayed {len(observed)} cells and {total} banks. Physical stream pairs matched in "
          f"{same_streams}/{total} banks, all bank fields matched in {same_banks}/{total}, "
          f"and the summary {'matched' if same_summary else 'differed'}.", flush=True)
    if changed_versions:
        print(f"Dependency versions differ in {len(changed_versions)} cells. See requirements.txt.", flush=True)
    if same_streams != total:
        print("Seeded Stim detector or terminal records differed. Stim sampling can vary across versions "
              "and CPU SIMD widths. Fresh records and statistics are in the work directory.", flush=True)
    if changed_models or changed_outcomes or same_banks != total or not same_summary:
        raise ValueError(f"Full replay differs: changed circuit metadata {changed_models}; "
                         f"matching physical records with changed outcomes {changed_outcomes}")

    run("interleaved_paths.py", "--suite", "--out", controls)
    if load(controls) != load(HERE / "concurrent_fault_receipt.json"):
        raise ValueError("Concurrent fault-propagation controls differ")
    if shutil.which("c++"):
        run("calendar_check.py", "--verify")
    else:
        print("Calendar enumeration skipped. Run calendar_check.py --verify with a C++20 compiler.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stored", action="store_true", help="check stored shots and hashes only")
    parser.add_argument("--repo", type=Path, help="Unsolved Science checkout; auto-detected inside the repository")
    parser.add_argument("--work", type=Path, help="directory for fresh full-grid outputs (default: new temporary directory)")
    parser.add_argument("--workers", type=int, default=2, help="parallel single-threaded cells (default: 2)")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    try:
        measured = verify_stored(registered_repo(args.repo))
        if not args.stored:
            work = args.work.expanduser().resolve() if args.work else Path(tempfile.mkdtemp(prefix="phys0001-grid-"))
            replay(measured, work, args.workers)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Replay failed: {error}\n")


if __name__ == "__main__":
    main()
