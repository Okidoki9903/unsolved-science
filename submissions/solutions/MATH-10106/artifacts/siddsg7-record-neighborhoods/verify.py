"""Rebuild the Sudoku census and independently check each proper witness."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DIGITS = "123456789"
FIELDS = (
    "omitted_anchor_clues",
    "minimum_total_clues",
    "retained_bases",
    "completions_over_bases",
    "largest_number_of_completions",
    "targets_passing_edge_count",
    "transversal_search_nodes",
    "candidate_transversals_at_threshold",
    "accepted_puzzles",
    "accepted_with_different_completion",
)


def read_run(binary, puzzle, omitted, threshold, additions_only=False):
    command = [str(binary), str(omitted), str(threshold), puzzle]
    if additions_only:
        command.append("additions-only")
    rows = subprocess.check_output(command, text=True).splitlines()
    return parse_run(rows, puzzle, omitted, threshold, additions_only)


def parse_run(rows, puzzle, omitted, threshold, additions_only=False):
    puzzle_lines = [row for row in rows if len(row) == 81 and set(row) <= set(DIGITS + ".")]
    count_lines = [row for row in rows if "," in row]
    assert len(count_lines) == 1
    counts = dict(zip(FIELDS, map(int, count_lines[0].split(",")), strict=True))
    assert counts["retained_bases"] == comb(40, omitted)
    buckets = {}
    for row in rows:
        if row.startswith("size "):
            _, size, count, changed = row.split()
            buckets[size] = {"puzzles": int(count), "changed_completion_grid": int(changed)}
    assert sum(entry["puzzles"] for entry in buckets.values()) == counts["accepted_puzzles"]
    if not additions_only:
        assert counts["accepted_puzzles"] == len(puzzle_lines) == len(set(puzzle_lines))
        for found in puzzle_lines:
            assert shared_givens(found, puzzle) == 40 - omitted
            assert sum(c != "." for c in found) >= threshold
    return {**counts, "by_puzzle_size": buckets, "puzzles": sorted(puzzle_lines)}


def shared_givens(a, b):
    return sum(x == y and x != "." for x, y in zip(a, b, strict=True))


def symbol_normal_form(puzzle):
    renaming = {".": "."}
    for symbol in puzzle:
        if symbol not in renaming:
            renaming[symbol] = DIGITS[len(renaming) - 1]
    return "".join(renaming[symbol] for symbol in puzzle)


def exact_cover_tables():
    groups = [0] * 324
    options = []
    for row in range(9):
        for col in range(9):
            box = row // 3 * 3 + col // 3
            for d in range(9):
                one_choice = 1 << len(options)
                constraints = (row * 9 + col, 81 + row * 9 + d,
                               162 + col * 9 + d, 243 + box * 9 + d)
                for c in constraints:
                    groups[c] |= one_choice
                options.append(constraints)
    conflicted = [
        groups[a] | groups[b] | groups[c] | groups[d] for a, b, c, d in options
    ]
    bits = [sum(1 << c for c in constraints) for constraints in options]
    return groups, conflicted, bits


GROUPS, CONFLICTS, CONSTRAINTS = exact_cover_tables()


def number_of_solutions_up_to_two(puzzle):
    left = (1 << 324) - 1
    active = (1 << 729) - 1
    for i, clue in enumerate(puzzle):
        if clue == ".":
            continue
        choice = i * 9 + int(clue) - 1
        if not active & (1 << choice):
            return 0
        left &= ~CONSTRAINTS[choice]
        active &= ~CONFLICTS[choice]

    def visit(remaining, allowed, cap):
        if not remaining:
            return 1
        best_size = 10
        choices = 0
        groups = remaining
        while groups:
            group = (groups & -groups).bit_length() - 1
            trial = allowed & GROUPS[group]
            measure = trial.bit_count()
            if measure < best_size:
                best_size = measure
                choices = trial
                if best_size <= 1:
                    break
            groups &= groups - 1
        total = 0
        while choices and total < cap:
            choice = (choices & -choices).bit_length() - 1
            total += visit(remaining & ~CONSTRAINTS[choice], allowed & ~CONFLICTS[choice], cap - total)
            choices &= choices - 1
        return total

    return visit(left, active, 2)


def check_puzzle(puzzle):
    assert number_of_solutions_up_to_two(puzzle) == 1
    for i, digit in enumerate(puzzle):
        if digit != ".":
            assert number_of_solutions_up_to_two(puzzle[:i] + "." + puzzle[i + 1 :]) == 2


def analyze_anchor(binary, anchor, radius):
    return {
        "anchor": anchor,
        "only_added_clues_must_be_essential_at_least_41": [
            read_run(binary, anchor, omitted, 41, additions_only=True) for omitted in (2, 3)
        ],
        "full_minimal_at_least_38": [
            read_run(binary, anchor, omitted, 38) for omitted in range(radius + 1)
        ],
    }


def replay(compiler, radius):
    anchors = (HERE / "anchors.txt").read_text(encoding="ascii").splitlines()
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "search"
        subprocess.run([compiler, "-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "search.cpp"), "-o", str(binary)], check=True)
        with ThreadPoolExecutor(max_workers=2) as workers:
            runs = list(workers.map(lambda anchor: analyze_anchor(binary, anchor, radius), anchors))
    return summarize(runs, radius)


def summarize(runs, radius):
    result = {"anchors": runs, "radius": radius}
    witnesses = {
        puzzle
        for anchor_run in runs
        for run in anchor_run["full_minimal_at_least_38"]
        for puzzle in run["puzzles"]
    }
    result["distinct_puzzles_in_union_by_size"] = {}
    for n in range(38, 82):
        of_size = [p for p in witnesses if 81 - p.count(".") == n]
        if of_size:
            result["distinct_puzzles_in_union_by_size"][str(n)] = {
                "literal_puzzles": len(of_size),
                "classes_under_digit_relabeling_only": len({symbol_normal_form(p) for p in of_size}),
            }
    for puzzle in sorted(witnesses):
        check_puzzle(puzzle)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--write", type=Path)
    parser.add_argument("--radius", type=int, default=3)
    args = parser.parse_args()
    if args.write:
        output = replay(args.compiler, args.radius)
        args.write.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    else:
        expected = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        output = replay(args.compiler, expected["radius"])
        assert output == expected
        print("PASS: census, added-clue counterfactual, and exact-cover witness checks")


if __name__ == "__main__":
    main()
