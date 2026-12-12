#!/usr/bin/env python3
"""Certify critical changes of reference reading in the released Lai apparatus."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import tempfile
from urllib.request import urlretrieve
from zipfile import ZipFile

import numpy as np

ARCHIVE = "https://zenodo.org/api/records/24405388/files/stemma-mwis-1.6.1.zip/content"
SHA256 = "b1bfe1b1c5b9176e573e5d6ba6634be97086f9a9276f59895c6503cdd0f2bcba"
MEMBER_ROOT = "stemma-mwis-1.6.1/data/lai_ombre/"
WITNESSES = "ABCDEFG"
ALL = (1 << len(WITNESSES)) - 1
REFERENCE_TREE = {"AB", "CG", "DE", "DEF", "CDEFG"}


def mask(letters):
    assert len(letters) == len(set(letters)) and set(letters) <= set(WITNESSES)
    return sum(1 << i for i, letter in enumerate(WITNESSES) if letter in letters)


def letters(bits):
    return "".join(letter for i, letter in enumerate(WITNESSES) if bits & (1 << i))


@cache
def rooted_trees(leaves):
    """Enumerate rooted binary trees once by requiring the least leaf on the left."""
    if leaves.bit_count() == 1:
        return ((),)
    least = leaves & -leaves
    left = (leaves - 1) & leaves
    trees = []
    while left:
        if left & least:
            right = leaves ^ left
            left_cluster = (left,) if left.bit_count() >= 2 else ()
            right_cluster = (right,) if right.bit_count() >= 2 else ()
            for left_tree in rooted_trees(left):
                for right_tree in rooted_trees(right):
                    trees.append(tuple(sorted(left_cluster + right_cluster + left_tree + right_tree)))
        left = (left - 1) & leaves
    return tuple(trees)


def unrooted(tree):
    return frozenset(min(c, ALL ^ c) for c in tree if 2 <= c.bit_count() <= 5)


def read_source(archive):
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == SHA256
    with ZipFile(archive) as dataset:
        units = json.loads(dataset.read(MEMBER_ROOT + "units_v2.json"))
        package_results = json.loads(dataset.read(MEMBER_ROOT + "results_v3.json"))
    gaps = {verse for verses in package_results["lacunae"].values() for verse in verses}
    for unit in units:
        assert unit["groups"][0] == ""
        alternatives = tuple(mask(group) for group in unit["groups"][1:] if group)
        used = 0
        for reading in alternatives:
            assert not reading & used
            used |= reading
        unit["attested_alternatives"] = alternatives
        unit["printed"] = ALL ^ used
    assert len({(u["page"], u["src"], u["sub"]) for u in units}) == len(units)
    return units, gaps


def make_weights(units, changes):
    """Rebuild the support tally from full reading classes and a reference at each unit."""
    weights = np.zeros(ALL + 1, dtype=int)
    for i, unit in enumerate(units):
        printed = unit["printed"]
        reference = changes.get(i, printed)
        for reading in (printed, *unit["attested_alternatives"]):
            if reading != reference:
                weights[reading] += 1
    return weights


def minimum_to_pass(gains, deficit):
    """For each challenger, rank gains from largest to smallest without sorting."""
    remaining = deficit.copy()
    count = np.zeros_like(deficit)
    for gain in range(int(gains.max()), 0, -1):
        available = np.count_nonzero(gains == gain, axis=0)
        used = np.minimum(available, np.maximum(0, (remaining + gain - 1) // gain))
        remaining -= gain * used
        count += used
    return count, remaining <= 0


def calculate(units, gaps):
    trees = rooted_trees(ALL)
    assert len(trees) == len(set(trees)) == 10395
    assert len({unrooted(tree) for tree in trees}) == 945
    matrix = np.zeros((len(trees), ALL + 1), dtype=np.int8)
    for i, tree in enumerate(trees):
        matrix[i, list(tree)] = 1
    ref = trees.index(tuple(sorted(map(mask, REFERENCE_TREE))))
    same_shape = np.array([unrooted(t) == unrooted(trees[ref]) for t in trees])
    assert np.count_nonzero(same_shape) == 11
    other_root = same_shape & (np.arange(len(trees)) != ref)

    results = {"archive_sha256": SHA256, "rooted_trees": len(trees), "cases": {}}
    for sample, sample_units in (
        ("released_units", units),
        ("all_seven_extant", [u for u in units if u["line"] not in gaps]),
    ):
        weights = make_weights(sample_units, {})
        initial_scores = matrix @ weights
        baseline = int(initial_scores[ref])
        expected = (843, 276, 265) if sample == "released_units" else (755, 263, 251)
        assert (len(sample_units), baseline, int(initial_scores[~same_shape].max())) == expected
        assert np.count_nonzero(initial_scores >= baseline) == 1
        sample_result = {"units": len(sample_units), "printed_score": baseline, "policies": {}}
        for policy in ("any_listed_reading", "only_strict_majority"):
            eligible_groups = {}
            for i, unit in enumerate(sample_units):
                options = unit["attested_alternatives"]
                if policy == "only_strict_majority":
                    options = tuple(g for g in options if g.bit_count() >= 4)
                if not options:
                    continue
                changes = matrix[:, unit["printed"], None] - matrix[:, options]
                differences = changes - changes[ref]
                gains = np.maximum(0, differences.max(axis=1))
                location = (unit["page"], unit["src"])
                eligible_groups.setdefault(location, []).append((i, options, differences, gains))

            policy_result = {}
            for count_unit, buckets in (
                ("collation_units", [[record] for rs in eligible_groups.values() for record in rs]),
                ("apparatus_notes", list(eligible_groups.values())),
            ):
                gains = np.stack([sum(record[3] for record in bucket) for bucket in buckets])
                margin = (baseline - initial_scores) - gains.sum(axis=0)
                cell = {"lower_bound_outsider_margin_against_printed_root": int(margin[~same_shape].min())}
                for comparison, candidates in (
                    ("different_root_of_same_shape", other_root),
                    ("different_unrooted_shape", ~same_shape),
                ):
                    cell[comparison] = {}
                    for target, strict in (("tie", 0), ("strictly_ahead", 1)):
                        count, reaches = minimum_to_pass(gains, baseline - initial_scores + strict)
                        feasible = candidates & reaches
                        if not np.any(feasible):
                            cell[comparison][target] = None
                            continue
                        smallest = int(count[feasible].min())
                        winners = np.flatnonzero(feasible & (count == smallest))
                        for challenger in winners:
                            ranked = sorted(
                                np.flatnonzero(gains[:, challenger]),
                                key=lambda j: -gains[j, challenger],
                            )
                            selected = ranked[:smallest]
                            edits = {}
                            for j in selected:
                                for i, options, differences, individual_gain in buckets[j]:
                                    if individual_gain[challenger] > 0:
                                        edits[i] = options[int(np.argmax(differences[challenger]))]
                            assert len(selected) == smallest
                            if count_unit == "collation_units":
                                assert len(edits) == smallest
                            else:
                                notes = {(sample_units[i]["page"], sample_units[i]["src"]) for i in edits}
                                assert len(notes) == smallest
                            new_weights = make_weights(sample_units, edits)
                            final = matrix @ new_weights
                            score = sum(int(new_weights[c]) for c in trees[challenger])
                            assert score == final[challenger]
                            if comparison == "different_root_of_same_shape":
                                competitors = np.arange(len(trees)) != challenger
                            else:
                                competitors = same_shape
                            if score < int(final[competitors].max()) + strict:
                                continue
                            assert score == int(final.max())
                            witness = []
                            for i, replacement in edits.items():
                                unit = sample_units[i]
                                witness.append({
                                    "page": unit["page"], "verse": unit["line"], "note": unit["src"],
                                    "subunit": unit["sub"], "printed_class": letters(unit["printed"]),
                                    "replacement_class": letters(replacement),
                                })
                            cell[comparison][target] = {
                                "minimum_changes": smallest,
                                "challenger_clades": sorted(letters(c) for c in trees[challenger]),
                                "challenger_score": score,
                                "best_on_printed_shape": int(final[same_shape].max()),
                                "original_root_score": int(final[ref]),
                                "edits": witness,
                            }
                            break
                        else:
                            raise AssertionError("The single-reference lower bound lacks a global witness")
                policy_result[count_unit] = cell
            sample_result["policies"][policy] = policy_result
        results["cases"][sample] = sample_result
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        archive = args.archive or Path(directory) / "stemma.zip"
        if not args.archive:
            urlretrieve(ARCHIVE, archive)
        results = calculate(*read_source(archive))
    if args.write_results:
        args.write_results.write_text(json.dumps(results, indent=2) + "\n")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        assert results == expected
        print("PASS: all 10,395 binary trees, exact edit budgets and global witnesses")


if __name__ == "__main__":
    main()
