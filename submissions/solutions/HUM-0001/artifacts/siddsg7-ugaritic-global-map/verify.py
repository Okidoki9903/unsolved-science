"""Exact deterministic-transliteration oracle for the public cognate corpus."""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import io
from itertools import combinations
import json
from pathlib import Path

SOURCE_SHA256 = "b4ef9c91a245cb1ff1583c56a3c243fb3db8078da12fb9b895982dffebe4fa7e"
RULES = ("no_gaps", "one_boundary_gap", "one_gap", "two_gaps")


def read_gold(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == SOURCE_SHA256
    rows = csv.reader(io.StringIO(data.decode("utf-8")), delimiter="\t")
    assert next(rows) == ["uga-no_spe", "heb-no_spe"]
    gold = defaultdict(set)
    source_alphabet = set()
    target_alphabet = set()
    rows_with_cognates = 0
    for source, targets in rows:
        variants = set(targets.split("|")) - {"_"}
        if source != "_":
            source_alphabet.update(source)
        for variant in variants:
            target_alphabet.update(variant)
        if source != "_" and variants:
            gold[source].update(variants)
            rows_with_cognates += 1
    assert len(gold) == 2182
    assert rows_with_cognates == 2214
    return dict(sorted(gold.items())), sorted(source_alphabet), sorted(target_alphabet)


def kept_strings(word, n, boundary_only):
    if n == 0:
        return {word}
    if boundary_only:
        assert n == 1
        return {word[1:], word[:-1]}
    return {
        "".join(symbol for pos, symbol in enumerate(word) if pos not in omitted)
        for omitted in combinations(range(len(word)), n)
    }


def direct_plan(source, target):
    assert len(source) == len(target)
    pairs = {}
    for a, b in zip(source, target, strict=True):
        if pairs.setdefault(a, b) != b:
            return None
    return tuple(sorted(pairs.items()))


def plans_for_word(source, variants, rule):
    budget = {"no_gaps": 0, "one_boundary_gap": 1, "one_gap": 1, "two_gaps": 2}[rule]
    boundary_only = rule == "one_boundary_gap"
    plans = set()
    for target in variants:
        for source_omissions in range(budget + 1):
            target_omissions = len(target) - len(source) + source_omissions
            if not (0 <= target_omissions <= budget - source_omissions):
                continue
            if len(source) == source_omissions:
                continue
            for a in kept_strings(source, source_omissions, boundary_only):
                for b in kept_strings(target, target_omissions, boundary_only):
                    plan = direct_plan(a, b)
                    if plan is not None:
                        plans.add(plan)
    # A more restrictive plan can be discarded when a subset already works.
    minimal = []
    for plan in sorted(plans, key=lambda p: (len(p), p)):
        if not any(other <= set(plan) for other in minimal):
            minimal.append(set(plan))
    return tuple(sorted(tuple(sorted(plan)) for plan in minimal))


def score(groups, mapping):
    return sum(
        any(all(mapping.get(a) == b for a, b in plan) for plan in group)
        for group in groups
    )


def verifies_word(source, target, mapping, rule):
    translated = tuple(mapping.get(symbol) for symbol in source)
    letters = tuple(target)
    if rule == "no_gaps":
        return translated == letters
    if rule == "one_boundary_gap":
        return (
            translated == letters
            or (len(letters) > 0 and (translated[1:] == letters or translated[:-1] == letters))
            or (len(translated) > 0 and (translated == letters[1:] or translated == letters[:-1]))
        )
    # Independent dynamic program for the minimum number of insertions and deletions.
    row = [0] * (len(letters) + 1)
    for a in translated:
        previous = row
        row = [0] * (len(letters) + 1)
        for j, b in enumerate(letters, start=1):
            row[j] = previous[j - 1] + 1 if a == b else max(previous[j], row[j - 1])
    common = row[-1]
    distance = len(translated) + len(letters) - 2 * common
    return common > 0 and distance <= (1 if rule == "one_gap" else 2)


def plan_domains(groups):
    options = defaultdict(set)
    for group in groups:
        for plan in group:
            for a, b in plan:
                options[a].add(b)
    return {a: sorted(v) for a, v in options.items()}


def initial_mapping(groups, banned):
    votes = Counter(
        pair for group in groups for pair in {entry for plan in group for entry in plan}
    )
    domains = plan_domains(groups)
    mapping = {}
    for a in sorted(domains):
        options = [b for b in domains[a] if (a, b) != banned]
        if options:
            mapping[a] = max(options, key=lambda b: votes[a, b])
    return mapping


def restrict(groups, letter, value):
    locked = 0
    remaining = []
    for group in groups:
        filtered = set()
        for plan in group:
            reduced = []
            for a, b in plan:
                if a == letter:
                    if b != value:
                        break
                else:
                    reduced.append((a, b))
            else:
                if not reduced:
                    locked += 1
                    break
                filtered.add(tuple(reduced))
        else:
            if filtered:
                remaining.append(tuple(sorted(filtered)))
    return locked, tuple(remaining)


def branch_options(groups):
    possible_values = defaultdict(set)
    required_groups = Counter()
    supported_counts = Counter()
    for group in groups:
        values = defaultdict(set)
        common = None
        for plan in group:
            letters = {a for a, _ in plan}
            common = letters if common is None else common & letters
            for a, b in plan:
                values[a].add(b)
        for a, letters in values.items():
            possible_values[a].update(letters)
        for a in common:
            required_groups[a] += 1
            for b in values[a]:
                supported_counts[a, b] += 1
    return possible_values, required_groups, supported_counts


def optimize(original, banned=None):
    if banned:
        groups = tuple(
            tuple(plan for plan in group if banned not in plan)
            for group in original
        )
    else:
        groups = original
    active = tuple(group for group in groups if group)
    initial = initial_mapping(active, banned)
    best = score(active, initial)
    best_map = initial
    nodes = 0

    def visit(groups, confirmed, partial):
        nonlocal best, best_map, nodes
        nodes += 1
        if confirmed + len(groups) <= best:
            return
        if not groups:
            best, best_map = confirmed, partial.copy()
            return
        domains, required, supported = branch_options(groups)
        letter = max(
            sorted(domains),
            key=lambda a: (
                required[a] - max(supported[a, b] for b in domains[a]),
                required[a],
                -len(domains[a]),
            ),
        )
        values = sorted(domains[letter], key=lambda b: (-supported[letter, b], b))
        for value in values:
            achieved, remainder = restrict(groups, letter, value)
            partial[letter] = value
            visit(remainder, confirmed + achieved, partial)
            del partial[letter]

    visit(active, 0, {})
    assert score(original, best_map) == best
    return best, best_map, nodes


def compute(path):
    gold, source_alphabet, target_alphabet = read_gold(path)
    report = {
        "source_sha256": SOURCE_SHA256,
        "annotated_source_types": len(gold),
        "source_alphabet_size": len(source_alphabet),
        "target_alphabet_size": len(target_alphabet),
        "rules": {},
    }
    for rule in RULES:
        groups = tuple(plans_for_word(source, variants, rule) for source, variants in gold.items())
        optimum, mapping, nodes = optimize(groups)
        witness_score = sum(
            any(verifies_word(source, target, mapping, rule) for target in variants)
            for source, variants in gold.items()
        )
        assert witness_score == optimum
        row = {
            "individually_compatible_types": sum(bool(group) for group in groups),
            "identity_on_shared_transliteration_symbols": score(
                groups, {char: char for char in set(source_alphabet) & set(target_alphabet)}
            ),
            "maximum_annotated_types_under_one_function": optimum,
            "maximizing_partial_function": mapping,
            "search_nodes": nodes,
        }
        if rule in {"no_gaps", "one_gap"}:
            alternate_loss = {}
            for a, b in sorted(mapping.items()):
                alternative, _, _ = optimize(groups, banned=(a, b))
                alternate_loss[a] = optimum - alternative
            row["exact_score_loss_if_each_mapping_is_forbidden"] = alternate_loss
        report["rules"][rule] = row
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    data = compute(args.corpus)
    if args.write:
        args.write.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
        assert data == expected
        print("PASS: deterministic substitution ceilings and optimum sign ambiguity reproduced")


if __name__ == "__main__":
    main()
