"""Bound the placement score over all rooted binary trees on the winged insects."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

import numpy as np

from analyze import (CATEGORIES, O, PREFIX, SILVER, T, W, binary_trees, categories, csv_file,
                     leaves, nodes, published_tree, read_sources, resolve, substitute, to_newick)

STATES = range(6)
UNKNOWN = frozenset(STATES)


def available(code):
    return frozenset([int(code)]) if code.isdigit() else UNKNOWN


def root_states(tree, matrix, site):
    if isinstance(tree, str):
        return available(matrix[tree][site])
    a, b = (root_states(x, matrix, site) for x in tree)
    return (a & b) or (a | b)


@lru_cache(maxsize=None)
def quartet(a, b, c, d):
    """Independently minimize the cost over the two central states on AB | CD."""
    return min((x not in a) + (x not in b) + (x != y) + (y not in c) + (y not in d)
               for x, y in product(STATES, repeat=2))


def winged_pattern(matrix, winged, site):
    # Equivalent patterns differ only by a one-to-one relabeling of observed states.
    order, pattern = [], []
    for name in winged:
        code = matrix[name][site]
        if code in "?-":
            pattern.append(-1)
        else:
            if int(code) not in order:
                order.append(int(code))
            pattern.append(order.index(int(code)))
    return tuple(pattern), order


def possible_subsets(size):
    if not size:
        yield ()
        return
    for mask in range(1, 1 << size):
        yield tuple(i for i in range(size) if mask & (1 << i))


def bounds(matrix, winged, silver_tree):
    groups = defaultdict(list)
    for site in range(140):
        pattern, order = winged_pattern(matrix, winged, site)
        groups[pattern].append((site, order))
    per_site, per_group = [], []
    for pattern, sites in groups.items():
        costs = []
        for subset in possible_subsets(len(sites[0][1])):
            row = []
            for j, order in sites:
                wing = frozenset(order[i] for i in subset) if order else UNKNOWN
                out, focal = available(matrix[O][j]), available(matrix[T][j])
                silver = root_states(silver_tree, matrix, j)
                sister = quartet(out, wing, focal, silver)
                early = quartet(out, focal, silver, wing)
                third = quartet(out, silver, focal, wing)
                row.append((early - sister, third - sister))
            costs.append(row)
        costs = np.asarray(costs)
        grouped = costs.sum(axis=1)
        per_group.append(([j for j, _ in sites], grouped.min(axis=0), grouped.max(axis=0)))
        for j, lo, hi in zip((j for j, _ in sites), costs.min(axis=0), costs.max(axis=0), strict=True):
            per_site.append((j, lo, hi))
    return per_site, per_group


def sankoff_scores(matrix, trees):
    """Score whole trees using a six-state dynamic program independent of Fitch sets."""
    edge = (np.arange(6)[:, None] != np.arange(6)[None, :]).astype(np.int16)

    @lru_cache(maxsize=None)
    def dp(tree):
        if isinstance(tree, str):
            return np.array([[0 if s in available(c) else 500 for s in STATES] for c in matrix[tree]], dtype=np.int16)
        return sum((dp(child)[:, None, :] + edge).min(axis=2) for child in tree)

    return [int(dp(tree).min(axis=1).sum()) for tree in trees]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source_dir", type=Path)
    ap.add_argument("output_dir", type=Path)
    args = ap.parse_args()
    fixed = json.loads((args.output_dir / "results.json").read_text())
    hashes = json.loads(Path(__file__).with_name("source_hashes.json").read_text())
    c, t, n, _ = read_sources(args.source_dir, hashes)
    winged = sorted(set(n) - {O, T, "Thermobia"})
    full = published_tree(args.source_dir / (PREFIX + "S6.EMF"))
    subtree, = [x for x in nodes(full) if leaves(x) == set(winged)]
    backbones = list(resolve(subtree))
    certificate, witnesses, group_rows = {}, [], []
    replays = 0
    for name, matrix, silver in (("nexus_29", n, ("Thermobia",)), ("xls_taxon_shared_29", t, ("Thermobia",)),
                   ("xls_character_shared_29", c, ("Thermobia",)), ("xls_taxon_full_31", t, SILVER),
                   ("xls_character_full_31", c, SILVER)):
        tests, labels = [], []
        for topology in binary_trees((T, *silver, W)):
            for b in backbones:
                tests.append((O, substitute(topology, W, b)))
                labels.append(categories(topology, silver))
        scores = sankoff_scores(matrix, tests)
        for category in CATEGORIES:
            minimum = min(a for a, classes in zip(scores, labels, strict=True) if category in classes)
            assert minimum == fixed["full_backbone_scores"][name][category]["min_steps"]
        replays += len(tests)
        variants = []
        for silver_tree in binary_trees(silver):
            site, group = bounds(matrix, winged, silver_tree)
            for character, lo, hi in site:
                witnesses.append([name, to_newick(silver_tree), character, *map(int, lo), *map(int, hi)])
            for members, lo, hi in group:
                group_rows.append([name, to_newick(silver_tree), " ".join(map(str, members)), *map(int, lo), *map(int, hi)])
            variants.append({
                "silverfish_tree": to_newick(silver_tree),
                "independent_column_lower": np.sum([x[1] for x in site], axis=0).tolist(),
                "independent_column_upper": np.sum([x[2] for x in site], axis=0).tolist(),
                "shared_pattern_lower": np.sum([x[1] for x in group], axis=0).tolist(),
                "shared_pattern_upper": np.sum([x[2] for x in group], axis=0).tolist(),
                "distinct_winged_patterns": len(group),
            })
        certificate[name] = variants
    for filename, label, records in (("column_bounds.csv", "character_id_zero_based", witnesses),
                                    ("pattern_bounds.csv", "character_ids_zero_based", group_rows)):
        csv_file(args.output_dir / filename, ("matrix", "silverfish_tree", label, "lower_early", "lower_sister_winged",
                                             "upper_early", "upper_sister_winged"), records)
    out = {"compared_to": "sister_other_silverfish", "contrast_order": ["early_branch", "sister_winged"],
           "winged_taxa": len(winged), "independent_sankoff_tree_replays": replays, "bounds": certificate}
    (args.output_dir / "certificate.json").write_text(json.dumps(out, indent=2) + "\n")
    for name, items in certificate.items():
        print(name, [i["shared_pattern_lower"] for i in items], [i["shared_pattern_upper"] for i in items])
    print("Sankoff replays:", replays)


if __name__ == "__main__":
    main()
