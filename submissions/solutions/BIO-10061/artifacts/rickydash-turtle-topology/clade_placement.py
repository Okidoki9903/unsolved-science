"""Test alternative anatomical placements of the intact eight-turtle subtree."""

import argparse
import csv
import json
from pathlib import Path

import numpy as np

from placement import (OUTGROUP, TURTLES, edge_profiles, extend, fetch, load_tree, parse_matrix,
                       step_cost, suppress_degree_two, traverse)


ARCH = {"Limusaurus_inextricabilis", "Protosuchus_haughtoni"}
LEPID = {"Clevosaurus_hudsoni", "Eichstaettisaurus_schroederi"}


def roots_and_tips(graph, names):
    root = next(k for k, name in names.items() if name == OUTGROUP)
    order, parent = traverse(graph, root)
    desc = {}
    for node in reversed(order):
        tips = {names[node]} if node in names else set()
        for child in graph[node]:
            if child != parent[node]:
                tips.update(desc[child])
        desc[node] = frozenset(tips)
    return parent, desc


def detach_turtles(graph, names):
    parent, desc = roots_and_tips(graph, names)
    base, = [k for k, s in desc.items() if s == TURTLES]
    other = parent[base]
    turtle_nodes = {k for k, s in desc.items() if s <= TURTLES}
    assert len(turtle_nodes) >= len(TURTLES)
    turtle = {k: peers & turtle_nodes for k, peers in graph.items() if k in turtle_nodes}
    rest = {k: peers - turtle_nodes for k, peers in graph.items() if k not in turtle_nodes}
    assert base in graph[other] and other not in turtle_nodes
    remaining_tips = {k: n for k, n in names.items() if k not in turtle_nodes}
    assert len(remaining_tips) == 218
    suppress_degree_two(rest, remaining_tips)
    return base, turtle, rest, remaining_tips


def anchor_splits(graph, names):
    parent, desc = roots_and_tips(graph, names)
    ancestor = min((k for k, s in desc.items() if ARCH | LEPID <= s), key=lambda k: len(desc[k]))
    children = [desc[k] for k in graph[ancestor] if k != parent[ancestor]]
    arch, = [s for s in children if ARCH <= s]
    lepid, = [s for s in children if LEPID <= s]
    assert arch != lepid

    def classify(tips):
        if tips <= arch:
            return "archosaur_side"
        if tips <= lepid:
            return "lepidosaur_side"
        if tips < desc[ancestor]:
            return "unresolved_at_split"
        return "outside_split"

    return classify


def clade_conditional(turtle, root, names, matrix, transition):
    order, parent = traverse(turtle, root)
    subtrees = {}
    for node in reversed(order):
        score = matrix[names[node]].copy() if node in names else np.zeros_like(next(iter(matrix.values())))
        for child in turtle[node]:
            if child != parent[node]:
                score += extend(subtrees[child], transition)
        subtrees[node] = score
    return subtrees[root]


def score_restored(rest, turtle, base, edge, names, matrix, costs):
    """Build the complete graft, reroot on the fossil outgroup and rescore."""
    tree = {k: peers.copy() for k, peers in {**rest, **turtle}.items()}
    a, b = edge
    join = max(tree) + 1
    tree[a].remove(b)
    tree[b].remove(a)
    tree[a].add(join)
    tree[b].add(join)
    tree[base].add(join)
    tree[join] = {a, b, base}
    root = next(k for k, n in names.items() if n == OUTGROUP)
    order, parent = traverse(tree, root)
    state = {}
    for u in reversed(order):
        v = matrix[names[u]].copy() if u in names else np.zeros_like(next(iter(matrix.values())))
        for child in tree[u]:
            if child != parent[u]:
                for s in range(v.shape[1]):
                    v[:, s] += np.min(state[child] + costs[:, s, :], axis=1)
        state[u] = v
    return state[root].min(axis=1)


def main(cache, out):
    fetch(cache)
    matrix, ordered = parse_matrix(cache / "matrix.nex")
    result = {}
    edge_rows = []
    for label, filename in (("parsimony", "parsimony.nex"), ("bayesian", "bayesian.tre")):
        original, names = load_tree(cache / filename, matrix)
        base, turtle, rest, remaining = detach_turtles(original, names)
        classify = anchor_splits(rest, remaining)
        costs = step_cost(ordered)
        inner = clade_conditional(turtle, base, names, matrix, costs)
        profiles, edges, labels = edge_profiles(rest, remaining, matrix, costs, inner)
        groups = np.array([classify(side) for side in labels])
        full = profiles.sum(axis=1)
        check_ids = {0, len(edges) - 1}
        scores_by_part = {}
        for part, columns in (("all", slice(None)), ("skull_jaw", slice(0, 596)),
                              ("postcranial", slice(596, None))):
            scores = profiles[:, columns].sum(axis=1)
            by_group = {}
            for group in sorted(set(groups)):
                mask = groups == group
                best = int(scores[mask].min())
                ids = np.flatnonzero(mask & (scores == best))
                by_group[group] = {"edges": int(mask.sum()), "minimum_steps": best,
                                   "excess_over_best": int(best - scores.min()), "best_ties": len(ids),
                                   "first_best_edge": int(ids[0])}
                if part == "all":
                    check_ids.add(int(ids[0]))
            scores_by_part[part] = by_group
        for i in check_ids:
            np.testing.assert_array_equal(score_restored(rest, turtle, base, edges[i], names, matrix, costs),
                                          profiles[i])
        result[label] = {"edges": len(edges), "independent_graft_profiles_checked": len(check_ids),
                         "results": scores_by_part}
        for i, side in enumerate(labels):
            edge_rows.append({"backbone": label, "edge": i, "category": groups[i],
                              "descendant_names": "|".join(sorted(side)), "steps": int(full[i]),
                              "skull_jaw_steps": int(profiles[i, :596].sum()),
                              "postcranial_steps": int(profiles[i, 596:].sum())})
    out.mkdir(parents=True, exist_ok=True)
    (out / "clade-results.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "clade-edges.csv").open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=edge_rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(edge_rows)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache, args.out)
