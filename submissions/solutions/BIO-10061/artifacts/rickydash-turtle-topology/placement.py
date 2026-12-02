"""Place one fossil on every edge of two fixed anatomical backbones."""

import argparse
import csv
import hashlib
from io import StringIO
import json
from pathlib import Path
import re
import subprocess

from Bio import Phylo
import numpy as np


TARGET = "Eunotosaurus_africanus"
OUTGROUP = "Whatcheeria_deltae"
TURTLES = frozenset("""Pappochelys_rosinae Eorhynchochelys_sinensis Odontochelys_semitestacea
Proterochersis_spp. Proganochelys_quenstedti Palaeochersis_talampayensis Australochelys_africanus
Kayentachelys_aprix""".split())
SOURCES = {
    "matrix.nex": ("https://osf.io/download/89zd7/", "d664698f181e01766925d6b3d5cdc467fbdbdf086010c514ad15d5c7f8ee69df"),
    "parsimony.nex": ("https://osf.io/download/nravd/", "b9458a26451f4c8b98a36e0ae79715c7370665c29b80d02327b95197eb471822"),
    "bayesian.tre": ("https://osf.io/download/vp7z6/", "efc2f5612c990e21766245c05f4e8dfb9cb66d72de2a81493d37d66cd73b35d8"),
}
INF = 10000


def fetch(cache):
    cache.mkdir(exist_ok=True, parents=True)
    for name, (url, checksum) in SOURCES.items():
        path = cache / name
        if not path.is_file():
            temp = cache / (name + ".part")
            subprocess.run(["curl", "-fsSL", "--retry", "2", "--max-time", "60", url, "-o", str(temp)], check=True)
            if hashlib.sha256(temp.read_bytes()).hexdigest() != checksum:
                raise ValueError(f"Downloaded checksum mismatch for {name}")
            temp.replace(path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
            raise ValueError(f"Cached checksum mismatch for {name}")


def parse_matrix(path):
    source = path.read_text()
    matrix = re.search(r"(?is)\n\s*MATRIX\s*\n(.*?)\n\s*;", source)[1]
    token = re.compile(r"\([^()]+\)|\{[^{}]+\}|[0-5?\-]")
    costs = {}
    for line in matrix.strip().splitlines():
        match = re.fullmatch(r"\s*'([^']+)'\s+(.+?)\s*", line)
        name, sequence = match.groups()
        tokens = token.findall(sequence)
        if len(tokens) != 962 or re.sub(r"\s+", "", token.sub("", sequence)):
            raise ValueError(f"Unrecognized character in {name}")
        local = np.zeros((len(tokens), 6), dtype=np.int32)
        for i, value in enumerate(tokens):
            if value not in ("?", "-"):
                states = [int(c) for c in value if c.isdigit()]
                local[i] = INF
                local[i, states] = 0
        costs[name.replace(" ", "_")] = local
    types = re.search(r"(?im)^\s*TYPESET\s+\*[^;]+;", source)[0]
    ordered = np.zeros(962, dtype=bool)
    assigned = set()
    for name, ranges in re.findall(r"\b(unord|ord):\s*([\d\s-]+)", types):
        for span in ranges.split():
            ends = [int(s) for s in span.split("-")]
            for n in range(ends[0], ends[-1] + 1):
                assert n not in assigned
                assigned.add(n)
                ordered[n - 1] = name == "ord"
    assert len(costs) == 226 and assigned == set(range(1, 963))
    return costs, ordered


def load_tree(path, matrix):
    text = path.read_text()
    tree = Phylo.read(StringIO(text[text.index("("):].split(";")[0] + ";"), "newick")
    nodes = list(tree.find_clades(order="preorder"))
    keys = {clade: i for i, clade in enumerate(nodes)}
    graph = {i: set() for i in range(len(nodes))}
    names = {}
    for clade, key in keys.items():
        if clade.is_terminal():
            names[key] = clade.name
        for child in clade.clades:
            other = keys[child]
            graph[key].add(other)
            graph[other].add(key)
    assert set(names.values()) == set(matrix)
    return graph, names


def suppress_degree_two(graph, names):
    for node in list(graph):
        if node not in names and len(graph[node]) == 2:
            a, b = graph.pop(node)
            graph[a].remove(node)
            graph[b].remove(node)
            graph[a].add(b)
            graph[b].add(a)
    assert all(len(n) != 2 for n in graph.values())


def load_backbone(path, matrix):
    graph, names = load_tree(path, matrix)
    leaf = next(k for k, name in names.items() if name == TARGET)
    parent, = graph.pop(leaf)
    graph[parent].remove(leaf)
    del names[leaf]
    suppress_degree_two(graph, names)
    return graph, names


def traverse(graph, root):
    order = [root]
    parent = {root: None}
    for node in order:
        for other in sorted(graph[node]):
            if other == parent[node]:
                continue
            assert other not in parent
            parent[other] = node
            order.append(other)
    assert len(order) == len(graph)
    return order, parent


def step_cost(ordered):
    diff = np.abs(np.arange(6)[:, None] - np.arange(6)[None, :])
    return np.where(ordered[:, None, None], diff[None, :, :], (diff != 0)[None, :, :]).astype(np.int32)


def extend(subtree, transition):
    return (subtree[:, None, :] + transition).min(axis=2)


def edge_profiles(graph, names, matrix, transition, focal_conditional=None):
    root = next(k for k, name in names.items() if name == OUTGROUP)
    order, parent = traverse(graph, root)
    zero = np.zeros_like(matrix[TARGET])
    local = {node: matrix[names[node]] if node in names else zero for node in graph}
    messages = {}
    descendant = {}
    for node in reversed(order):
        children = [k for k in graph[node] if k != parent[node]]
        side = {names[node]} if node in names else set()
        score = local[node].copy()
        for child in children:
            score += messages[child, node]
            side.update(descendant[child])
        descendant[node] = side
        if node != root:
            messages[node, parent[node]] = extend(score, transition)
    if focal_conditional is None:
        focal_conditional = matrix[TARGET]
    target_cost = extend(focal_conditional, transition)
    profiles, edges, labels = [], [], []
    for node in order:
        score = local[node].copy()
        for other in graph[node]:
            score += messages[other, node]
        for child in sorted(graph[node]):
            if child == parent[node]:
                continue
            left = extend(score - messages[child, node], transition)
            messages[node, child] = left
            profiles.append((left + messages[child, node] + target_cost).min(axis=1))
            edges.append((node, child))
            labels.append(frozenset(descendant[child]))
    return np.stack(profiles), edges, labels


def direct_graft(graph, names, matrix, transition, edge):
    """Independently graft the leaf and score the rooted tree from tips to root."""
    a, b = edge
    graft = {i: set(peers) for i, peers in graph.items()}
    attach = max(graft) + 1
    leaf = attach + 1
    graft[a].remove(b)
    graft[b].remove(a)
    graft[a].add(attach)
    graft[b].add(attach)
    graft[attach] = {a, b, leaf}
    graft[leaf] = {attach}
    tips = {**names, leaf: TARGET}
    order, parent = traverse(graft, attach)
    conditional = {}
    for u in reversed(order):
        scores = matrix[tips[u]].copy() if u in tips else np.zeros_like(matrix[TARGET])
        for v in graft[u]:
            if v == parent[u]:
                continue
            child_cost = conditional[v]
            for state in range(6):
                scores[:, state] += np.min(child_cost + transition[:, state, :], axis=1)
        conditional[u] = scores
    return conditional[attach].min(axis=1)


def compare(profiles, labels, select):
    scores = profiles[:, select].sum(axis=1)
    sister, = [i for i, side in enumerate(labels) if side == TURTLES]
    in_clade = np.array([side.issubset(TURTLES) for side in labels])
    best = int(scores.min())
    best_ids = np.flatnonzero(scores == best)
    result = {
        "best_steps": best, "best_edge_count": len(best_ids),
        "best_edge_descendants": [sorted(labels[i]) for i in best_ids],
        "best_turtle_related_steps": int(scores[in_clade].min()),
        "sister_to_eight_steps": int(scores[sister]),
        "best_turtle_related_excess": int(scores[in_clade].min() - best),
        "sister_to_eight_excess": int(scores[sister] - best),
    }
    return result, scores, sister, in_clade


def analyze(cache, out):
    matrix, ordered = parse_matrix(cache / "matrix.nex")
    summary = {"catalog_id": "BIO-10061", "taxa": len(matrix), "characters": len(ordered),
               "ordered_characters": int(ordered.sum()),
               "target_scored_characters": int(np.any(matrix[TARGET] != 0, axis=1).sum()), "backbones": {}}
    csv_rows = []
    for name, filename in (("parsimony", "parsimony.nex"), ("bayesian", "bayesian.tre")):
        graph, tips = load_backbone(cache / filename, matrix)
        pars = step_cost(ordered)
        profiles, edges, labels = edge_profiles(graph, tips, matrix, pars)
        all_sites = np.ones(962, dtype=bool)
        block_results = {}
        info, all_scores, sister, in_clade = compare(profiles, labels, all_sites)
        omit_scores = all_scores[:, None] - profiles
        margins = omit_scores[in_clade].min(axis=0) - omit_scores.min(axis=0)
        info["leave_one_character_out_clade_excess_range"] = [int(margins.min()), int(margins.max())]
        info["deletions_making_a_turtle_placement_optimal"] = int(np.count_nonzero(margins == 0))
        check_ids = {0, len(edges) // 2, len(edges) - 1, int(np.argmin(all_scores)), sister}
        for i in check_ids:
            np.testing.assert_array_equal(direct_graft(graph, tips, matrix, pars, edges[i]), profiles[i])
        block_results["all"] = info
        for part, keep in (("skull_jaw", np.arange(962) < 596), ("postcranial", np.arange(962) >= 596)):
            block_results[part], _, _, _ = compare(profiles, labels, keep)
        unordered_profiles, _, other_labels = edge_profiles(graph, tips, matrix, step_cost(~all_sites))
        assert labels == other_labels
        block_results["all_unordered"], _, _, _ = compare(unordered_profiles, labels, all_sites)
        for i, side in enumerate(labels):
            csv_rows.append({"backbone": name, "edge": i, "descendant_tips": len(side),
                             "descendant_names": "|".join(sorted(side)), "turtle_related": bool(in_clade[i]),
                             "steps": int(all_scores[i]), "skull_jaw_steps": int(profiles[i, :596].sum()),
                             "postcranial_steps": int(profiles[i, 596:].sum()),
                             "all_unordered_steps": int(unordered_profiles[i].sum())})
        summary["backbones"][name] = {"edges": len(edges), "turtle_related_edges": int(in_clade.sum()),
                                       "independent_graft_profiles_checked": len(check_ids),
                                       "analyses": block_results}
    out.mkdir(parents=True, exist_ok=True)
    (out / "results.json").write_text(json.dumps(summary, indent=2) + "\n")
    with (out / "edges.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=csv_rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(csv_rows)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    fetch(args.cache)
    metrics = analyze(args.cache, args.out)
    for label, item in metrics["backbones"].items():
        print(label, {k: v["best_turtle_related_excess"] for k, v in item["analyses"].items()})
