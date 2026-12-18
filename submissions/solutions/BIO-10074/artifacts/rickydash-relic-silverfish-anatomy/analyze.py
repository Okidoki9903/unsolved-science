"""Score rival placements of Tricholepidion on the published pterygote backbone."""
import argparse
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import re
import struct
from urllib.request import urlopen

import numpy as np
import xlrd

BASE = "https://pmc-oa-opendata.s3.amazonaws.com/PMC3975249.1/"
PREFIX = "1742-9994-11-16-"
ALIASES = {"Gomphus": "Onychogomphus", "Periplaneata": "Periplaneta", "Macroxylea": "Macroxyela"}
T = "Tricholepidion"
W = "Pterygota"
O = "Machilis"
SILVER = ("Thermobia", "Lepisma", "Atelura")
CATEGORIES = ("any", "silverfish_clade", "sister_other_silverfish", "early_branch", "sister_winged")


def canonical(label):
    label = label.strip().rstrip("_")
    return ALIASES.get(label, label)


def read_sources(root, hashes):
    root.mkdir(parents=True, exist_ok=True)
    for suffix, digest in hashes.items():
        name = PREFIX + suffix
        path = root / name
        if not path.exists():
            with urlopen(BASE + name, timeout=45) as response:
                data = response.read()
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"Download integrity failed for {name}")
            path.write_bytes(data)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected data in {path}")
    book = xlrd.open_workbook(root / (PREFIX + "S2.XLS"))
    character_rows, taxon_rows = book.sheets()

    def code(value):
        return str(int(value)) if isinstance(value, float) and value.is_integer() else str(value).strip()

    matrix_t = {canonical(row[0]): "".join(code(x) for x in row[1:]) for row in
                (taxon_rows.row_values(i) for i in range(taxon_rows.nrows))}
    matrix_c = {}
    for i in range(4, character_rows.ncols):
        taxon = canonical(character_rows.cell_value(2, i).split()[0])
        matrix_c[taxon] = "".join(code(character_rows.cell_value(j, i)) for j in range(3, character_rows.nrows))
    source = (root / (PREFIX + "S3.NEX")).read_text()
    raw_block = re.search(r"(?is)\bMATRIX\s+(.+?)\s*;", source).group(1)
    matrix_n = {canonical(name): states for name, states in (line.split() for line in raw_block.splitlines())}
    if set(matrix_c) != set(matrix_t) or set(matrix_c) - set(matrix_n) != {"Lepisma", "Atelura"}:
        raise ValueError("Unexpected published taxon lists")
    if any(len(a) != 140 or set(a) - set("012345?-") for matrix in (matrix_c, matrix_t, matrix_n) for a in matrix.values()):
        raise ValueError("Unexpected character count or alphabet")
    desc = {int(character_rows.cell_value(i, 2)): character_rows.cell_value(i, 3) for i in range(3, character_rows.nrows)}
    return matrix_c, matrix_t, matrix_n, desc


def published_tree(path):
    """Read the branch vectors and labels directly from the original Windows metafile."""
    body = path.read_bytes()
    offset, lines, labels = 0, [], {}
    while offset < len(body):
        kind, size = struct.unpack_from("<II", body, offset)
        if size < 8 or offset + size > len(body):
            raise ValueError("Invalid EMF record")
        if kind == 27:  # EMR_MOVETOEX
            start = struct.unpack_from("<ii", body, offset + 8)
        if kind == 54:  # EMR_LINETO
            lines.append((start, struct.unpack_from("<ii", body, offset + 8)))
        if kind == 84:  # EMR_EXTTEXTOUTW
            x, y, number, at = struct.unpack_from("<iiII", body, offset + 36)
            label = body[offset + at:offset + at + 2 * number].decode("utf-16le").strip()
            if re.fullmatch(r"[A-Za-z_]+", label):
                labels[(x - 5, y + 9)] = canonical(label)
        offset += size
    children = defaultdict(list)
    for (child, bend), (start, parent) in zip(lines[:-1:2], lines[1:-1:2], strict=True):
        assert bend == start and child[1] == bend[1] and bend[0] == parent[0]
        children[parent].append(child)
    all_children = {point for ch in children.values() for point in ch}
    roots = children.keys() - all_children
    if len(roots) != 1 or set(labels) != all_children - children.keys():
        raise ValueError("Unmatched tree branches or labels")
    root, = roots
    assert lines[-1][0] == root and len(labels) == 29

    def tree(point):
        if point in labels:
            return labels[point]
        return tuple(tree(q) for q in children[point])

    return tree(root)


def leaves(tree):
    if isinstance(tree, str):
        return frozenset([tree])
    return frozenset().union(*(leaves(ch) for ch in tree))


def nodes(tree):
    yield tree
    if isinstance(tree, tuple):
        for child in tree:
            yield from nodes(child)


def binary_trees(names):
    """Unique unordered rooted binary trees on these labels, by root bipartition."""
    if len(names) == 1:
        yield names[0]
        return
    for n in range(len(names) - 1):
        for extras in combinations(names[1:], n):
            left = (names[0],) + extras
            right = tuple(x for x in names if x not in left)
            yield from product(binary_trees(left), binary_trees(right))


def resolve(tree):
    if isinstance(tree, str):
        yield tree
        return
    for children in product(*(resolve(ch) for ch in tree)):
        if len(children) == 2:
            yield children
        else:
            assert len(children) == 3
            a, b, c = children
            yield from ((a, (b, c)), (b, (a, c)), (c, (a, b)))


def to_newick(tree):
    if isinstance(tree, str):
        return tree
    return "(" + ",".join(map(to_newick, tree)) + ")"


def substitute(tree, name, replacement):
    if isinstance(tree, str):
        return replacement if tree == name else tree
    return tuple(substitute(child, name, replacement) for child in tree)


def categories(ingroup, classic_silver):
    all_s = frozenset(classic_silver)
    all_in = all_s | {T, W}
    clades = {leaves(node) for node in nodes(ingroup)}
    matches = ["any"]
    if all_s | {T} in clades:
        matches.append("silverfish_clade")
        if all_s in clades:
            matches.append("sister_other_silverfish")
    if all_s in clades and all_in - {T} in clades:
        matches.append("early_branch")
    if all_s in clades and {T, W} in clades:
        matches.append("sister_winged")
    return matches


def build_scorer(matrix):
    codes = {str(i): 1 << i for i in range(6)} | {"-": 63, "?": 63}

    @lru_cache(maxsize=None)
    def score(tree):
        if isinstance(tree, str):
            return np.array([codes[c] for c in matrix[tree]], dtype=np.uint8), np.zeros(140, dtype=np.int16)
        left, left_cost = score(tree[0])
        right, right_cost = score(tree[1])
        common = left & right
        return np.where(common, common, left | right), left_cost + right_cost + (common == 0)

    return score


def enumerate_scores(matrix, classic_silver, backbones):
    scorer = build_scorer(matrix)
    results = {name: [] for name in CATEGORIES}
    for candidate in binary_trees((T, *classic_silver, W)):
        cats = categories(candidate, classic_silver)
        for backbone in backbones:
            tree = (O, substitute(candidate, W, backbone))
            cost = scorer(tree)[1]
            for c in cats:
                results[c].append((cost, tree))
    return results


def describe(results):
    description, deletions = {}, {}
    for category, entries in results.items():
        costs = np.stack([c for c, _ in entries]).astype(int)
        totals = costs.sum(axis=1)
        best = int(totals.min())
        winners = np.flatnonzero(totals == best)
        description[category] = {
            "min_steps": best, "candidate_trees": len(entries), "attaining_best": len(winners),
            "example_tree": to_newick(entries[winners[0]][1]) + ";",
        }
        deletions[category] = np.min(totals[:, None] - costs, axis=0)
    delta = deletions["early_branch"] - deletions["sister_other_silverfish"]
    description["leave_one_character_out"] = dict(sorted(Counter(map(int, delta)).items()))
    return description, deletions


def csv_file(path, columns, data):
    with path.open("w", newline="") as stream:
        wr = csv.writer(stream, lineterminator="\n")
        wr.writerow(columns)
        wr.writerows(data)


def differences(left, right):
    return [(tax, i, a, b) for tax in sorted(left.keys() & right.keys())
            for i, (a, b) in enumerate(zip(left[tax], right[tax], strict=True)) if a != b]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source_dir", type=Path)
    ap.add_argument("output_dir", type=Path)
    args = ap.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    hashes = json.loads(Path(__file__).with_name("source_hashes.json").read_text())
    char_sheet, taxa_sheet, nexus, descriptions = read_sources(args.source_dir, hashes)
    full_tree = published_tree(args.source_dir / (PREFIX + "S6.EMF"))
    assert leaves(full_tree) == set(nexus)
    winged = set(nexus) - {O, T, "Thermobia"}
    backbone, = [node for node in nodes(full_tree) if leaves(node) == winged]
    resolved = list(resolve(backbone))
    assert len(resolved) == 3
    csv_file(args.output_dir / "coding_differences.csv", ("comparison", "taxon", "id_zero_based", "first", "second"),
             ((pair, *d) for pair, first, second in (("xlsx_character_to_taxon_sheet", char_sheet, taxa_sheet),
                       ("xls_taxon_sheet_to_nexus", taxa_sheet, nexus), ("xls_character_sheet_to_nexus", char_sheet, nexus))
              for d in differences(first, second)))
    variants = {
        "nexus_29": (nexus, ("Thermobia",)),
        "xls_taxon_shared_29": (taxa_sheet, ("Thermobia",)),
        "xls_character_shared_29": (char_sheet, ("Thermobia",)),
        "xls_taxon_full_31": (taxa_sheet, SILVER),
        "xls_character_full_31": (char_sheet, SILVER),
    }
    full, loo, pair_rows = {}, [], []
    for name, (matrix, silver) in variants.items():
        result = enumerate_scores(matrix, silver, resolved)
        full[name], deletion = describe(result)
        for i in range(140):
            loo.append([name, i, int(deletion["sister_other_silverfish"][i]), int(deletion["early_branch"][i])])
        for a, b in combinations(sorted(winged), 2):
            shortlist = enumerate_scores(matrix, silver, [(a, b)])
            basal, early = [min(int(c.sum()) for c, _ in shortlist[key])
                            for key in ("sister_other_silverfish", "early_branch")]
            pair_rows.append([name, a, b, basal, early, early - basal])
    csv_file(args.output_dir / "leave_one_out.csv", ("matrix", "removed_id_zero_based", "sister_steps", "early_steps"), loo)
    csv_file(args.output_dir / "winged_pairs.csv", ("matrix", "winged_a", "winged_b", "sister_steps", "early_steps", "early_minus_sister"), pair_rows)
    pair_summary = {}
    for name in variants:
        margins = [row[-1] for row in pair_rows if row[0] == name]
        pair_summary[name] = {"n": len(margins), "positive": sum(x > 0 for x in margins), "tie": margins.count(0),
                              "negative": sum(x < 0 for x in margins), "range": [min(margins), max(margins)]}
    output = {
        "problem_id": "BIO-10074", "source_tree": to_newick(full_tree) + ";",
        "winged_backbone": to_newick(backbone) + ";", "binary_backbone_resolutions": len(resolved),
        "dimensions": {"xls": [len(taxa_sheet), 140], "nexus": [len(nexus), 140]},
        "matrix_comparisons": {
            "xls_character_vs_taxon_sheet": differences(char_sheet, taxa_sheet),
            "xls_taxon_sheet_vs_nexus": dict(Counter(d[0] for d in differences(taxa_sheet, nexus))),
            "xls_character_sheet_vs_nexus": dict(Counter(d[0] for d in differences(char_sheet, nexus))),
            "workbook_only_taxa": sorted(set(taxa_sheet) - set(nexus)),
        },
        "full_backbone_scores": full, "all_325_winged_pair_sensitivity": pair_summary,
    }
    (args.output_dir / "results.json").write_text(json.dumps(output, indent=2) + "\n")
    for name, result in full.items():
        print(name, {category: result[category]["min_steps"] for category in CATEGORIES}, result["leave_one_character_out"], pair_summary[name])


if __name__ == "__main__":
    main()
