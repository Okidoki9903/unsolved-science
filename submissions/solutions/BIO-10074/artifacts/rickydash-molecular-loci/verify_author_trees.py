#!/usr/bin/env python3
"""Check author-tree clade labels using a separate minimal Newick parser."""

from pathlib import Path
import argparse, json, re


def parse(text):
    tokens = re.findall(r"\(|\)|,|;|\[[^\]]*\]|:[^,();\[\]]+|[^,()\[\]:;\s]+", text)
    i = 0

    def read():
        nonlocal i
        children = []
        label = None
        comment = None
        if tokens[i] == "(":
            i += 1
            while True:
                children.append(read())
                if tokens[i] == ")":
                    i += 1
                    break
                assert tokens[i] == ","
                i += 1
        else:
            label = tokens[i]
            i += 1
        while i < len(tokens) and tokens[i] not in [",", ")", ";"]:
            tok = tokens[i]
            i += 1
            if tok.startswith("["):
                comment = tok[1:-1]
            elif not tok.startswith(":"):
                label = tok
        leaves = (
            {label} if not children else set().union(*(c["leaves"] for c in children))
        )
        return {
            "children": children,
            "label": label,
            "comment": comment,
            "leaves": leaves,
        }

    root = read()
    assert tokens[i] == ";"
    return root


def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle", type=Path, default=Path(__file__).resolve().parent)
    a = ap.parse_args()
    expected = json.loads((a.bundle / "author_tree_results.json").read_text())["rows"]
    checks = 0
    for row in expected:
        t = parse((a.bundle / "original_trees" / row["file"]).read_text())
        assert len(t["leaves"]) == row["leaf_count"]
        clades = [
            n for n in walk(t) if n["leaves"] == {"Trichole", "Thermobi", "Atelura_"}
        ]
        assert len(clades) == 1
        assert (
            float(clades[0]["comment"]) == row["focal_clade_bootstrap_label"] == 100.0
        )
        observed = {
            tuple(sorted(n["leaves"])): n["comment"]
            for n in walk(clades[0])
            if len(n["leaves"]) == 2
        }
        assert observed == {
            tuple(sorted(x["pair"])): x["node_comment"]
            for x in row["resolved_pairs_inside_silverfish"]
        }
        checks += 1
    print(
        json.dumps(
            {
                "passed": True,
                "independent_native_tree_clade_and_support_checks": checks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
