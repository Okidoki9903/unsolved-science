#!/usr/bin/env python3
"""Audit explicit relationships and labels in original author consensus trees."""

from pathlib import Path
import argparse, hashlib, json
from Bio import Phylo


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--trees", type=Path, default=root / "original_trees")
    ap.add_argument("--out", type=Path, default=root / "author_tree_results.json")
    a = ap.parse_args()
    manifest = json.loads((a.trees / "manifest.json").read_text())
    rows = []
    for item in sorted(manifest["files"], key=lambda x: x["file"]):
        p = a.trees / item["file"]
        assert sha(p) == item["sha256"]
        t = Phylo.read(p, "newick")
        names = [x.name for x in t.get_terminals()]
        assert len(names) == len(set(names))
        expected = ["Trichole", "Thermobi", "Atelura_"]
        assert set(expected + ["Machilis"]) <= set(names)
        t.root_with_outgroup("Machilis")
        node = t.common_ancestor(expected)
        clade = sorted(x.name for x in node.get_terminals())
        assert clade == sorted(expected)

        def shape(c):
            return (
                c.name
                if c.is_terminal()
                else "(" + ",".join(shape(x) for x in c.clades) + ")"
            )

        pairs = []
        for pair in [
            ("Thermobi", "Atelura_"),
            ("Trichole", "Thermobi"),
            ("Trichole", "Atelura_"),
        ]:
            m = t.common_ancestor(pair)
            if set(x.name for x in m.get_terminals()) == set(pair):
                pairs.append(
                    {
                        "pair": list(pair),
                        "node_comment": m.comment,
                        "parsed_confidence": m.confidence,
                    }
                )
        support = float(node.comment) if node.comment is not None else node.confidence
        rows.append(
            {
                "file": item["file"],
                "sha256": item["sha256"],
                "leaf_count": len(names),
                "rooted_using": "Machilis",
                "focal_clade_leaves": clade,
                "focal_clade_bootstrap_label": support,
                "focal_subtree": shape(node),
                "resolved_pairs_inside_silverfish": pairs,
            }
        )
    result = {
        "problem_id": "BIO-10074",
        "source": "Misof et al. 2014 Supplementary Archive 13, original author-pruned threshold-75 bootstrap consensus trees",
        "rows": rows,
        "scope": "These are stored published support labels, not recomputed bootstrap replicates. The four outputs share underlying data and are not four independent studies.",
        "original_outer_md5": "139509ae2703b4d78931760309c0cee7",
        "script_sha256": sha(__file__),
    }
    a.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
