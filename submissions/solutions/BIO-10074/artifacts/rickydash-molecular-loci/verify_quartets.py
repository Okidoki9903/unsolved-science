#!/usr/bin/env python3
"""Independent scalar parsimony and summary checks for the quartet audit."""

from pathlib import Path
from itertools import product
from collections import Counter
import argparse, gzip, hashlib, json
import numpy as np
import pandas as pd

SPLITS = ["TE_PO", "TO_EP", "TP_EO"]
PAIRS = [((0, 1), (2, 3)), ((0, 3), (1, 2)), ((0, 2), (1, 3))]
AA = set("ACDEFGHIKLMNPQRSTVWY")
GROUPS = ["AGPST", "C", "DENQ", "FWY", "HKR", "ILMV"]
RECODE = {letter: str(i) for i, g in enumerate(GROUPS) for letter in g}


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def oracle(site):
    states = sorted(set(x for x in site if x is not None)) or [0]
    costs = []
    for left, right in PAIRS:
        best = 99
        for a, b in product(states, repeat=2):
            cost = int(a != b)
            for i in left:
                cost += int(site[i] is not None and site[i] != a)
            for i in right:
                cost += int(site[i] is not None and site[i] != b)
            best = min(best, cost)
        costs.append(best)
    return costs


def informative(site):
    support = [0, 0, 0]
    if None not in site:
        c = Counter(site)
        if sorted(c.values()) == [2, 2]:
            for k, (l, r) in enumerate(PAIRS):
                support[k] = int(site[l[0]] == site[l[1]] and site[r[0]] == site[r[1]])
    return support


def main():
    ap = argparse.ArgumentParser()
    root = Path(__file__).resolve().parent
    ap.add_argument("--bundle", type=Path, default=root)
    ap.add_argument("--archive", type=Path)
    a = ap.parse_args()
    root = a.bundle
    unit = 0
    for site in product([0, 1, 2, 3, None], repeat=4):
        exact = oracle(site)
        support = informative(site)
        for h in range(3):
            for k in range(3):
                assert exact[h] - exact[k] == support[k] - support[h]
        if None in site:
            assert len(set(exact)) == 1
        unit += 1
    extraction = json.loads((root / "extraction_manifest.json").read_text())
    assert extraction["outer_archive"]["full_archive_verified"] is True
    assert extraction["focal_alignment_sha256"] == sha(
        root / "focal_alignments.json.gz"
    )
    records = json.loads(
        gzip.decompress((root / "focal_alignments.json.gz").read_bytes())
    )
    byid = {r["gene"]: r for r in records}
    r = json.loads((root / "pattern_results/results.json").read_text())
    p = pd.read_csv(root / "pattern_results/gene_profiles.csv.gz")
    assert len(records) == r["input_loci"] == 1478
    assert len(p) == 1478 * 32 * 2
    panelmap = {x["panel"]: x for x in r["panels"]}
    # Scalar direct count checks cover both encodings and distributed genes/panels.
    eligible = p[p.informative_22_sites > 0]
    checked = 0
    positions = np.unique(
        np.linspace(0, len(eligible) - 1, min(100, len(eligible))).astype(int)
    )
    for pos in positions:
        row = eligible.iloc[pos]
        rec = byid[row.gene]
        panel = panelmap[row.panel]
        taxa = [r["fixed_taxa"]["T"], panel["E"], panel["P"], panel["O"]]
        sequences = [
            rec["sequences"].get(t, "-" * rec["alignment_length"]) for t in taxa
        ]
        counts = [0, 0, 0]
        n = 0
        base = 0
        for chars in zip(*sequences):
            if any(x not in AA for x in chars):
                continue
            site = (
                tuple(RECODE[c] for c in chars)
                if row.encoding == "biochemical6"
                else chars
            )
            n += 1
            sup = informative(site)
            counts = [x + y for x, y in zip(counts, sup)]
            base += len(set(site)) - 1 + sum(sup)
        assert n == row.complete_sites
        assert counts == [int(row["support_" + h]) for h in SPLITS]
        assert [base - x for x in counts] == [int(row["score_" + h]) for h in SPLITS]
        checked += 1
    summaries = 0
    for s in r["summaries"]:
        b = p[(p.panel == s["panel"]) & (p.encoding == s["encoding"])]
        if s["sensitivity"] == "all_usable":
            b = b[b.complete_sites >= 1]
        elif s["sensitivity"] == "min50_complete_min10_informative":
            b = b[(b.complete_sites >= 50) & (b.informative_22_sites >= 10)]
        else:
            b = b[b.complete_sites >= 500]
        assert len(b) == s["selected_genes"]
        assert [int(b["support_" + h].sum()) for h in SPLITS] == list(
            s["informative_site_support"].values()
        )
        assert dict(Counter(b.unique_maximum_parsimony_quartet)) == {
            k: v for k, v in s["gene_quartet_counts"].items() if v
        }
        for other in SPLITS[1:]:
            mean = (
                None
                if not len(b)
                else float((b.support_TE_PO - b["support_" + other]).mean())
            )
            assert (
                mean
                == s["mean_informative_site_margin_per_selected_locus"][
                    "TE_minus_" + other
                ]
            )
        summaries += 1
    v = json.loads((root / "pattern_results/verification.json").read_text())
    assert v["script_sha256"] == sha(Path(__file__).with_name("quartet_patterns.py"))
    assert v["input_sha256"] == sha(root / "focal_alignments.json.gz")
    assert v["result_sha256"] == sha(root / "pattern_results/results.json")
    assert v["protocol_sha256"] == sha(
        Path(__file__).with_name("molecular_protocol.json")
    )
    c_checks = 0
    c_result = root / "final_c_results/results.json"
    if c_result.exists():
        cr = json.loads(c_result.read_text())
        cd = json.loads(
            gzip.decompress(
                (root / "final_c_results/focal_final_C.json.gz").read_bytes()
            )
        )
        assert cd["source"]["outer_archive_fully_verified"] is True
        for row in cr["rows"]:
            if row["panel"] not in ["E1_O1_P1", "E2_O2_P8"]:
                continue
            panel = panelmap[row["panel"]]
            taxa = [r["fixed_taxa"]["T"], panel["E"], panel["P"], panel["O"]]
            sequences = [cd["record"]["sequences"][t] for t in taxa]
            totals = [0, 0, 0]
            n = 0
            for chars in zip(*sequences):
                if any(x not in AA for x in chars):
                    continue
                site = (
                    tuple(RECODE[c] for c in chars)
                    if row["encoding"] == "biochemical6"
                    else chars
                )
                n += 1
                sup = informative(site)
                totals = [x + y for x, y in zip(totals, sup)]
            assert n == row["complete_sites"]
            assert totals == [row["informative_site_support"][h] for h in SPLITS]
            c_checks += 1
    sourcecheck = False
    if a.archive:
        with a.archive.open("rb") as f:
            md5 = hashlib.file_digest(f, "md5").hexdigest()
        assert md5 == "139509ae2703b4d78931760309c0cee7"
        sourcecheck = True
    filechecks = 0
    if (root / "repro.json").exists():
        for item in json.loads((root / "repro.json").read_text())["files"]:
            assert sha(root / item["path"]) == item["sha256"], item["path"]
            filechecks += 1
    print(
        json.dumps(
            {
                "passed": True,
                "exhaustive_site_pattern_cases": unit,
                "scalar_original_gene_panel_encoding_checks": checked,
                "scalar_final_C_panel_encoding_checks": c_checks,
                "summary_rows_checked": summaries,
                "profile_rows": len(p),
                "original_archive_md5_checked": sourcecheck,
                "deliverable_hashes_checked": filechecks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
