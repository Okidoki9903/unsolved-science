#!/usr/bin/env python3
"""Exact quartet parsimony patterns in original masked insect ortholog alignments.
Enumerates all three quartet topologies; does not fit ML/MSC evolutionary models.
"""

from pathlib import Path
import argparse, gzip, hashlib, importlib.metadata, json, sys
import numpy as np
import pandas as pd

SEED = 20261202
AA = "ACDEFGHIKLMNPQRSTVWY"
GROUPS = ["AGPST", "C", "DENQ", "FWY", "HKR", "ILMV"]
T = "Tricholepidion gertschi"
E = ["Thermobia domestica", "Atelura formicaria"]
O = ["Machilis hrabei", "Meinertellus cundinamarcensis"]
P = [
    "Ephemera danica",
    "Epiophlebia superstes",
    "Periplaneta americana",
    "Tetrix subulata",
    "Drosophila melanogaster",
    "Apis mellifera",
    "Tribolium castaneum",
    "Bombyx mori",
]
SPLITS = ["TE_PO", "TO_EP", "TP_EO"]


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, x):
    Path(p).write_text(json.dumps(x, indent=2, allow_nan=False) + "\n")


def count(q):
    valid = np.all(q < 255, axis=0)
    x = q[:, valid]
    n = x.shape[1]
    if not n:
        return [0, 0, 0], 0, 0, 0
    a, b, c, d = x
    h0 = (a == b) & (c == d) & (a != c)
    h1 = (a == d) & (b == c) & (a != b)
    h2 = (a == c) & (b == d) & (a != b)
    support = [int(h.sum()) for h in [h0, h1, h2]]
    sortedx = np.sort(x, axis=0)
    baseline = int(np.sum(sortedx[1:] != sortedx[:-1])) + sum(support)
    return support, n, baseline, int(np.all(x == x[0], axis=0).sum())


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", type=Path, default=root / "focal_alignments.json.gz")
    ap.add_argument("--out", type=Path, default=root / "pattern_results")
    ap.add_argument("--bootstrap", type=int, default=2000)
    a = ap.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    records = json.loads(gzip.decompress(a.input.read_bytes()))
    assert len(records) == 1478
    lut = np.full(256, 255, dtype=np.uint8)
    for i, x in enumerate(AA):
        lut[ord(x)] = i
    recode = np.full(256, 255, dtype=np.uint8)
    for i, group in enumerate(GROUPS):
        for letter in group:
            recode[AA.index(letter)] = i
    panels = [
        {"panel": f"E{ei + 1}_O{oi + 1}_P{pi + 1}", "E": e, "O": o, "P": p}
        for ei, e in enumerate(E)
        for oi, o in enumerate(O)
        for pi, p in enumerate(P)
    ]
    rows = []
    for record in records:
        length = record["alignment_length"]
        seqs = record["sequences"]
        arr = {
            name: lut[np.frombuffer(s.encode("ascii"), dtype=np.uint8)]
            for name, s in seqs.items()
        }
        assert all(len(x) == length for x in arr.values())
        for panel in panels:
            names = [T, panel["E"], panel["P"], panel["O"]]
            q = np.vstack(
                [arr.get(name, np.full(length, 255, dtype=np.uint8)) for name in names]
            )
            missing = 4 - sum(name in seqs for name in names)
            for encoding, x in [("aa20", q), ("biochemical6", recode[q])]:
                supports, n, base, constant = count(x)
                maxima = np.flatnonzero(np.array(supports) == max(supports))
                vote = (
                    "uninformative"
                    if sum(supports) == 0
                    else (SPLITS[int(maxima[0])] if len(maxima) == 1 else "tie")
                )
                rows.append(
                    {
                        "gene": record["gene"],
                        "panel": panel["panel"],
                        "encoding": encoding,
                        "alignment_length": length,
                        "missing_taxon_records": missing,
                        "complete_sites": n,
                        "constant_complete_sites": constant,
                        "informative_22_sites": sum(supports),
                        "support_TE_PO": supports[0],
                        "support_TO_EP": supports[1],
                        "support_TP_EO": supports[2],
                        "score_TE_PO": base - supports[0],
                        "score_TO_EP": base - supports[1],
                        "score_TP_EO": base - supports[2],
                        "unique_maximum_parsimony_quartet": vote,
                    }
                )
    profiles = pd.DataFrame(rows)
    profiles.to_csv(
        a.out / "gene_profiles.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    summaries = []
    for (panel, encoding), block in profiles.groupby(["panel", "encoding"], sort=True):
        for sensitivity in [
            "all_usable",
            "min50_complete_min10_informative",
            "min500_complete",
        ]:
            if sensitivity == "all_usable":
                use = block.complete_sites >= 1
            elif sensitivity == "min50_complete_min10_informative":
                use = (block.complete_sites >= 50) & (block.informative_22_sites >= 10)
            else:
                use = block.complete_sites >= 500
            b = block.loc[use]
            total = [int(b["support_" + h].sum()) for h in SPLITS]
            n = len(b)
            means = {}
            cis = {}
            for other in ["TO_EP", "TP_EO"]:
                margin = (b.support_TE_PO - b["support_" + other]).to_numpy(float)
                estimate = float(margin.mean()) if n else None
                interval = None
                if n:
                    rng = np.random.default_rng(SEED)
                    # Bounded batches avoid a large bootstrap allocation.
                    samples = []
                    for start in range(0, a.bootstrap, 100):
                        draws = rng.integers(
                            0, n, size=(min(100, a.bootstrap - start), n)
                        )
                        samples.extend(margin[draws].mean(axis=1).tolist())
                    interval = np.quantile(samples, [0.025, 0.975]).tolist()
                means["TE_minus_" + other] = estimate
                cis["TE_minus_" + other] = interval
            votes = {
                h: int((b.unique_maximum_parsimony_quartet == h).sum())
                for h in [*SPLITS, "tie", "uninformative"]
            }
            summaries.append(
                {
                    "panel": panel,
                    "encoding": encoding,
                    "sensitivity": sensitivity,
                    "input_genes": 1478,
                    "selected_genes": n,
                    "genes_with_missing_taxon_record": int(
                        (block.missing_taxon_records > 0).sum()
                    ),
                    "genes_without_complete_site": int(
                        (block.complete_sites == 0).sum()
                    ),
                    "genes_with_complete_sites_but_no_informative_22": int(
                        (
                            (block.complete_sites > 0)
                            & (block.informative_22_sites == 0)
                        ).sum()
                    ),
                    "complete_sites": int(b.complete_sites.sum()),
                    "informative_22_sites": sum(total),
                    "informative_site_support": dict(zip(SPLITS, total)),
                    "gene_quartet_counts": votes,
                    "mean_informative_site_margin_per_selected_locus": means,
                    "conditional_locus_bootstrap_95pct_intervals": cis,
                }
            )
        base = next(
            s
            for s in summaries
            if s["panel"] == panel
            and s["encoding"] == encoding
            and s["sensitivity"] == "all_usable"
        )
        print(
            panel,
            encoding,
            "usable",
            base["selected_genes"],
            "site-support",
            base["informative_site_support"],
            "gene-quartets",
            base["gene_quartet_counts"],
            flush=True,
        )
    result = {
        "problem_id": "BIO-10074",
        "analysis_kind": "exact_quartet_parsimony_on_original_masked_amino_acid_loci",
        "seed": SEED,
        "bootstrap_replicates": a.bootstrap,
        "input_sha256": sha(a.input),
        "input_loci": len(records),
        "fixed_taxa": {"T": T, "E": E, "O": O, "P": P},
        "panels": panels,
        "encodings": {"aa20": AA, "biochemical6": GROUPS},
        "models": {
            "TE_PO": "Tricholepidion and other silverfish; winged insect and archaeognathan",
            "TO_EP": "Tricholepidion basal to other silverfish plus winged insects when rooted at archaeognathan",
            "TP_EO": "Tricholepidion and winged insect; other silverfish and archaeognathan",
        },
        "summaries": summaries,
        "mathematical_scope": "For four taxa and unordered unit costs, every complete two-state 2:2 site favors exactly one quartet by one step. Other complete sites, and sites with an entirely unknown terminal under full ambiguity coding, do not distinguish the three topologies. Thus these quartet parsimony rankings are exact for the declared coding; no heuristic tree search is used.",
        "limits": [
            "Maximum-parsimony site signal is not a model-based gene-concordance factor or an incomplete-lineage-sorting estimate",
            "Parsimony can be misled by homoplasy, long-branch attraction and compositional heterogeneity",
            "The same loci and focal species recur across panels; panels are taxon sensitivity checks, not independent replicates",
            "Gene bootstrap intervals condition on this aligned locus collection and fixed taxa and are not clade bootstrap support",
            "No new full 144-taxon maximum-likelihood, coalescent or amino-acid model fit was performed",
            "Taxonomic rank and naming remain separate from the explicit rooted relation",
        ],
        "versions": {
            "python": sys.version,
            "numpy": importlib.metadata.version("numpy"),
            "pandas": importlib.metadata.version("pandas"),
        },
    }
    save(a.out / "results.json", result)
    pd.DataFrame(
        [
            {k: v for k, v in x.items() if not isinstance(v, (dict, list))}
            for x in summaries
        ]
    ).to_csv(a.out / "summary.csv", index=False)
    save(
        a.out / "verification.json",
        {
            "passed": True,
            "script_sha256": sha(__file__),
            "input_sha256": sha(a.input),
            "protocol_sha256": sha(root / "molecular_protocol.json"),
            "result_sha256": sha(a.out / "results.json"),
            "profile_rows": len(profiles),
            "summary_rows": len(summaries),
        },
    )


if __name__ == "__main__":
    main()
