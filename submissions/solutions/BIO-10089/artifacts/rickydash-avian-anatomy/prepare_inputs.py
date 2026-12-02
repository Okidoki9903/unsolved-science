#!/usr/bin/env python3
"""Extract original public anatomy files and exact AVONET mass rows."""

from pathlib import Path
import argparse, hashlib, json, zipfile, urllib.request
import pandas as pd

ZIP_SHA = "5a0a5f80cf6a30daf9518e4483776df4cd8ca054b45a67e8cff593dc957750ef"
MASS_SHA = "eb645e83dddb40f1654a3e8d721998dbca76eff540231b7b809267c1e96f8d3e"
SOURCES = {
    "UW_LSOteam_July2020_RawAreaData.csv": "raw_areas.csv",
    "UW_LSOteam_July2020_LSOmetrics.csv": "authored_metrics.csv",
    "UW_LSOteam_Apr2020_PrunedTree.nex": "phylogeny.nex",
    "UW_LSOteam_July2020_LSOmetrics.m": "original_metric_code.m",
}


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--supplement", type=Path, required=True)
    ap.add_argument("--avonet", type=Path, required=True)
    ap.add_argument("--out", type=Path, default=root / "input")
    a = ap.parse_args()
    assert sha(a.supplement) == ZIP_SHA and sha(a.avonet) == MASS_SHA
    a.out.mkdir(parents=True, exist_ok=True)
    members = []
    with zipfile.ZipFile(a.supplement) as z:
        for src, dst in SOURCES.items():
            data = z.read(src)
            (a.out / dst).write_bytes(data)
            members.append(
                {
                    "original_member": src,
                    "file": dst,
                    "bytes": len(data),
                    "sha256": hashlib.sha256(data).hexdigest(),
                }
            )
    d = pd.read_csv(a.out / "authored_metrics.csv")
    d = d.map(lambda x: x.strip() if isinstance(x, str) else x)
    names = sorted(d.Epithet.unique())
    assert len(d) == 67 and len(names) == 44
    book = pd.read_excel(a.avonet, sheet_name="AVONET1_BirdLife")
    book["source_Excel_row"] = book.index + 2
    columns = [
        "Species1",
        "Family1",
        "Order1",
        "Mass",
        "Mass.Source",
        "Mass.Refs.Other",
        "Inference",
        "Traits.inferred",
        "Reference.species",
        "Total.individuals",
        "source_Excel_row",
    ]
    selected = []
    for name in names:
        lookup = name.replace("_", " ")
        rows = book[book.Species1.str.strip() == lookup]
        assert len(rows) == 1, (name, len(rows))
        row = rows.iloc[0][columns].to_dict()
        row["Epithet"] = name
        selected.append(row)
    f = pd.DataFrame(selected)
    assert f.Mass.gt(0).all()
    f.to_csv(a.out / "avonet_focal.csv", index=False)
    manifest = {
        "original_supplement": {
            "bytes": a.supplement.stat().st_size,
            "sha256": ZIP_SHA,
            "md5": hashlib.md5(a.supplement.read_bytes()).hexdigest(),
            "URL": "https://pmc-oa-opendata.s3.amazonaws.com/PMC7751001.1/obaa024_supplementary_data.zip",
            "license": "CC BY 4.0",
        },
        "original_AVONET": {
            "bytes": a.avonet.stat().st_size,
            "sha256": MASS_SHA,
            "md5": hashlib.md5(a.avonet.read_bytes()).hexdigest(),
            "URL": "https://api.figshare.com/v2/file/download/34480856",
            "version": "10.6084/m9.figshare.16586228.v7",
            "license": "CC BY 4.0",
        },
        "extracted_unchanged_members": members,
        "focal_AVONET": {
            "file": "avonet_focal.csv",
            "sha256": sha(a.out / "avonet_focal.csv"),
            "rows": len(f),
            "sheet": "AVONET1_BirdLife",
            "match_rule": "Exact author Epithet with underscore-to-space normalization; no fuzzy matches or hand-picked aliases",
        },
        "source_cell_rows": dict(zip(f.Epithet, [int(x) for x in f.source_Excel_row])),
    }
    (a.out / "extraction_manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n"
    )
    print(
        json.dumps(
            {
                "specimens": len(d),
                "species": len(names),
                "orders": int(f.Order1.nunique()),
                "matched_mass_rows": len(f),
                "inferred_masses": int((f["Mass.Source"] == "Inferred").sum()),
                "raw_area_units_not_used_for_size": True,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
