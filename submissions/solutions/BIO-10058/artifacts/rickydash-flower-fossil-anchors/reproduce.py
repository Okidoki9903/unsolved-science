"""Download pinned fossil workbooks, reproduce the diagnostic and independently verify it."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def benchmark(out):
    result = json.loads((out / "results/results.json").read_text())
    d, q, e = (result[k] for k in ("denominator", "reference_deletion", "early_tail"))
    with (out / "results/early_scenarios.csv").open(newline="") as f:
        scenarios = {r["scenario"]: r for r in csv.DictReader(f)}
    with (out / "results/family_summary.csv").open(newline="") as f:
        families = {r["family"]: r for r in csv.DictReader(f)}
    actual = dict(
        occurrence_rows=d["rows"],
        families=d["families"],
        reference_labels=d["reference_labels"],
        repeated_family_taxon_age_reference_rows=d["repeated_tuple_rows"],
        literal_missing_source_ids=d["literal_missing_source_ids"],
        family_reference_deletions=q["family_reference_combinations"],
        one_reference_families_losing_all_records=q["families_with_one_reference_losing_entire_record"],
        multiple_reference_families=q["multiple_reference_families"],
        multiple_reference_families_with_older_endpoint_loss=q["multiple_reference_families_with_max_endpoint_reduction"],
        multiple_reference_families_without_older_endpoint_loss=q["multiple_reference_families_unchanged_max_endpoint"],
        families_with_single_reference_for_oldest_possible_endpoint=q["families_with_single_reference_support_for_max_endpoint"],
        median_worst_single_reference_endpoint_loss_ma=q["median_max_endpoint_loss_all_multiple_reference_families_ma"],
        median_worst_loss_among_affected_families_ma=q["median_max_endpoint_loss_affected_families_ma"],
        Papaveraceae_worst_endpoint_loss_ma=float(families["Papaveraceae"]["maximum_max_endpoint_loss_after_one_reference_ma"]),
        Lardizabalaceae_worst_endpoint_loss_ma=float(families["Lardizabalaceae"]["maximum_max_endpoint_loss_after_one_reference_ma"]),
        early_tail_rows=e["rows"],
        early_tail_families=e["families"],
        early_tail_reference_labels=e["reference_labels"],
        early_tail_reproductive_rows=e["reproductive_rows"],
        early_tail_named_locality_groups=e["named_locality_groups"],
        early_tail_stratigraphic_formation_or_group_labels=e["stratigraphic_formation_or_group_labels"],
        early_tail_median_reported_age_width_ma=e["median_age_interval_width_ma"],
    )
    for tag, key in (
        ("all_archive", "full_archive_oldest_record_age_enclosure_ma"),
        ("without_Potomacapnos_family_anchor", "full_without_Potomacapnos"),
        ("without_Potomacapnos_and_Kajanthus_family_anchors", "full_without_Potomacapnos_and_Kajanthus"),
    ):
        actual[tag + "_enclosure_min_ma"], actual[tag + "_enclosure_max_ma"] = result[key]
    for tag, key in (
        ("early_reproductive", "early_reproductive"),
        ("early_reproductive_without_Figueira_da_Foz", "early_reproductive_without_Figueira_da_Foz"),
        ("early_reproductive_without_Potomac_Group", "early_reproductive_without_Potomac_Group"),
    ):
        s = scenarios[key]
        actual[tag + "_rows"] = int(s["retained_rows"])
        actual[tag + "_enclosure_min_ma"] = float(s["min_endpoint_ma"])
        actual[tag + "_enclosure_max_ma"] = float(s["max_endpoint_ma"])
    return actual


def run(cache, out):
    if sys.flags.optimize:
        raise RuntimeError("Run without -O: independent verification uses assertions.")
    if out == HERE or HERE in out.parents and out.name in {"data", "results"}:
        raise ValueError("Choose a separate output directory, such as rerun.")
    cache.mkdir(parents=True, exist_ok=True)
    (out / "data").mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "early_annotations.csv", out / "data/early_annotations.csv")
    subprocess.run([
        sys.executable, HERE / "extract.py", "--source-dir", cache,
        "--data-dir", out / "data",
    ], check=True)
    subprocess.run([sys.executable, HERE / "analyze.py", "--root", out], check=True)
    subprocess.run([
        sys.executable, HERE / "verify.py", "--root", out,
        "--archive", cache / "BBB_code_and_data.zip",
        "--publisher-xlsx", cache / "Supplementary_Table3.xlsx",
        "--output", out / "verification.json",
    ], check=True)
    actual = benchmark(out)
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        not isinstance(expected[k], (int, float)) or abs(actual[k]-expected[k]) > 1e-8
        for k in expected
    ):
        raise ValueError("The independently verified numerical benchmark differs.")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2, allow_nan=False)+"\n")
    files = {}
    for p in sorted(out.rglob("*")):
        if p.is_file() and p.name != "replay_manifest.json":
            files[str(p.relative_to(out))] = sha256(p.read_bytes()).hexdigest()
    (out / "replay_manifest.json").write_text(json.dumps({
        "status": "PASS", "benchmark_scalar_metrics": len(actual),
        "files_sha256": files,
    }, indent=2)+"\n")
    print(f"PASS: {len(actual)} benchmark values match after source and independent numerical verification.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path, help="Directory for the two pinned source downloads")
    p.add_argument("out", type=Path, help="Directory for regenerated data, results and receipts")
    a = p.parse_args()
    run(a.cache.resolve(), a.out.resolve())
