#!/usr/bin/env python3
"""Observed fossil-age enclosures and bibliographic-deletion diagnostics."""
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import statistics

ROOT = Path(__file__).resolve().parent


def enclosure(rows):
    if not rows:
        return None
    return [max(r["min_age_ma"] for r in rows), max(r["max_age_ma"] for r in rows)]


def write_csv(path, rows):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    args = ap.parse_args()
    root = args.root
    source = root / "data/fossil_occurrences.csv"
    rows = list(csv.DictReader(source.open()))
    for r in rows:
        r["publisher_row"] = int(r["publisher_row"])
        r["min_age_ma"], r["max_age_ma"] = float(r["min_age_ma"]), float(r["max_age_ma"])
        assert 0 <= r["min_age_ma"] <= r["max_age_ma"] <= 125
        assert r["max_age_ma"]-r["min_age_ma"] <= 20+1e-8
    assert len(rows) == 14571
    families = collections.defaultdict(list)
    for r in rows:
        families[r["family"]].append(r)
    assert len(families) == 198
    annotations = {int(r["publisher_row"]): r for r in csv.DictReader((root / "data/early_annotations.csv").open())}
    early = [r for r in rows if r["max_age_ma"] >= 110]
    assert {r["publisher_row"] for r in early} == set(annotations)
    for r in early:
        assert r["taxon"] == annotations[r["publisher_row"]]["taxon"]
    out = root / "results"
    out.mkdir(exist_ok=True)
    summaries, deletions = [], []
    for name, records in sorted(families.items()):
        refs = sorted({r["reference_id"] for r in records})
        base = enclosure(records)
        upper_refs = sorted({r["reference_id"] for r in records if r["max_age_ma"] == base[1]})
        lower_refs = sorted({r["reference_id"] for r in records if r["min_age_ma"] == base[0]})
        drops_upper, drops_lower = [], []
        for ref in refs:
            retained = [r for r in records if r["reference_id"] != ref]
            b = enclosure(retained)
            if b is not None:
                drops_lower.append(base[0]-b[0])
                drops_upper.append(base[1]-b[1])
            deletions.append(dict(family=name, removed_reference=ref, original_rows=len(records),
                retained_rows=len(retained), original_min_endpoint_ma=base[0], original_max_endpoint_ma=base[1],
                retained_min_endpoint_ma=b[0] if b else "", retained_max_endpoint_ma=b[1] if b else "",
                min_endpoint_loss_ma=base[0]-b[0] if b else "", max_endpoint_loss_ma=base[1]-b[1] if b else "",
                loses_entire_family_record=b is None))
        summaries.append(dict(family=name, rows=len(records), taxa=len({r["taxon"] for r in records}),
            references=len(refs), oldest_age_min_endpoint_ma=base[0], oldest_age_max_endpoint_ma=base[1],
            oldest_max_endpoint_supporting_references=len(upper_refs),
            oldest_min_endpoint_supporting_references=len(lower_refs),
            maximum_max_endpoint_loss_after_one_reference_ma=max(drops_upper) if drops_upper else "",
            maximum_min_endpoint_loss_after_one_reference_ma=max(drops_lower) if drops_lower else ""))
    write_csv(out / "family_summary.csv", summaries)
    write_csv(out / "family_reference_deletions.csv", deletions)
    reproductive = [r for r in early if annotations[r["publisher_row"]]["reproductive"].casefold() == "true"]
    scenarios = {
        "early_all": early,
        "early_reproductive": reproductive,
        "early_without_Potomacapnos_family_anchor": [r for r in early if r["taxon"] != "Potomacapnos_apeleutheron"],
        "early_without_Potomacapnos_and_Kajanthus_family_anchors": [r for r in early if r["taxon"] not in ["Potomacapnos_apeleutheron", "Kajanthus_lusitanicus"]],
        "early_reproductive_without_Figueira_da_Foz": [r for r in reproductive if annotations[r["publisher_row"]]["dependency_group"] != "Figueira da Foz Formation"],
        "early_reproductive_without_Potomac_Group": [r for r in reproductive if annotations[r["publisher_row"]]["dependency_group"] != "Potomac Group"],
    }
    scenario_rows = []
    for name, subset in scenarios.items():
        b = enclosure(subset)
        scenario_rows.append(dict(scenario=name, retained_rows=len(subset), families=len({r["family"] for r in subset}),
            min_endpoint_ma=b[0], max_endpoint_ma=b[1],
            interpretation="Reported-age enclosure of oldest represented entry in the selected early subset; not an origin or confidence interval"))
    write_csv(out / "early_scenarios.csv", scenario_rows)
    early_rows = []
    for r in sorted(early, key=lambda r: (-r["max_age_ma"], r["taxon"])):
        a = annotations[r["publisher_row"]]
        early_rows.append({**r, **{k:v for k,v in a.items() if k not in ["publisher_row", "taxon"]}})
    write_csv(out / "early_provenance.csv", early_rows)
    n_single = sum(r["references"] == 1 for r in summaries)
    multiple = [r for r in summaries if r["references"] > 1]
    affected = [r for r in multiple if r["maximum_max_endpoint_loss_after_one_reference_ma"] > 1e-9]
    unaffected = len(multiple)-len(affected)
    unique_tuples = {(r["family"], r["taxon"], r["min_age_ma"], r["max_age_ma"], r["reference_id"]) for r in rows}
    summary = dict(input_csv_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        denominator=dict(rows=len(rows), families=len(families), taxon_labels=len({r["taxon"] for r in rows}),
                         reference_labels=len({r["reference_id"] for r in rows}),
                         unique_family_taxon_age_reference_tuples=len(unique_tuples),
                         repeated_tuple_rows=len(rows)-len(unique_tuples),
                         literal_missing_source_ids=sum(r["source_id"] == "NA" for r in rows)),
        full_archive_oldest_record_age_enclosure_ma=enclosure(rows),
        full_without_Potomacapnos=enclosure([r for r in rows if r["taxon"] != "Potomacapnos_apeleutheron"]),
        full_without_Potomacapnos_and_Kajanthus=enclosure([r for r in rows if r["taxon"] not in ["Potomacapnos_apeleutheron", "Kajanthus_lusitanicus"]]),
        reference_deletion=dict(family_reference_combinations=len(deletions),
            families_with_one_reference_losing_entire_record=n_single,
            multiple_reference_families=len(multiple),
            multiple_reference_families_with_max_endpoint_reduction=len(affected),
            multiple_reference_families_unchanged_max_endpoint=unaffected,
            families_with_single_reference_support_for_max_endpoint=sum(r["oldest_max_endpoint_supporting_references"] == 1 for r in summaries),
            median_max_endpoint_loss_all_multiple_reference_families_ma=statistics.median(r["maximum_max_endpoint_loss_after_one_reference_ma"] for r in multiple),
            median_max_endpoint_loss_affected_families_ma=statistics.median(r["maximum_max_endpoint_loss_after_one_reference_ma"] for r in affected),
            maximum_endpoint_loss_ma=max(r["maximum_max_endpoint_loss_after_one_reference_ma"] for r in multiple),
            note="One bibliographic-label deletion, not an estimate of collecting completeness or independent formations."),
        early_tail=dict(selection="MaxAge >= 110 Ma in the archived compilation", rows=len(early),
            families=len({r["family"] for r in early}), reference_labels=len({r["reference_id"] for r in early}),
            reproductive_rows=len(reproductive), vegetative_rows=len(early)-len(reproductive),
            named_locality_groups=len({annotations[r["publisher_row"]]["site"] for r in early}),
            stratigraphic_formation_or_group_labels=len({annotations[r["publisher_row"]]["dependency_group"] for r in early}),
            median_age_interval_width_ma=statistics.median(r["max_age_ma"]-r["min_age_ma"] for r in early)),
        scientific_scope="Fragility of observed records assigned to extant families; neither a new angiosperm origin estimate nor a recovery-rate fit.")
    (out / "results.json").write_text(json.dumps(summary, indent=2, allow_nan=False)+"\n")
    print(json.dumps(summary, indent=2))
    print(json.dumps(scenario_rows, indent=2))


if __name__ == "__main__":
    main()
