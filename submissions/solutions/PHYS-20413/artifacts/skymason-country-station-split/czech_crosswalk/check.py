"""Rebuild the Czech spatial screen and verify the published agency identifiers."""
import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
META = HERE.parent / "metadata"
sys.path.insert(0, str(META))
from audit import Gauge, audit, distance, read_stations, split, write_csv


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=META / "data")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    checksums = json.loads((META / "inputs.sha256.json").read_text())
    stations, _ = read_stations(args.data, checksums)
    sources = json.loads((HERE / "sources.json").read_text())
    lamah_checksum = hashlib.sha256((args.data / "attributes_other_lamah.csv").read_bytes()).hexdigest()
    require(lamah_checksum == sources["version_1_6_lamah_sha256"], "The 1.5 and 1.6 LamaH station tables differ")
    core = [s for s in stations if s.country == "CZ" and s.dataset == "lamah"]
    extension = [s for s in stations if s.country == "CZ" and s.dataset == "grdc"]
    candidates = {(c.id, g.id): (c, g) for c in core for g in extension if distance(c, g) <= 0.5}
    with (HERE / "agency_evidence.csv").open(encoding="utf8", newline="") as stream:
        evidence = list(csv.DictReader(stream))
    require(len(evidence) == len(candidates) and
            {(row["lamah_id"], row["grdc_id"]) for row in evidence} == set(candidates),
            "Every spatial candidate must have corresponding agency evidence")
    require(len({r["lamah_id"] for r in evidence}) == len(evidence) and
            len({r["grdc_id"] for r in evidence}) == len(evidence), "Non-unique crosswalk")
    _, exact_pairs, assignments = audit(stations)
    groups = {r["source_id"]:r["group_split"] for r in assignments}
    already_matched = {(r["core_id"],r["grdc_id"]) for r in exact_pairs}
    output = []
    for row in evidence:
        c, g = candidates[row["lamah_id"],row["grdc_id"]]
        require((c.id, g.id) not in already_matched, "This link is already in the exact-ID pairs")
        require(g.national_id == row["yearbook_db_code"] == row["grdc_nat_id"], "GRDC and yearbook codes disagree")
        require(row["yearbook_stream_code"].startswith(row["profile_stream_code"]+"-"), "Agency hydrological codes disagree")
        fixed = Gauge("national", "CHMI", "CZ", g.national_id, float(row["profile_lat"]), float(row["profile_lon"]))
        ds = distance(c, fixed), distance(g, fixed)
        require(max(ds) <= 1, "A national position falls outside the 1 km evidence check")
        output.append(dict(lamah_id=c.id, grdc_id=g.id, flood_profile=row["flood_profile"],
            national_db_code=g.national_id, core_extension_km=round(distance(c,g),6),
            core_to_agency_km=round(ds[0],6), extension_to_agency_km=round(ds[1],6),
            exact_id_group_split_crosses=int(groups[c.id] != groups[g.id]),
            joined_group_partition=split(min(c.id,g.id))))
    write_csv(args.out/"checked_pairs.csv",output)
    summary = dict(lamah_czech_rows=len(core),grdc_czech_rows=len(extension),new_czech_pairs=len(output),
        maximum_core_to_extension_km=max(r["core_extension_km"] for r in output),
        maximum_core_to_agency_km=max(r["core_to_agency_km"] for r in output),
        maximum_extension_to_agency_km=max(r["extension_to_agency_km"] for r in output),
        new_pairs_separated_by_previous_group_split=sum(r["exact_id_group_split_crosses"] for r in output),
        previous_lamah_exact_pairs=sum(r["core_dataset"] == "lamah" for r in exact_pairs),
        previous_total_exact_pairs=len(exact_pairs))
    summary["lamah_pairs_in_combined_crosswalk"] = summary["previous_lamah_exact_pairs"] + len(output)
    summary["all_pairs_in_combined_crosswalk"] = len(exact_pairs) + len(output)
    (args.out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))

if __name__ == "__main__":
    main()
