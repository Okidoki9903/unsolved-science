"""Audit national station identifiers and train/test leakage on two fixed Caravan releases.
Usage: python audit.py --data path/to/the/nine/csvs --out results
The logical experiment is independent of input row order. Split convention is specified below.
"""

import argparse
import csv
import hashlib
import json
import math
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

CORE = ("camels", "camelsaus", "camelsbr", "camelscl", "camelsgb", "hysets", "lamah")
COUNTRY = {
    "Australia": "AU",
    "Austria": "AT",
    "Brazil": "BR",
    "Canada": "CA",
    "Chile": "CL",
    "Czech Republic": "CZ",
    "England": "GB",
    "Germany": "DE",
    "Great Britain": "GB",
    "Lichtenstein": "LI",
    "Mexico": "MX",
    "Scotland": "GB",
    "Switzerland": "CH",
    "United States of America": "US",
    "Wales": "GB",
}
MISSING = {"", "-", "-999", "NA", "N/A"}
PUBLISHED = {
    "camels": 69,
    "camelsaus": 191,
    "camelsbr": 202,
    "camelscl": 0,
    "camelsgb": 0,
    "hysets": 944,
    "lamah": 183,
}
HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Gauge:
    id: str
    dataset: str
    country: str
    national_id: str
    lat: float
    lon: float


def verified_rows(folder, name, checksums):
    path = folder / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != checksums[name]:
        raise ValueError(f"Unexpected input version: {name}")
    with path.open(encoding="utf-8-sig", newline="") as fh:
        return list(csv.DictReader(fh))


def read_stations(folder, checksums):
    stations = []
    for source in CORE:
        for row in verified_rows(folder, f"attributes_other_{source}.csv", checksums):
            prefix, national_id = row["gauge_id"].split("_", 1)
            if prefix != source or not national_id:
                raise ValueError(row["gauge_id"])
            stations.append(
                Gauge(
                    row["gauge_id"],
                    source,
                    COUNTRY[row["country"]],
                    national_id,
                    float(row["gauge_lat"]),
                    float(row["gauge_lon"]),
                )
            )
    extra = verified_rows(folder, "attributes_additional_grdc.csv", checksums)
    coords = verified_rows(folder, "attributes_other_grdc.csv", checksums)
    by_id = {r["gauge_id"]: r for r in extra}
    coords_by_id = {r["gauge_id"]: r for r in coords}
    inventory_name = "grdc_timeseries_ids.txt"
    inventory = (folder / inventory_name).read_bytes()
    if hashlib.sha256(inventory).hexdigest() != checksums[inventory_name]:
        raise ValueError("Unexpected GRDC archive inventory")
    ids = inventory.decode("ascii").splitlines()
    if (
        len(ids) != len(set(ids))
        or len(extra) != len(by_id)
        or len(coords) != len(coords_by_id)
        or set(ids) != set(coords_by_id)
    ):
        raise ValueError("GRDC inventory and coordinate IDs do not align")
    missing = sorted(set(ids) - set(by_id))
    extra_only = sorted(set(by_id) - set(ids))
    for rid in ids:
        coord = coords_by_id[rid]
        attr = by_id.get(rid, {})
        stations.append(
            Gauge(
                rid,
                "grdc",
                attr.get("country", "").strip(),
                attr.get("nat_id", "").strip(),
                float(coord["gauge_lat"]),
                float(coord["gauge_lon"]),
            )
        )
    if len({s.id for s in stations}) != len(stations):
        raise ValueError("nonunique source IDs")
    return stations, {
        "time_series_without_same_id_in_national_table": missing,
        "national_table_ids_without_same_id_in_time_series": extra_only,
    }


def key(s):
    # Missing identifiers never create a group. Preserve national case and leading zeros.
    if s.country and s.national_id.upper() not in MISSING:
        return ("station", s.country, s.national_id)
    return ("record", s.id)


def split(record):
    value = hashlib.sha256(("PHYS-20413/v1|" + record).encode("utf-8")).digest()
    return "test" if 5 * int.from_bytes(value, "big") < (1 << 256) else "train"


def distance(a, b):
    l1, p1, l2, p2 = map(math.radians, (a.lat, a.lon, b.lat, b.lon))
    h = (
        math.sin((l2 - l1) / 2) ** 2
        + math.cos(l1) * math.cos(l2) * math.sin((p2 - p1) / 2) ** 2
    )
    return 2 * 6371.0088 * math.asin(math.sqrt(min(1, h)))


def audit(stations):
    clusters = defaultdict(list)
    for s in stations:
        clusters[key(s)].append(s)
    before = {s.id: split(s.id) for s in stations}
    after = {
        s.id: split(min(g.id for g in group))
        for group in clusters.values()
        for s in group
    }
    cross = [set(), set()]
    rows = []
    dual_groups = 0
    for group_key, group in sorted(clusters.items()):
        core = [s for s in group if s.dataset != "grdc"]
        grdc = [s for s in group if s.dataset == "grdc"]
        if core and grdc:
            dual_groups += 1
        for c in sorted(core, key=lambda s: s.id):
            for g in sorted(grdc, key=lambda s: s.id):
                km = distance(c, g)
                crossed_before = before[c.id] != before[g.id]
                crossed_after = after[c.id] != after[g.id]
                if crossed_before:
                    cross[0].add(group_key)
                if crossed_after:
                    cross[1].add(group_key)
                rows.append(
                    {
                        "country": c.country,
                        "national_id": c.national_id,
                        "core_dataset": c.dataset,
                        "core_id": c.id,
                        "grdc_id": g.id,
                        "distance_km": round(km, 6),
                        "coordinate_gap_over_5km": int(km > 5),
                        "record_split_crosses": int(crossed_before),
                        "group_split_crosses": int(crossed_after),
                    }
                )
    stats = {}
    for s in CORE:
        matches = [r for r in rows if r["core_dataset"] == s]
        stats[s] = {
            "reported_pairs": PUBLISHED[s],
            "matched_pairs": len(matches),
            "over_5km": sum(r["coordinate_gap_over_5km"] for r in matches),
            "record_split_crosses": sum(r["record_split_crosses"] for r in matches),
            "held_together_crosses": sum(r["group_split_crosses"] for r in matches),
        }
    summary = {
        "core_records": sum(s.dataset != "grdc" for s in stations),
        "grdc_records": sum(s.dataset == "grdc" for s in stations),
        "matched_pairs": len(rows),
        "reported_pairs": sum(PUBLISHED.values()),
        "matched_country_id_groups": dual_groups,
        "record_split_crossing_pairs": sum(r["record_split_crosses"] for r in rows),
        "group_split_crossing_pairs": sum(r["group_split_crosses"] for r in rows),
        "record_split_crossing_matched_groups": len(cross[0]),
        "group_split_crossing_matched_groups": len(cross[1]),
        "over_5km_pairs": sum(r["coordinate_gap_over_5km"] for r in rows),
        "within_5km_record_split_crossing_pairs": sum(
            r["record_split_crosses"] for r in rows if not r["coordinate_gap_over_5km"]
        ),
        "record_split_sizes": dict(Counter(before.values())),
        "group_split_sizes": dict(Counter(after.values())),
        "largest_coordinate_gap_km": max(r["distance_km"] for r in rows),
        "by_dataset": stats,
    }
    assignment = [
        {"source_id": s.id, "record_split": before[s.id], "group_split": after[s.id]}
        for s in sorted(stations, key=lambda s: s.id)
    ]
    return summary, rows, assignment


def write_csv(path, rows):
    with path.open("w", encoding="utf8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--data", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    expected = json.loads((HERE / "inputs.sha256.json").read_text())
    stations, mismatches = read_stations(a.data, expected)
    summary, pairs, records = audit(stations)
    summary["grdc_id_mismatches"] = mismatches
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n"
    )
    write_csv(a.out / "matched_pairs.csv", pairs)
    write_csv(a.out / "split_assignments.csv", records)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
