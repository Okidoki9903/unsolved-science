"""Compare published station / outlet fields with 21 national station records."""

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path
from urllib.request import urlopen
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent
META = HERE.parent / "metadata"
sys.path.insert(0, str(META))
from audit import audit, read_stations, verified_rows, write_csv


def km(first, second):
    a, b = map(math.radians, first)
    c, d = map(math.radians, second)
    h = (
        math.sin((c - a) / 2) ** 2
        + math.cos(a) * math.cos(c) * math.sin((d - b) / 2) ** 2
    )
    return 12742.0176 * math.asin(math.sqrt(min(1, h)))


def parse_station(source, raw):
    country, station = source["country"], source["national_id"]
    if country == "BR":
        root = ElementTree.fromstring(raw)
        records = [
            {child.tag.split("}")[-1]: child.text for child in table}
            for table in root.iter()
            if table.tag.split("}")[-1] == "Table"
        ]
        (match,) = (v for v in records if v["Codigo"] == station)
        name, lat, lon = match["Nome"], match["Latitude"], match["Longitude"]
    elif country == "AU":
        columns, *rows = json.loads(raw)
        records = [dict(zip(columns, item, strict=True)) for item in rows]
        (match,) = (v for v in records if v["station_no"] == station)
        name, lat, lon = (
            match["station_name"],
            match["station_latitude"],
            match["station_longitude"],
        )
    else:
        response = json.loads(raw)
        if country == "CA":
            (match,) = (
                f
                for f in response["features"]
                if f["properties"]["STATION_NUMBER"] == station
            )
            name = match["properties"]["STATION_NAME"]
        elif country == "US":
            match = response
            if match["properties"]["monitoring_location_number"] != station:
                raise ValueError(station)
            name = match["properties"]["monitoring_location_name"]
        else:
            raise ValueError(country)
        lon, lat = match["geometry"]["coordinates"][:2]
    coords = float(lat), float(lon)
    if not (-90 <= coords[0] <= 90 and -180 <= coords[1] <= 180):
        raise ValueError(f"Invalid national coordinates for {station}")
    return name, coords


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=META / "data")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument(
        "--compare-live",
        action="store_true",
        help="Read the current service in addition to the frozen response and compare normalized coordinates.",
    )
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    expected = json.loads((META / "inputs.sha256.json").read_text())
    stations, _ = read_stations(args.data, expected)
    by_id = {s.id: s for s in stations}
    _, pairs, _ = audit(stations)
    flags = [p for p in pairs if p["coordinate_gap_over_5km"]]
    sources = json.loads((HERE / "sources.json").read_text())
    registry = {}
    records = []
    for source in sources:
        raw = (HERE / "snapshots" / source["file"]).read_bytes()
        if hashlib.sha256(raw).hexdigest() != source["sha256"]:
            raise ValueError(f"Invalid snapshot {source['file']}")
        name, coords = parse_station(source, raw)
        key = source["country"], source["national_id"]
        if args.compare_live:
            with urlopen(source["url"], timeout=30) as response:
                live_name, live_coords = parse_station(source, response.read())
            if live_coords != coords:
                raise ValueError(
                    f"National coordinates changed for {key}: {coords} vs {live_coords}"
                )
        registry[key] = coords
        records.append(
            dict(
                country=key[0],
                national_id=key[1],
                name=name,
                latitude=coords[0],
                longitude=coords[1],
                agency=source["agency"],
                source_url=source["url"],
            )
        )
    write_csv(args.out / "national_coordinates.csv", records)

    checked = []
    for pair in flags:
        national = registry[pair["country"], pair["national_id"]]
        core = by_id[pair["core_id"]]
        ext = by_id[pair["grdc_id"]]
        checked.append(
            dict(
                country=core.country,
                national_id=core.national_id,
                core_id=core.id,
                grdc_id=ext.id,
                core_lat=core.lat,
                core_lon=core.lon,
                grdc_lat=ext.lat,
                grdc_lon=ext.lon,
                national_lat=national[0],
                national_lon=national[1],
                core_to_national_km=km((core.lat, core.lon), national),
                grdc_to_national_km=km((ext.lat, ext.lon), national),
            )
        )
    write_csv(args.out / "flagged_station_distances.csv", checked)

    attributes = verified_rows(args.data, "attributes_additional_grdc.csv", expected)
    invalid = []
    missing_coordinates = 0
    bad_longitude = 0
    for row in attributes:
        try:
            lat, lon = float(row["lat_pp"]), float(row["long_pp"])
            if not all(map(math.isfinite, (lat, lon))):
                raise ValueError
        except ValueError:
            missing_coordinates += 1
            continue
        if not -180 <= lon <= 180:
            bad_longitude += 1
        if not -90 <= lat <= 90:
            invalid.append(row)
    locations = {r["gauge_id"]: registry[r["country"], r["nat_id"]] for r in invalid}
    reversals = []
    for row in invalid:
        site = row["gauge_id"]
        base = by_id[site]
        lat, lon = float(row["lat_pp"]), float(row["long_pp"])
        reversed_coords = lon, lat
        if not (-90 <= lon <= 90 and -180 <= lat <= 180):
            raise ValueError(site)
        counterpart_km, counterpart = min(
            (km((base.lat, base.lon), point), code)
            for code, point in locations.items()
            if code != site
        )
        own = locations[site]
        reversals.append(
            dict(
                grdc_id=site,
                national_id=row["nat_id"],
                outlet_source=row["source"],
                outlet_type=row["type"],
                lat_pp=lat,
                long_pp=lon,
                national_lat=own[0],
                national_lon=own[1],
                after_axis_reversal_km=km(reversed_coords, own),
                station_field_lat=base.lat,
                station_field_lon=base.lon,
                station_field_to_own_registry_km=km((base.lat, base.lon), own),
                nearest_other_flagged_grdc=counterpart,
                station_field_to_counterpart_km=counterpart_km,
            )
        )
    write_csv(args.out / "australian_coordinates.csv", reversals)
    summary = dict(
        flagged_station_pairs=len(checked),
        national_snapshots=len(records),
        flagged_pairs_by_country=dict(Counter(r["country"] for r in checked)),
        max_core_to_registry_km=max(r["core_to_national_km"] for r in checked),
        min_extension_to_registry_km=min(r["grdc_to_national_km"] for r in checked),
        max_extension_to_registry_km=max(r["grdc_to_national_km"] for r in checked),
        outlet_rows=len(attributes),
        outlet_coordinates_missing=missing_coordinates,
        latitude_out_of_range=len(invalid),
        longitude_out_of_range=bad_longitude,
        reversed_outlet_to_registry_km_range=[
            func(r["after_axis_reversal_km"] for r in reversals) for func in (min, max)
        ],
    )
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
