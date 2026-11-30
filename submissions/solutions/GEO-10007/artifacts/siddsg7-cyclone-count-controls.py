"""Count cyclone IDs under matched wind, time, intensity and duration rules."""

import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from pathlib import Path


SOURCE = "https://www.ncei.noaa.gov/data/international-best-track-archive-for-climate-stewardship-ibtracs/v04r01/access/csv/ibtracs.since1980.list.v04r01.csv"
SNAPSHOT = Path(__file__).with_name("siddsg7-cyclone-count-controls-data.csv.gz")
SEASONS = range(2000, 2024)
THRESHOLDS = (34, 64)
FIX_COUNTS = (1, 5, 9)
CADENCE = timedelta(hours=6)
CLOCK_TIMES = {"00:00:00", "06:00:00", "12:00:00", "18:00:00"}
WMO_FLAG_INDEX = {"tokyo": 1, "newdelhi": 5, "reunion": 6, "bom": 7, "nadi": 8, "wellington": 9}
FIELDS = ("SID", "SEASON", "BASIN", "ISO_TIME", "USA_WIND", "WMO_WIND", "USA_AGENCY", "WMO_AGENCY", "IFLAG")


def project_raw_file(raw_path):
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(FIELDS)
    with raw_path.open(newline="", encoding="utf-8-sig") as source:
        reader = csv.DictReader(source)
        units = next(reader)
        assert units["USA_WIND"] == units["WMO_WIND"] == "kts"
        for row in reader:
            if (
                int(row["SEASON"]) in SEASONS
                and row["TRACK_TYPE"] == "main"
                and row["NATURE"] == "TS"
                and row["ISO_TIME"][11:] in CLOCK_TIMES
            ):
                writer.writerow(row[field].strip() for field in FIELDS)
    return output.getvalue().encode()


def observations(data):
    tracks = defaultdict(list)
    agency_pairs = Counter()
    coverage = Counter()
    for row in csv.DictReader(io.StringIO(data.decode())):
        sid = row["SID"]
        time = datetime.fromisoformat(row["ISO_TIME"])
        season = int(row["SEASON"])
        assert season in SEASONS and row["ISO_TIME"][11:] in CLOCK_TIMES
        usa = int(row["USA_WIND"]) if row["USA_WIND"] else None
        wmo = int(row["WMO_WIND"]) if row["WMO_WIND"] else None
        assert all(value is None or 0 <= value <= 300 for value in (usa, wmo))
        src_usa, src_wmo = row["USA_AGENCY"], row["WMO_AGENCY"]
        flags = row["IFLAG"]
        assert len(flags) == 15
        paired = usa is not None and wmo is not None
        wmo_index = 0 if src_usa == src_wmo else WMO_FLAG_INDEX.get(src_wmo)
        originals = paired and wmo_index is not None and flags[0] in "OV" and flags[wmo_index] in "OV"
        tokyo_jtwc = originals and src_usa == "jtwc_wp" and src_wmo == "tokyo"
        coverage["all_fixes"] += 1
        coverage["USA_WIND_available"] += usa is not None
        coverage["WMO_WIND_available"] += wmo is not None
        coverage["paired_fixes"] += paired
        coverage["paired_original_fixes"] += originals
        coverage["paired_unmapped_wmo_flag"] += paired and wmo_index is None
        if paired:
            agency_pairs[src_usa, src_wmo] += 1
            coverage["same_named_source_pairs"] += src_usa == src_wmo
            coverage["same_named_source_disagreements"] += src_usa == src_wmo and usa != wmo
        tracks[sid].append((time, season, row["BASIN"], usa, wmo, paired, originals, tokyo_jtwc))
    return tracks, coverage, agency_pairs


def longest_run(fixes, threshold):
    best = run = 0
    prior = None
    for time, value in fixes:
        if value < threshold:
            run = 0
        else:
            run = run + 1 if prior is not None and time - prior == CADENCE else 1
            best = max(best, run)
        prior = time
    return best


def check_run(fixes, threshold, size):
    """Independently require every timestamp in at least one complete block."""
    qualifying = {time for time, value in fixes if value >= threshold}
    return any(all(time + j * CADENCE in qualifying for j in range(size)) for time in qualifying)


def storm_counts(tracks):
    summary = defaultdict(Counter)
    for raw in tracks.values():
        rows = sorted(raw)
        assert len({row[0] for row in rows}) == len(rows)
        assert len({row[1] for row in rows}) == 1
        _, season, first_basin, *_ = rows[0]
        for name, candidates in (
            ("all_available", rows),
            ("paired", [row for row in rows if row[5]]),
            ("paired_original", [row for row in rows if row[6]]),
            ("tokyo_jtwc_original_pairs", [row for row in rows if row[7]]),
        ):
            usa = [(row[0], row[3]) for row in candidates if row[3] is not None]
            wmo = [(row[0], row[4]) for row in candidates if row[4] is not None]
            for threshold in THRESHOLDS:
                max_usa, max_wmo = longest_run(usa, threshold), longest_run(wmo, threshold)
                for size in FIX_COUNTS:
                    hits_usa, hits_wmo = max_usa >= size, max_wmo >= size
                    assert hits_usa == check_run(usa, threshold, size)
                    assert hits_wmo == check_run(wmo, threshold, size)
                    for basin, year in (("global", "all"), (first_basin, "all"), ("global", season), (first_basin, season)):
                        counter = summary[basin, year, name, threshold, size]
                        counter["any_eligible_fixes"] += bool(usa or wmo)
                        counter["both"] += hits_usa and hits_wmo
                        counter["usa_only"] += hits_usa and not hits_wmo
                        counter["wmo_only"] += hits_wmo and not hits_usa
    pooled = {}
    annual = []
    for (basin, year, support, threshold, size), row in sorted(summary.items(), key=lambda pair: str(pair[0])):
        record = {**row, "usa_count": row["both"] + row["usa_only"], "wmo_count": row["both"] + row["wmo_only"]}
        if year == "all":
            pooled.setdefault(basin, {}).setdefault(support, {}).setdefault(threshold, {})[size] = record
        else:
            annual.append({
                "basin": basin, "season": year, "support": support,
                "wind_knots": threshold, "qualifying_fix_count": size, **record,
            })
    return pooled, annual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, help="re-extract the input from a NOAA since1980 CSV")
    parser.add_argument("--write-snapshot", type=Path, help="save the compact gzip snapshot")
    parser.add_argument("--write-annual-counts", type=Path, help="also emit per-season and basin counts as CSV")
    options = parser.parse_args()
    data = project_raw_file(options.raw) if options.raw else gzip.decompress(SNAPSHOT.read_bytes())
    if options.write_snapshot:
        options.write_snapshot.write_bytes(gzip.compress(data, mtime=0))
    tracks, coverage, agency_pairs = observations(data)
    pooled, annual = storm_counts(tracks)
    if options.write_annual_counts:
        with options.write_annual_counts.open("w", newline="") as output:
            writer = csv.DictWriter(output, fieldnames=list(annual[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(annual)
    result = {
        "source": SOURCE,
        "seasons_inclusive": [SEASONS.start, SEASONS.stop - 1],
        "storm_ids_with_a_synoptic_tropical_main_track_fix": len(tracks),
        "snapshot_uncompressed_sha256": hashlib.sha256(data).hexdigest(),
        "fix_coverage": coverage,
        "most_common_agency_pairs": [
            {"USA_AGENCY": usa, "WMO_AGENCY": wmo, "fixes": count}
            for (usa, wmo), count in agency_pairs.most_common(15)
        ],
        "counts_by_basin_support_wind_threshold_required_fix_count": pooled,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
