"""Replay the largest jointly detected L4 diatom sets under seasonal constraints."""

import argparse
from collections import defaultdict
import csv
from datetime import date
from fractions import Fraction
import hashlib
import io
from itertools import combinations
import json
from math import ceil, comb
from pathlib import Path
from zipfile import ZipFile

MEMBERS = {
    "occurrence.txt": "3348de9521513d66009368f3d90e17fb268889c56162c94dca06c38abb644ab0",
    "event.txt": "9cec7c5936b8ca9f59fa16a757c2d94c90001c48368d35fc9423d817fcf84707",
    "extendedmeasurementorfact.txt": "3707e60078ad1a9ab51cf4880b7e324a26f1f6b0e72be9cbb5e91acf94622e9c",
}
FREQUENCIES = (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5))
EPOCH_BOUNDARY = 2006


def read_rows(archive, member):
    raw = archive.read(member)
    assert hashlib.sha256(raw).hexdigest() == MEMBERS[member]
    return list(csv.DictReader(io.StringIO(raw.decode("utf-8-sig")), delimiter="\t"))


def event_data(path):
    with ZipFile(path) as archive:
        events = read_rows(archive, "event.txt")
        occurrences = read_rows(archive, "occurrence.txt")
        measurement_rows = read_rows(archive, "extendedmeasurementorfact.txt")
    dates = {r["eventID"]: date.fromisoformat(r["eventDate"].replace("/", "-")) for r in events}
    assert len(dates) == len(set(dates.values())) == 1183
    first_by_event = {}
    for row in occurrences:
        first_by_event.setdefault(row["eventID"], row["occurrenceID"])
    instrument_occurrences = {
        row["id"]: row["occurrenceID"] for row in measurement_rows
        if row["measurementType"] == "Name of Sampling Instrument"
    }
    assert first_by_event.keys() == instrument_occurrences.keys()
    first_instrument_links = sum(first_by_event[k] == v for k, v in instrument_occurrences.items())
    occurrence_event = {r["occurrenceID"]: r["eventID"] for r in occurrences}
    assert len(occurrence_event) == len(occurrences)
    cross_event_links = sum(occurrence_event[r["occurrenceID"]] != r["id"] for r in measurement_rows)
    taxa = []
    species_label = {}
    for row in occurrences:
        if row["class"] != "Bacillariophyceae" or row["taxonRank"] not in {"genus", "species"}:
            continue
        assert row["occurrenceStatus"] == "present"
        label = row["scientificName"]
        genus = label.split()[0]
        species = None
        if row["taxonRank"] == "species":
            species = row["scientificNameID"]
            assert species_label.setdefault(species, label) == label
        taxa.append((row["eventID"], genus, species))
    assert len(species_label) == 106 and len(set(species_label.values())) == 106
    integrity_checks = {
        "events_with_first_occurrence_linked_to_an_instrument_measurement": first_instrument_links,
        "measurement_records_linked_to_an_occurrence_from_another_event": cross_event_links,
    }
    return dates, taxa, species_label, integrity_checks


def transactions(dates, taxa, species_label, rank):
    by_event = {event: set() for event in dates}
    for event, genus, species in taxa:
        if rank == "genus":
            by_event[event].add(genus)
        elif species is not None:
            by_event[event].add(species_label[species])
    return [by_event[event] for event in dates]


def strata_by_events(dates, split_epoch):
    strata = defaultdict(list)
    for index, timestamp in enumerate(dates.values()):
        label = f"{timestamp.month:02}"
        if split_epoch:
            label = ("1992-2005" if timestamp.year < EPOCH_BOUNDARY else "2006-2020") + "/" + label
        strata[label].append(index)
    return dict(sorted(strata.items()))


def strata_leaving_year_out(dates):
    years = sorted({timestamp.year for timestamp in dates.values()})
    return {
        f"omit-{year}/{month:02}": [
            i for i, timestamp in enumerate(dates.values())
            if timestamp.month == month and timestamp.year != year
        ]
        for year in years for month in range(1, 13)
    }


def exact_mask(indices):
    return sum(1 << i for i in indices)


def largest_together(events, strata, fraction):
    masks_by_taxon = defaultdict(int)
    for i, taxa in enumerate(events):
        for taxon in taxa:
            masks_by_taxon[taxon] |= 1 << i
    strata_masks = [exact_mask(indices) for indices in strata.values()]
    cutoffs = [ceil(fraction * len(indices)) for indices in strata.values()]
    constraints = list(zip(strata_masks, cutoffs, strict=True))

    def fits(mask):
        return all((mask & member).bit_count() >= needed for member, needed in constraints)

    eligible = [taxon for taxon in masks_by_taxon if fits(masks_by_taxon[taxon])]
    eligible.sort(key=lambda taxon: (-masks_by_taxon[taxon].bit_count(), taxon))
    best = ()
    visited = 0

    def search(chosen, jointly_present, remaining):
        nonlocal best, visited
        visited += 1
        if len(chosen) > len(best):
            best = chosen
        for i, taxon in enumerate(remaining):
            if len(chosen) + len(remaining) - i <= len(best):
                break
            overlap = jointly_present & masks_by_taxon[taxon]
            if not fits(overlap):
                continue
            tail = [
                other for other in remaining[i + 1 :]
                if fits(overlap & masks_by_taxon[other])
            ]
            search((*chosen, taxon), overlap, tail)

    search((), (1 << len(events)) - 1, eligible)
    # Independent upper-bound check. Any feasible set is contained in at
    # least one actual event of an arbitrarily chosen stratum.
    eligible_set = set(eligible)
    next_size = len(best) + 1
    anchor, options = min(
        (
            (label, [sorted(events[i] & eligible_set) for i in indices])
            for label, indices in strata.items()
        ),
        key=lambda item: (
            sum(comb(len(option), next_size) for option in item[1]), item[0]
        ),
    )
    tested = set()
    for option in options:
        for candidate in combinations(option, next_size):
            if candidate in tested:
                continue
            tested.add(candidate)
            overlap = (1 << len(events)) - 1
            for taxon in candidate:
                overlap &= masks_by_taxon[taxon]
            assert not fits(overlap)
    count_by_stratum = {
        label: sum(set(best) <= events[i] for i in indices) for label, indices in strata.items()
    }
    assert all(count >= cutoff for count, cutoff in zip(count_by_stratum.values(), cutoffs, strict=True))
    return {
        "maximum_group_size": len(best),
        "jointly_detected_taxa": sorted(best),
        "joint_detections_by_stratum": count_by_stratum,
        "individually_eligible": len(eligible),
        "search_nodes": visited,
        "upper_bound_check_stratum": anchor,
        "upper_bound_check_sets": len(tested),
    }


def compute(path):
    dates, data, labels, integrity_checks = event_data(path)
    schemes = {
        "calendar_month": strata_by_events(dates, False),
        "calendar_month_by_epoch": strata_by_events(dates, True),
        "calendar_month_leave_any_year_out": strata_leaving_year_out(dates),
    }
    results = {}
    for rank in ("species", "genus"):
        events = transactions(dates, data, labels, rank)
        results[rank] = {
            scheme: {
                str(frequency): largest_together(events, strata, frequency)
                for frequency in FREQUENCIES
            }
            for scheme, strata in schemes.items()
        }
    return {
        "source_member_sha256": MEMBERS,
        "events": len(dates),
        "measurement_linkage_checks": integrity_checks,
        "date_range": [min(dates.values()).isoformat(), max(dates.values()).isoformat()],
        "stratum_event_counts": {
            scheme: {label: len(indices) for label, indices in strata.items()}
            for scheme, strata in schemes.items()
        },
        "results": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    result = compute(args.archive)
    if args.write:
        args.write.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
        assert result == expected
        print("PASS: maximum joint cohorts, event counts, and independent upper bounds reproduced")


if __name__ == "__main__":
    main()
