"""Measure repeated residue-pair exposure in held-out crosslink identifications."""
import argparse
import csv
import hashlib
import io
import json
import math
import os
import re
import subprocess
import tempfile
import zipfile
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import openpyxl
from pypdf import PdfReader


HERE = Path(__file__).resolve().parent
SEED = 20261202
FOLDS = 5
HUMAN_PSM = re.compile(r"Scan: (\d+) Run: (\S+) P1_\S+ P2_\S+ \d+ \d+")


def get_inputs(cache):
    cache.mkdir(parents=True, exist_ok=True)
    for item in json.loads((HERE / "repro.json").read_text())["datasets"]:
        path = cache / item["name"]

        def check(source):
            with source.open("rb") as f:
                if hashlib.file_digest(f, "sha256").hexdigest() != item["sha256"]:
                    raise ValueError(f"Source checksum mismatch for {path.name}")

        if path.exists():
            check(path)
            continue
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
            temp = Path(f.name)
        try:
            subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", str(temp), item["url"]], check=True)
            check(temp)
            os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)


def sheet_rows(sheet):
    rows = iter(sheet.values)
    header = next(rows)
    for row in rows:
        if any(cell is not None for cell in row):
            yield dict(zip(header, row))


def pair_key(p1, n1, p2, n2):
    ends = []
    for protein, site in ((p1, n1), (p2, n2)):
        if not isinstance(protein, str) or not re.fullmatch(r"[A-Za-z0-9]+(?:-\d+)?", protein):
            return None
        if not str(site).isdigit() or int(site) < 1:
            return None
        ends.append((protein, int(site)))
    return tuple(sorted(ends))


def yeast_observations(wb, sheets):
    assignments = defaultdict(set)
    qc = Counter(unusable_source_rows=0)
    for name in sheets:
        for row in sheet_rows(wb[name]):
            qc["source_rows"] += 1
            pair = pair_key(row["UniProt1"], row["Residue1"], row["UniProt2"], row["Residue2"])
            run = str(row["File"] or "").strip().rstrip(";")
            scan = str(row["Scan"])
            if not pair or not run or ";" in run or not scan.isdigit():
                qc["unusable_source_rows"] += 1
                continue
            assignments[(run, int(scan))].add(pair)
            qc["explicit_assignments"] += 1
    return assignments, qc


def human_observations(wb):
    assignments = defaultdict(set)
    qc = Counter(unusable_source_rows=0, spectrum_count_mismatch_rows=0, unparseable_list_rows=0,
                 non_target_or_unlabeled_rows=0)
    for name in ("S2B_self-links", "S2C_PPI-links"):
        for row in sheet_rows(wb[name]):
            qc["source_rows"] += 1
            if str(row["isDecoy"]).lower() != "false":
                qc["non_target_or_unlabeled_rows"] += 1
                continue
            pair = pair_key(row["Protein1"], row["fromSite"], row["Protein2"], row["ToSite"])
            if not pair:
                qc["unusable_source_rows"] += 1
                continue
            parts = str(row["PSMIDs"]).split(";")
            matches = [HUMAN_PSM.fullmatch(part.strip()) for part in parts]
            count_mismatch = len(parts) != row["count PSMs"]
            parse_failure = any(m is None for m in matches)
            if count_mismatch or parse_failure:
                qc["unusable_source_rows"] += 1
                qc["spectrum_count_mismatch_rows"] += int(count_mismatch)
                qc["unparseable_list_rows"] += int(parse_failure)
                continue
            for match in matches:
                scan, run = match.groups()
                assignments[(run, int(scan))].add(pair)
                qc["explicit_assignments"] += 1
    return assignments, qc


def fold(unit):
    payload = json.dumps((SEED, unit), separators=(",", ":")).encode("utf-8")
    return int.from_bytes(hashlib.sha256(payload).digest(), "big") % FOLDS


def analyze(dataset, assignments, qc):
    groups = defaultdict(list)
    for spectrum, pairs in assignments.items():
        if len(pairs) == 1:
            groups[next(iter(pairs))].append(spectrum)
    qc["repeated_identical_assignments"] = qc["explicit_assignments"] - sum(map(len, assignments.values()))
    qc["multi_pair_spectra_excluded"] = sum(len(pairs) != 1 for pairs in assignments.values())
    nspec = sum(map(len, groups.values()))
    nruns = len({run for spectra in groups.values() for run, _ in spectra})
    hist = Counter((len(spectra), len({run for run, _ in spectra})) for spectra in groups.values())
    freq = [(dataset, n, r, k) for (n, r), k in sorted(hist.items())]
    all_folds = []
    estimates = []
    for unit in ("spectrum", "run", "residue_pair"):
        expected_shared = 0.0
        if unit != "residue_pair":
            expected_shared = math.fsum(
                k * n * (1.0 - (1.0 / FOLDS) ** ((n if unit == "spectrum" else r) - 1))
                for (n, r), k in sorted(hist.items())
            )
        totals = Counter()
        shared = Counter()
        for pair, spectra in groups.items():
            if unit == "residue_pair":
                counts = {fold(pair): len(spectra)}
            elif unit == "run":
                counts = Counter(fold(run) for run, _ in spectra)
            else:
                counts = Counter(fold(spectrum) for spectrum in spectra)
            totals.update(counts)
            if len(counts) > 1:
                shared.update(counts)
        assert sum(totals.values()) == nspec
        for i in range(FOLDS):
            all_folds.append((dataset, unit, i, totals[i], shared[i]))
        estimates.append((dataset, unit, nspec, nruns, len(groups), f"{expected_shared / nspec:.10f}",
                          sum(shared.values()), f"{sum(shared.values()) / nspec:.10f}"))
    return estimates, all_folds, freq, [(dataset, key, val) for key, val in sorted(qc.items())]


def chain_mapping_design(source):
    s = source.read_text()
    observed = int(re.search(r"each of the (\d+) observed cross-links", s)[1])
    total = int(re.search(r"yielding (\d+) combinatorial restraint entries", s)[1])
    percent = int(re.search(r"held-out test set \((\d+)%\)", s)[1])
    mappings, rem = divmod(total, observed)
    test, frac = divmod(total * percent, 100)
    assert (mappings, rem, frac) == (4, 0, 0)
    held = Fraction(math.comb(test, mappings), math.comb(total, mappings))
    represented = 1 - Fraction(math.comb(total - test, mappings), math.comb(total, mappings))
    # Inclusion-exclusion over the disjoint four-entry blocks of a fixed-size draw.
    denominator = math.comb(total, test)
    any_complete = sum(
        (-1) ** (j + 1) * math.comb(observed, j) * math.comb(total - j * mappings, test - j * mappings)
        for j in range(1, test // mappings + 1)
    )
    return [
        ("observed_pairs", observed), ("chain_mapping_entries", total), ("test_entries", test),
        ("expected_represented_pairs", f"{float(observed * represented):.10f}"),
        ("expected_fully_held_out_pairs", f"{float(observed * held):.10f}"),
        ("probability_at_least_one_fully_held_out_pair", f"{float(Fraction(any_complete, denominator)):.10f}"),
    ]


def published_fold_bounds(pdf):
    page = PdfReader(pdf).pages[7].extract_text(extraction_mode="layout")
    assert "Table S6. Leave-20%-out" in page
    rows = []
    for line in page.splitlines():
        values = line.split()
        if len(values) != 6 or not values[0].isdigit() or not values[-1].endswith("%"):
            continue
        seed, distinct = map(int, values[:2])
        # One held-out entry accounts for each represented pair. Each complete pair needs three more.
        upper = (68 - distinct) // 3
        rows.append((seed, distinct, upper, distinct - upper))
    assert len(rows) == 5
    return rows


def save(path, columns, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(columns.split())
        w.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data-dir", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    get_inputs(args.data_dir)
    results = []
    with zipfile.ZipFile(args.data_dir / "yeast-tables.zip") as archive:
        with io.BytesIO(archive.read("SupplementalTable3_Qualitative-datasets.xlsx")) as workbook_file:
            wb = openpyxl.load_workbook(workbook_file, read_only=True, data_only=True)
            try:
                for label, sheets in [
                    ("yeast_filtered", ("B_Glycerol_qual_filtered", "D_Glucose_qual_filtered")),
                    ("yeast_less_filtered", ("A_Glycerol_qual_unfiltered", "C_Glucose_qual_unfiltered")),
                ]:
                    results.append(analyze(label, *yeast_observations(wb, sheets)))
            finally:
                wb.close()
    wb = openpyxl.load_workbook(args.data_dir / "human-tables.xlsx", read_only=True, data_only=True)
    try:
        results.append(analyze("human_filtered", *human_observations(wb)))
    finally:
        wb.close()
    args.out.mkdir(parents=True, exist_ok=True)
    outputs = [
        ("summary.tsv", "dataset unit spectra files pairs expected_fraction example_shared example_fraction"),
        ("folds.tsv", "dataset unit fold test_spectra shared_pair_spectra"),
        ("frequencies.tsv", "dataset spectra_per_pair files_per_pair pairs"),
        ("exclusions.tsv", "dataset metric value"),
    ]
    for col, (file, header) in enumerate(outputs):
        save(args.out / file, header, [row for result in results for row in result[col]])
    save(args.out / "chain_mapping.tsv", "metric value", chain_mapping_design(args.data_dir / "chain-split.txt"))
    save(args.out / "published_bounds.tsv", "seed reported_test_pairs max_unseen_pairs min_previously_seen_pairs",
         published_fold_bounds(args.data_dir / "chain-split-si.pdf"))


if __name__ == "__main__":
    main()
