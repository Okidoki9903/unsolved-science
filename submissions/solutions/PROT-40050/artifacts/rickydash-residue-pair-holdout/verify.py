"""Read original Excel XML and independently check the split results using SQL."""
import argparse
import csv
import hashlib
import io
import json
import math
import re
import sqlite3
import zipfile
import xml.etree.ElementTree as ET
from fractions import Fraction
from pathlib import Path


def excel_rows(book, sheets):
    strings = []
    with book.open("xl/sharedStrings.xml") as source:
        for _, e in ET.iterparse(source):
            if e.tag.endswith("}si"):
                strings.append("".join(v.text or "" for v in e.findall(".//{*}t")))
                e.clear()
    sheet_list = ET.fromstring(book.read("xl/workbook.xml")).findall(".//{*}sheet")
    targets = {e.attrib["Id"]: e.attrib["Target"]
               for e in ET.fromstring(book.read("xl/_rels/workbook.xml.rels"))}
    rel = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
    for name in sheets:
        sheet = next(s for s in sheet_list if s.get("name") == name)
        headers = None
        with book.open("xl/" + targets[sheet.get(rel)]) as source:
            for _, e in ET.iterparse(source):
                if not e.tag.endswith("}row"):
                    continue
                row = {}
                for c in e:
                    value = c.findtext("{*}v")
                    if value is None:
                        continue
                    col = c.get("r").rstrip("0123456789")
                    row[col] = strings[int(value)] if c.get("t") == "s" else value
                e.clear()
                if headers is None:
                    headers = row
                elif row:
                    yield {headers[col]: value for col, value in row.items() if col in headers}


def observations(book, label, sheets):
    for row in excel_rows(book, sheets):
        if label == "human_filtered":
            if str(row.get("isDecoy")).lower() != "false":
                continue
            positions = ("Protein1", "fromSite", "Protein2", "ToSite")
            spectra = []
            for description in row["PSMIDs"].split(";"):
                fields = description.split()
                if len(fields) != 8 or fields[0] != "Scan:" or fields[2] != "Run:":
                    raise ValueError("Incomplete human spectrum reference")
                spectra.append((fields[3], int(fields[1])))
            assert len(spectra) == int(row["count PSMs"])
        else:
            positions = ("UniProt1", "Residue1", "UniProt2", "Residue2")
            run = row["File"].removesuffix(";")
            assert ";" not in run and run
            spectra = [(run, int(row["Scan"]))]
        a, i, b, j = (row[c] for c in positions)
        assert all(re.fullmatch(r"[A-Za-z0-9]+(-[0-9]+)?", x) for x in (a, b))
        assert min(int(i), int(j)) > 0
        pair = sorted(([a, int(i)], [b, int(j)]))
        for run, scan in spectra:
            yield run, scan, json.dumps(pair, separators=(",", ":"))


def read_table(out, name):
    with (out / name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def bucket(value):
    payload = json.dumps([20261202, value], separators=(",", ":"))
    return int(hashlib.sha256(payload.encode()).hexdigest(), 16) % 5


def check_dataset(book, label, sheets, out):
    db = sqlite3.connect(":memory:")
    db.execute("CREATE TABLE candidate(run TEXT, scan INTEGER, pair TEXT)")
    db.executemany("INSERT INTO candidate VALUES(?,?,?)", observations(book, label, sheets))
    db.execute("""CREATE TABLE observation AS SELECT run, scan, min(pair) AS pair FROM candidate
                  GROUP BY run, scan HAVING count(distinct pair) = 1""")
    spectra, files, pairs = db.execute(
        "SELECT count(*), count(distinct run), count(distinct pair) FROM observation").fetchone()
    mult = list(db.execute("""
        SELECT n, r, count(*) FROM (SELECT count(*) n, count(distinct run) r FROM observation
        GROUP BY pair) GROUP BY n, r ORDER BY n, r"""))
    stored = [(int(x["spectra_per_pair"]), int(x["files_per_pair"]), int(x["pairs"]))
              for x in read_table(out, "frequencies.tsv") if x["dataset"] == label]
    assert stored == mult
    db.create_function("spectrum_fold", 2, lambda r, s: bucket([r, s]), deterministic=True)
    db.create_function("run_fold", 1, bucket, deterministic=True)
    db.create_function("pair_fold", 1, lambda p: bucket(json.loads(p)), deterministic=True)
    expressions = {"spectrum": "spectrum_fold(run,scan)", "run": "run_fold(run)",
                   "residue_pair": "pair_fold(pair)"}
    folds = read_table(out, "folds.tsv")
    for row in read_table(out, "summary.tsv"):
        if row["dataset"] != label:
            continue
        assert tuple(int(row[k]) for k in ("spectra", "files", "pairs")) == (spectra, files, pairs)
        unit = row["unit"]
        unseen = sum(Fraction(n * k, 5 ** ({"spectrum": n, "run": r, "residue_pair": 1}[unit] - 1))
                     for n, r, k in mult)
        assert abs(float(1 - unseen / spectra) - float(row["expected_fraction"])) < 5.1e-11
        db.execute("DROP TABLE IF EXISTS assigned")
        db.execute(f"CREATE TABLE assigned AS SELECT pair, {expressions[unit]} fold FROM observation")
        by_fold = list(db.execute("""
            WITH counts AS (SELECT pair, fold, count(*) n FROM assigned GROUP BY pair, fold),
            sizes AS (SELECT pair, count(*) f FROM counts GROUP BY pair)
            SELECT fold, sum(n), sum(CASE WHEN f > 1 THEN n ELSE 0 END)
            FROM counts JOIN sizes USING(pair) GROUP BY fold ORDER BY fold"""))
        reported = [(int(x["fold"]), int(x["test_spectra"]), int(x["shared_pair_spectra"]))
                    for x in folds if x["dataset"] == label and x["unit"] == unit]
        assert reported == by_fold and sum(x[2] for x in by_fold) == int(row["example_shared"])
        assert abs(float(row["example_fraction"]) - sum(x[2] for x in by_fold) / spectra) < 5.1e-11
    db.close()
    print(f"{label}: {spectra} spectra across {files} files and {pairs} unordered pairs verified")


def check_chain(out):
    reported = {x["metric"]: float(x["value"]) for x in read_table(out, "chain_mapping.tsv")}
    assert tuple(reported[k] for k in ("observed_pairs", "chain_mapping_entries", "test_entries")) == (85, 340, 68)
    ways = math.comb(340, 68)
    # Coefficient of x^68 in (1+4x+6x^2+4x^3)^85 counts draws with no complete pair.
    poly = [1] + [0] * 68
    for _ in range(85):
        poly = [sum(poly[n-k] * math.comb(4, k) for k in range(min(3, n) + 1)) for n in range(69)]
    prob = [Fraction(math.comb(4, k) * math.comb(336, 68-k), ways) for k in range(5)]
    metrics = {"probability_at_least_one_fully_held_out_pair": 1 - Fraction(poly[68], ways),
               "expected_fully_held_out_pairs": 85 * prob[4], "expected_represented_pairs": 85 * sum(prob[1:])}
    for k, value in metrics.items():
        assert abs(float(value) - reported[k]) < 5.1e-11
    # Independently transcribed Table S6 denominators. Enumerate all occupancy patterns.
    seen = [(7, 50), (42, 48), (99, 54), (123, 47), (2024, 46)]
    bounds = read_table(out, "published_bounds.tsv")
    assert [(int(r["seed"]), int(r["reported_test_pairs"])) for r in bounds] == seen
    for row in bounds:
        d = int(row["reported_test_pairs"])
        completed = [four for four in range(d + 1) for three in range(d - four + 1)
                     for two in range(d - four - three + 1)
                     if (d - four - three - two) + 2*two + 3*three + 4*four == 68]
        assert max(completed) == int(row["max_unseen_pairs"])
        assert d - max(completed) == int(row["min_previously_seen_pairs"])
    print("The three fixed-size chain-mapping design statistics agree with exact independent counts.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    with zipfile.ZipFile(args.cache / "yeast-tables.zip") as outer:
        with zipfile.ZipFile(io.BytesIO(outer.read("SupplementalTable3_Qualitative-datasets.xlsx"))) as book:
            check_dataset(book, "yeast_filtered", ["B_Glycerol_qual_filtered", "D_Glucose_qual_filtered"], args.out)
            check_dataset(book, "yeast_less_filtered", ["A_Glycerol_qual_unfiltered", "C_Glucose_qual_unfiltered"], args.out)
    with zipfile.ZipFile(args.cache / "human-tables.xlsx") as book:
        check_dataset(book, "human_filtered", ["S2B_self-links", "S2C_PPI-links"], args.out)
    check_chain(args.out)


if __name__ == "__main__":
    main()
