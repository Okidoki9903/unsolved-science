#!/usr/bin/env python3
"""Independent XLSX-XML extraction and fossil extrema/deletion verification."""
import argparse
import collections
import csv
import hashlib
import io
import json
from pathlib import Path
import statistics
import unicodedata
import xml.etree.ElementTree as ET
import zipfile

ROOT = Path(__file__).resolve().parent
NS = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}


def bounds(records):
    if not records:
        return None
    # Sorting rather than the max-based implementation in analyze.py.
    return [sorted(x[0] for x in records)[-1], sorted(x[1] for x in records)[-1]]


def close(a, b):
    assert abs(float(a)-float(b)) < 1e-9, (a,b)


def xml_rows(raw, start):
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        strings = []
        if "xl/sharedStrings.xml" in z.namelist():
            for item in ET.fromstring(z.read("xl/sharedStrings.xml")).findall("m:si", NS):
                strings.append("".join(t.text or "" for t in item.iterfind(".//m:t", NS)))
        sheet = ET.fromstring(z.read("xl/worksheets/sheet1.xml"))
        out = []
        for row in sheet.findall(".//m:row", NS):
            if int(row.attrib["r"]) < start:
                continue
            cells = {}
            for c in row.findall("m:c", NS):
                column = "".join(t for t in c.attrib["r"] if t.isalpha())
                v = c.find("m:v", NS)
                if v is None or v.text is None:
                    if c.attrib.get("t") == "inlineStr":
                        cells[column] = "".join(t.text or "" for t in c.iterfind(".//m:t", NS))
                    continue
                cells[column] = strings[int(v.text)] if c.attrib.get("t") == "s" else float(v.text)
            if cells:
                out.append(tuple(cells.get(k) for k in "ABCDEFGH"))
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--archive", type=Path)
    ap.add_argument("--publisher-xlsx", type=Path)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    root = args.root
    rows = list(csv.DictReader((root/"data/fossil_occurrences.csv").open()))
    refs = list(csv.DictReader((root/"data/references.csv").open()))
    by_ref = {r["reference_id"]:r["source_reference"] for r in refs}
    assert len(rows) == 14571 and len(refs) == len(by_ref) == 702
    for r in rows:
        low, high = float(r["min_age_ma"]), float(r["max_age_ma"])
        assert 0 <= low <= high <= 125 and high-low <= 20+1e-8
    checked_source = False
    if args.archive:
        raw = args.archive.read_bytes()
        assert len(raw) == 745176 and hashlib.md5(raw).hexdigest() == "0475e1bcf617de81e9a08012ca152775"
        assert hashlib.sha256(raw).hexdigest() == "137baf9b33e4338b50831548e14116f1a59f6996418088228b36c082b7f4a28c"
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            table = z.read("BBB_code_and_data/data/Table_S1.xlsx")
        assert hashlib.sha256(table).hexdigest() == "72d731a6787b4b1bf6fcc093c5032bff85e2ac4fe49d0e4c9a22721c1020f435"
        original = xml_rows(table, 2)
        assert len(original) == len(rows)
        for i, (o,c) in enumerate(zip(original, rows), 3):
            assert int(c["publisher_row"]) == i
            if isinstance(o[0], str):
                assert c["source_id"] == o[0]
            else:
                close(c["source_id"], o[0])
            assert (c["order"],c["family"],c["taxon"],c["status"]) == o[1:5]
            close(c["min_age_ma"], o[5]);close(c["max_age_ma"], o[6])
            assert by_ref[c["reference_id"]] == o[7]
        if args.publisher_xlsx:
            publisher = args.publisher_xlsx.read_bytes()
            assert hashlib.sha256(publisher).hexdigest() == "215f3832cbee0dd03e40d82d786ab2da5af6d7f844c43111382966489aa9af58"
            assert xml_rows(publisher, 3) == original
        checked_source = True
    for r in refs:
        normalized = " ".join(unicodedata.normalize("NFKC", r["source_reference"]).casefold().split())
        assert normalized == r["normalized_label"]
    normalized_sorted = sorted(r["normalized_label"] for r in refs)
    assert {r["normalized_label"]:r["reference_id"] for r in refs} == {n:f"R{i+1:04}" for i,n in enumerate(normalized_sorted)}
    families = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows:
        families[r["family"]][r["reference_id"]].append((float(r["min_age_ma"]),float(r["max_age_ma"])))
    family_rows = {r["family"]:r for r in csv.DictReader((root/"results/family_summary.csv").open())}
    assert len(family_rows) == len(families) == 198
    deletion_rows = list(csv.DictReader((root/"results/family_reference_deletions.csv").open()))
    assert len(deletion_rows) == 4801
    expected_deletions = {(f, k) for f, g in families.items() for k in g}
    assert {(r["family"], r["removed_reference"]) for r in deletion_rows} == expected_deletions
    assert len(expected_deletions) == len(deletion_rows)
    dedup_invariant_checks = 0
    for r in deletion_rows:
        grouped = families[r["family"]]
        full = [p for rr in grouped.values() for p in rr]
        other = [p for k,rr in grouped.items() if k != r["removed_reference"] for p in rr]
        before, after = bounds(full), bounds(other)
        assert int(r["original_rows"]) == len(full) and int(r["retained_rows"]) == len(other)
        close(before[0],r["original_min_endpoint_ma"]);close(before[1],r["original_max_endpoint_ma"])
        assert (r["loses_entire_family_record"] == "True") == (after is None)
        if after is None:
            assert r["retained_min_endpoint_ma"] == r["retained_max_endpoint_ma"] == ""
        else:
            close(after[0],r["retained_min_endpoint_ma"]);close(after[1],r["retained_max_endpoint_ma"])
            close(before[0]-after[0],r["min_endpoint_loss_ma"]);close(before[1]-after[1],r["max_endpoint_loss_ma"])
        assert bounds(sorted(set(full))) == before and bounds(sorted(set(other))) == after
        dedup_invariant_checks += 1
    single = affected = unchanged = sole = 0
    max_losses, affected_losses = [], []
    for family,g in families.items():
        f = family_rows[family]
        all_pairs = [p for rr in g.values() for p in rr]
        b = bounds(all_pairs)
        close(b[0],f["oldest_age_min_endpoint_ma"]);close(b[1],f["oldest_age_max_endpoint_ma"])
        assert int(f["rows"]) == len(all_pairs) and int(f["references"]) == len(g)
        assert int(f["taxa"]) == len({r["taxon"] for r in rows if r["family"] == family})
        supporting = sum(any(p[1] == b[1] for p in rr) for rr in g.values())
        assert supporting == int(f["oldest_max_endpoint_supporting_references"])
        supporting_lower = sum(any(p[0] == b[0] for p in rr) for rr in g.values())
        assert supporting_lower == int(f["oldest_min_endpoint_supporting_references"])
        sole += supporting == 1
        if len(g) == 1:
            single += 1
        else:
            removals = [b[1]-bounds([p for k,rr in g.items() if k != ref for p in rr])[1] for ref in g]
            lower_removals = [b[0]-bounds([p for k,rr in g.items() if k != ref for p in rr])[0] for ref in g]
            loss = sorted(removals)[-1]
            close(loss,f["maximum_max_endpoint_loss_after_one_reference_ma"])
            close(sorted(lower_removals)[-1],f["maximum_min_endpoint_loss_after_one_reference_ma"])
            max_losses.append(loss)
            if loss > 1e-9:
                affected += 1;affected_losses.append(loss)
            else:
                unchanged += 1
    result = json.loads((root/"results/results.json").read_text())
    d = result["denominator"]
    assert d["rows"] == len(rows) and d["families"] == len(families)
    assert d["taxon_labels"] == len({r["taxon"] for r in rows})
    assert d["reference_labels"] == len(by_ref)
    tuple_count = len({(r["family"],r["taxon"],float(r["min_age_ma"]),float(r["max_age_ma"]),r["reference_id"]) for r in rows})
    assert d["unique_family_taxon_age_reference_tuples"] == tuple_count
    assert d["repeated_tuple_rows"] == len(rows)-tuple_count
    assert d["literal_missing_source_ids"] == sum(r["source_id"] == "NA" for r in rows)
    q = result["reference_deletion"]
    assert q["family_reference_combinations"] == len(expected_deletions)
    assert q["multiple_reference_families"] == len(families)-single
    assert (single,affected,unchanged,sole) == (q["families_with_one_reference_losing_entire_record"],q["multiple_reference_families_with_max_endpoint_reduction"],q["multiple_reference_families_unchanged_max_endpoint"],q["families_with_single_reference_support_for_max_endpoint"])
    close(statistics.median(max_losses),q["median_max_endpoint_loss_all_multiple_reference_families_ma"])
    close(statistics.median(affected_losses),q["median_max_endpoint_loss_affected_families_ma"])
    close(sorted(max_losses)[-1],q["maximum_endpoint_loss_ma"])
    early = [r for r in rows if float(r["max_age_ma"]) >= 110]
    ann = {r["publisher_row"]:r for r in csv.DictReader((root/"data/early_annotations.csv").open())}
    assert {r["publisher_row"] for r in early} == set(ann) and len(early) == 10
    assert all(r["taxon"] == ann[r["publisher_row"]]["taxon"] for r in early)
    repro = [r for r in early if ann[r["publisher_row"]]["reproductive"] == "True"]
    e = result["early_tail"]
    assert e["rows"] == len(early) and e["families"] == len({r["family"] for r in early})
    assert e["reference_labels"] == len({r["reference_id"] for r in early})
    assert e["reproductive_rows"] == len(repro) and e["vegetative_rows"] == len(early)-len(repro)
    assert e["named_locality_groups"] == len({a["site"] for a in ann.values()})
    assert e["stratigraphic_formation_or_group_labels"] == len({a["dependency_group"] for a in ann.values()})
    close(e["median_age_interval_width_ma"], statistics.median(float(r["max_age_ma"])-float(r["min_age_ma"]) for r in early))
    scenarios = {"early_all":early,"early_reproductive":repro,
      "early_without_Potomacapnos_family_anchor":[r for r in early if not r["taxon"].startswith("Potomacapnos_")],
      "early_without_Potomacapnos_and_Kajanthus_family_anchors":[r for r in early if not r["taxon"].startswith(("Potomacapnos_","Kajanthus_"))],
      "early_reproductive_without_Figueira_da_Foz":[r for r in repro if ann[r["publisher_row"]]["formation"] != "Figueira da Foz Formation"],
      "early_reproductive_without_Potomac_Group":[r for r in repro if ann[r["publisher_row"]]["stratigraphic_group"] != "Potomac Group"]}
    saved_scenarios = list(csv.DictReader((root/"results/early_scenarios.csv").open()))
    assert len(saved_scenarios) == len(scenarios)
    assert {s["scenario"] for s in saved_scenarios} == set(scenarios)
    for s in saved_scenarios:
        records = scenarios[s["scenario"]]
        assert len(records) == int(s["retained_rows"])
        assert len({r["family"] for r in records}) == int(s["families"])
        b = bounds([(float(r["min_age_ma"]),float(r["max_age_ma"])) for r in records])
        close(b[0],s["min_endpoint_ma"]);close(b[1],s["max_endpoint_ma"])
    for excluded,key in [([],"full_archive_oldest_record_age_enclosure_ma"),(["Potomacapnos_apeleutheron"],"full_without_Potomacapnos"),(["Potomacapnos_apeleutheron","Kajanthus_lusitanicus"],"full_without_Potomacapnos_and_Kajanthus")]:
        b = bounds([(float(r["min_age_ma"]),float(r["max_age_ma"])) for r in rows if r["taxon"] not in excluded])
        assert b == result[key]
    input_sha = hashlib.sha256((root/"data/fossil_occurrences.csv").read_bytes()).hexdigest()
    assert result["input_csv_sha256"] == input_sha
    assert input_sha == "0541f34a2bd215c9f7bd25972dd205342896534bcd761666f73911e6a79f043f"
    provenance = list(csv.DictReader((root/"results/early_provenance.csv").open()))
    assert len(provenance) == len(early)
    source_by_row = {r["publisher_row"]: r for r in early}
    assert {r["publisher_row"] for r in provenance} == set(source_by_row)
    for r in provenance:
        source = source_by_row[r["publisher_row"]]
        annotation = ann[r["publisher_row"]]
        for key, value in {**source, **annotation}.items():
            if key in ("min_age_ma", "max_age_ma"):
                close(r[key], value)
            else:
                assert r[key] == value, (key, r[key], value)
    receipt = dict(status="PASS", original_workbook_xml_checked=checked_source,
        publisher_archive_cells_equal=bool(args.archive and args.publisher_xlsx),
        occurrence_rows_verified=len(rows), family_reference_deletions_verified=len(deletion_rows),
        family_summaries_verified=len(families), early_scenarios_verified=len(scenarios),
        repeated_age_tuple_invariance_checks=dedup_invariant_checks,
        early_provenance_rows_verified=len(provenance),
        clean_input_sha256=input_sha,
        limitation="Independent numerical implementation; anatomical annotations cite primary descriptions and published phylogenies, not newly inferred placements.")
    if args.output:
        args.output.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    main()
