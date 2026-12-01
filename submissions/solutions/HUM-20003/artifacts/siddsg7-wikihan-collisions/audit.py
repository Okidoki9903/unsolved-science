#!/usr/bin/env python3
"""Compare exact evidence collisions in the released WikiHan representations."""

import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path
import pickle
import re
from unicodedata import normalize
from urllib.request import urlopen


RAW = "https://raw.githubusercontent.com/cmu-llab/"
RELEASE = "dpd/45a8efae7cbb36feedf1beda1f70e33dd021a4b9/data/chinese_wikihan2022/"
SOURCES = {
    "train.pickle": (RELEASE + "train.pickle", "7049b8eb114452df91667cc90e3ce5f0712ea05bef3b659843daa1e828ed7f20"),
    "dev.pickle": (RELEASE + "dev.pickle", "931ad1ab929a40365690d2e39edfec2398a741a2c2be868ac77eefcd83f40646"),
    "test.pickle": (RELEASE + "test.pickle", "b8d4e577bfc5c85f208f841b9d49c352607fec5f44499f0ce6782bf4a829898d"),
    "baseline-wikihan.tsv": (
        "meloni-2021-reimplementation/ebf1636ba84916cc5eb783ed450465947680ac26/data/chinese_wikihan2022.tsv",
        "39c2c9dc83e689d9ec75f548611f8fb9b2a106606c9d73f31ace156722dd1322"),
    "wikihan-ipa-reconstruction.tsv": (
        "wikihan/410623360489e057d13a25067559fc5964d4c20f/wikihan-ipa-reconstruction.tsv",
        "6f92e1afcaeb61fd2fa6f34ab4ecc23e34bff7cc0ff593cefe10f5e185ddd49b"),
}
DIALECTS = ("Cantonese", "Gan", "Hakka", "Jin", "Mandarin", "Hokkien", "Wu", "Xiang")
PROTO = "Middle Chinese (Baxter and Sagart 2014)"
SIZES = {"train": 3615, "dev": 517, "test": 1033}
TONE_LETTERS = frozenset("˩˨˧˦˥")
SOURCE_TONES = dict(zip("¹²³⁴", "平上去入"))


class DataOnly(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError(f"Unexpected object in data-only file: {module}.{name}")


def fetch(cache):
    cache.mkdir(parents=True, exist_ok=True)
    data = {}
    for name, (path, expected) in SOURCES.items():
        target = cache / name
        if target.exists():
            content = target.read_bytes()
        else:
            with urlopen(RAW + path, timeout=40) as response:
                content = response.read()
        if sha256(content).hexdigest() != expected:
            raise ValueError(f"Unexpected file hash for {name}")
        if not target.exists():
            target.write_bytes(content)
        data[name] = content
    return data


def read_tsv(contents):
    occurrences = Counter()
    rows = {}
    for row in csv.DictReader(contents.decode("utf-8").splitlines(), delimiter="\t"):
        character = row["Character"]
        occurrences[character] += 1
        rows[character + str(occurrences[character])] = row
    return rows


def normalized(form):
    return normalize("NFD", form).replace("̯̃", "̯̃")


def cleaned_variant(form):
    match = re.search(r"([^˩˨˧˦˥]+)([˩˨˧˦˥]+)", form)
    return normalized("".join(match.groups()) if match else form)


def read_records(data):
    baseline = read_tsv(data["baseline-wikihan.tsv"])
    original = read_tsv(data["wikihan-ipa-reconstruction.tsv"])
    assert original.keys() == baseline.keys()
    edits = [(key, field, baseline[key][field], original[key][field])
             for key in baseline for field in baseline[key]
             if baseline[key][field] != original[key][field]]
    assert edits == [("鵡1", "Hakka", "-", "vu3˥")], edits

    records = {}
    multi_variant_cells = tone_missing_cells = checked_nonempty = 0
    for split, size in SIZES.items():
        names, contents = DataOnly(BytesIO(data[split + ".pickle"])).load()
        assert tuple(names) == (PROTO, *DIALECTS)
        assert len(contents) == size
        for identifier, data_row in contents.items():
            assert identifier not in records
            row = baseline[identifier]
            original_proto = row[PROTO].split("/")[0]
            target = tuple(data_row["protoform"][PROTO])
            assert normalized("".join(target)) == (
                normalized(original_proto[:-1]) + SOURCE_TONES[original_proto[-1]])
            first = tuple(tuple(data_row["daughters"].get(language, ())) for language in DIALECTS)
            alternatives = []
            toneless = []
            for language, tokens in zip(DIALECTS, first):
                cell = row[language]
                if cell and cell != "-":
                    selected = cell.split("/")[0] if "/" in cell else cell.split("|")[0]
                    chosen = cleaned_variant(selected)
                    choices = tuple(sorted({cleaned_variant(item) for item in re.split(r"[/|]", cell)}))
                    assert normalized("".join(tokens)) == chosen and chosen in choices
                    checked_nonempty += 1
                else:
                    assert not tokens
                    choices = ()
                has_tone = bool(tokens) and set(tokens[-1]) <= TONE_LETTERS
                tone_missing_cells += bool(tokens) and not has_tone
                multi_variant_cells += len(choices) > 1
                alternatives.append(choices)
                toneless.append(tokens[:-1] if has_tone else tokens)
            alternatives = tuple(alternatives)
            records[identifier] = {
                "character": row["Character"], "target": target, "split": split,
                "first": first, "augmented": (first, alternatives),
                "unordered": alternatives, "toneless": tuple(toneless),
            }
    assert records.keys() == baseline.keys()
    return records, {"checked_nonempty": checked_nonempty, "multi_variant_cells": multi_variant_cells,
                     "tone_missing_cells": tone_missing_cells, "source_edits": edits}


def ceiling(rows, name):
    labels = defaultdict(Counter)
    for row in rows:
        labels[row[name]][row["target"]] += 1
    mixed = [group for group in labels.values() if len(group) > 1]
    return {
        "groups": len(labels),
        "mixed_groups": len(mixed),
        "rows_in_mixed_groups": sum(sum(group.values()) for group in mixed),
        "max_correct": sum(max(group.values()) for group in labels.values()),
        "max_correct_top2": sum(sum(sorted(group.values(), reverse=True)[:2])
                                for group in labels.values()),
    }


def lookup(train, test, name):
    labels = defaultdict(Counter)
    for row in train:
        labels[row[name]][row["target"]] += 1
    guessed = {key: min(group, key=lambda item: (-group[item], item))
               for key, group in labels.items()}
    covered = [row for row in test if row[name] in guessed]
    return {
        "seen": len(covered),
        "seen_signatures": len({row[name] for row in covered}),
        "gold_seen": sum(row["target"] in labels[row[name]] for row in covered),
        "modal_correct": sum(row["target"] == guessed[row[name]] for row in covered),
    }


def make_group_split(records):
    parent = {identifier: identifier for identifier in records}

    def root(identifier):
        while identifier != parent[identifier]:
            parent[identifier] = parent[parent[identifier]]
            identifier = parent[identifier]
        return identifier

    keys = ("character", "first", "unordered", "toneless")
    anchors = {}
    for identifier, row in sorted(records.items()):
        for name in keys:
            tagged = (name, row[name])
            other = anchors.setdefault(tagged, identifier)
            parent[root(identifier)] = root(other)

    groups = defaultdict(list)
    for identifier in sorted(records):
        groups[root(identifier)].append(identifier)

    def order(group):
        return -len(group), sha256(group[0].encode("utf-8")).hexdigest()

    remaining = dict(SIZES)
    assignments = []
    for group in sorted(groups.values(), key=order):
        split = max((name for name, count in remaining.items() if count >= len(group)),
                    key=lambda name: (Fraction(remaining[name], SIZES[name]), name))
        remaining[split] -= len(group)
        assignments.extend((identifier, split, group[0]) for identifier in group)
    assert remaining == {"train": 0, "dev": 0, "test": 0}

    for name in keys:
        parts = defaultdict(set)
        for identifier, split, _ in assignments:
            parts[records[identifier][name]].add(split)
        assert all(len(part) == 1 for part in parts.values()), name
    return sorted(assignments), {
        "components": len(groups),
        "largest_component": max(map(len, groups.values())),
        "component_counts_by_split": dict(sorted(Counter(
            split for identifier, split, component in assignments if identifier == component
        ).items())),
    }


def panels(rows):
    complete = [row for row in rows if all(row["first"])]
    ranges = {}
    for size in range(1, len(DIALECTS) + 1):
        scored = []
        for selected in combinations(range(len(DIALECTS)), size):
            cohort = [dict(row, projected=tuple(row["first"][i] for i in selected))
                      for row in complete]
            bound = ceiling(cohort, "projected")["max_correct"]
            scored.append((bound, tuple(DIALECTS[i] for i in selected)))
        ranges[size] = {"minimum": min(scored), "maximum": max(scored)}
    return {"complete_case_rows": len(complete), "extrema": ranges}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    records, collation = read_records(fetch(args.cache))
    data = list(records.values())
    by_split = {split: [row for row in data if row["split"] == split] for split in SIZES}
    representations = ("first", "augmented", "unordered", "toneless")
    bounds = {name: {split: ceiling(rows, name) for split, rows in
                     {**by_split, "pooled": data}.items()} for name in representations}
    lookups = {name: lookup(by_split["train"], by_split["test"], name)
               for name in (*representations, "character")}
    grouped, grouped_details = make_group_split(records)
    panel_bounds = panels(data)
    assert [bounds[name]["pooled"]["max_correct"] for name in representations] == [
        4976, 5081, 5071, 4497]
    assert [lookups[name]["seen"] for name in representations] == [141, 69, 72, 274]
    assert lookups["first"]["modal_correct"] == 74
    assert panel_bounds["complete_case_rows"] == 953
    assert panel_bounds["extrema"][8]["maximum"][0] == 942

    output = {"source_collation": collation, "counts": SIZES, "ceilings": bounds,
              "train_lookup_test": lookups, "group_split": grouped_details,
              "complete_case_panels": panel_bounds}
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "results.json").write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
    with (args.output / "grouped-split.tsv").open("w", newline="") as handle:
        writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
        writer.writerow(("row_id", "split", "component_id"))
        writer.writerows(grouped)
    print(json.dumps({name: output[name] for name in
                      ("source_collation", "train_lookup_test", "group_split")},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
