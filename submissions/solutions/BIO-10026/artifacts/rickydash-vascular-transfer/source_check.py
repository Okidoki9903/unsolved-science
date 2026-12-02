"""Re-extract published means, SEM and sample sizes from the two primary articles."""

import argparse
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.request import Request, urlopen


class Paragraphs(HTMLParser):
    def __init__(self):
        super().__init__()
        self.paragraphs = []
        self.parts = None
        self.rows = []
        self.row = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "p":
            self.parts = []
        if tag == "tr":
            self.row = []
        if tag in {"td", "th"} and self.row is not None:
            self.cell = []

    def handle_endtag(self, tag):
        if tag == "p" and self.parts is not None:
            self.paragraphs.append(" ".join("".join(self.parts).split()))
            self.parts = None
        if tag in {"td", "th"} and self.cell is not None:
            self.row.append(" ".join("".join(self.cell).split()))
            self.cell = None
        if tag == "tr" and self.row is not None:
            self.rows.append(self.row)
            self.row = None

    def handle_data(self, data):
        if self.parts is not None:
            self.parts.append(data)
        if self.cell is not None:
            self.cell.append(data)


def source_article(cache, short, url):
    p = cache / (short + ".html")
    if not p.exists():
        request = Request(url, headers={"User-Agent": "Academic data verification"})
        with urlopen(request, timeout=40) as response:
            data = response.read()
        parser = Paragraphs()
        parser.feed(data.decode())
        if len(parser.paragraphs) < 35:
            raise ValueError("Article text was unavailable from the archive.")
        p.write_bytes(data)
    parser = Paragraphs()
    parser.feed(p.read_text())
    return parser


def measures(paragraphs, identifier):
    matches = [p for p in paragraphs if identifier.casefold() in p.casefold()]
    if len(matches) != 1:
        raise ValueError(
            f"Could not identify the primary result paragraph for {identifier}"
        )
    text = matches[0]
    numbers = [
        (float(a), float(b))
        for a, b in re.findall(r"(-?\d+(?:\.\d+)?)\s*±\s*(\d+(?:\.\d+)?)", text)
    ]
    samples = [int(n) for n in re.findall(r"\bn\s*=\s*(\d+)", text)]
    return numbers, samples


def main(cache):
    cache.mkdir(parents=True, exist_ok=True)
    records = json.loads(Path(__file__).with_name("observations.json").read_text())
    human = records["human_coronary"]
    animal = records["guinea_pig_mesenteric"]
    coronary = source_article(cache, "coronary", human["source"]).paragraphs
    electrical_article = source_article(cache, "electrical", animal["source"])
    electrical = electrical_article.paragraphs
    assert any("All data are expressed as mean ± SEM" in p for p in coronary)
    assert any("mean ± standard error of the mean" in p for p in electrical)
    v, n = measures(
        coronary, "A marked reduction in dilation was observed in detector vessels"
    )
    assert v == [
        (human[g]["mean"], human[g]["sem"])
        for g in ("peroxide_removing_column", "control_column")
    ]
    assert n == [human["n"]]
    for table, prefix, order in (
        (
            "localized_electrical_input",
            "When the source cells were smooth muscle cells and the distant cells",
            ("muscle_to_endothelium", "endothelium_to_muscle"),
        ),
        (
            "evoked_responses",
            "The average relative amplitude in the smooth muscle cell of",
            ("endothelium_to_muscle", "muscle_to_endothelium"),
        ),
    ):
        values, samples = measures(electrical, prefix)
        block = animal[table]
        assert values == [(block[g]["mean"], block[g]["sem"]) for g in order]
        assert samples == [block[g]["n"] for g in order]
    rows = electrical_article.rows
    (idx,) = [
        i for i, row in enumerate(rows) if row and row[0].casefold().startswith("rin (")
    ]
    assert rows[idx + 1][0] == "n"
    assert ["", "With", "without", "Endothelial"] in rows[:idx]
    assert ["", "endothelium", "endothelium", "cells"] in rows[:idx]
    for tissue, col in (("muscle", 1), ("endothelium", 3)):
        measured = animal["input_resistances"][tissue]
        assert tuple(map(float, rows[idx][col].split(" ± "))) == (
            measured["mean"],
            measured["sem"],
        )
        assert int(rows[idx + 1][col]) == measured["n"]
    print(
        "Matched eight published means and SEMs, seven sample counts and both definitions of error."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    main(parser.parse_args().cache)
