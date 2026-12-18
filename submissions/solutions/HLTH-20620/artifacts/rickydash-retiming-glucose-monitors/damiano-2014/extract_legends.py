"""Extract numeric figure legends from Poppler text and reconcile the article's example."""

import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys


FIELDS = ["figure", "device", "count", "mean", "sd", "min", "max", "reference_pairs", "reference_count"]
AUTHOR_PDF_SHA256 = "f8c56d4124621674bef4562874df2fa504e158f17d61f904d5a24ac934c03125"
LEGEND = re.compile(
    r"(GlucoScout BG|Navigator|G4|Enlite)\s*\(\s*N\s*=\s*(\d+)"
    r"(?:\s*\[[^\]]+\])?\s*,\s*(\d+)\s*±\s*(\d+)\s*mg/dl,\s*"
    r"\[\s*(\d+)\s*,\s*(\d+)\s*\]\s*,\s*N\s*_?\s*r\s*=\s*(\d+)",
    flags=re.IGNORECASE,
)
DEVICES = ("Navigator", "G4", "Enlite")


def read_page(page, figure):
    legends = {}
    for hit in LEGEND.finditer(page):
        device = next(name for name in ("GlucoScout BG", *DEVICES) if name.lower() == hit[1].lower())
        if device in legends:
            raise ValueError(f"Duplicate legend for {device}, figure {figure}")
        legends[device] = tuple(map(int, hit.groups()[1:]))
    if set(legends) != {"GlucoScout BG", *DEVICES}:
        raise ValueError(f"Incomplete legends on figure {figure}: {sorted(legends)}")
    reference = legends["GlucoScout BG"]
    assert reference[0] == reference[-1]
    return [[figure, device, *legends[device], reference[0]] for device in DEVICES]


def convert(source, main_article=False):
    data = Path(source).read_bytes()
    pages = subprocess.check_output(["pdftotext", "-layout", str(source), "-"], encoding="utf-8").split("\f")
    if main_article:
        assert hashlib.sha256(data).hexdigest() == AUTHOR_PDF_SHA256
        return read_page(pages[4], 8)
    assert "Navigator" in pages[0] and "Enlite" in pages[0] and "Damiano" in pages[0]
    rows = []
    for figure in range(1, 25):
        text = pages[figure]
        if not re.search(rf"Supplemental\s+Figure\s+{figure}\s*\.", text, re.I):
            raise ValueError(f"Missing caption for supplemental figure {figure}")
        rows.extend(read_page(text, figure))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--main-article", action="store_true")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(FIELDS)
    writer.writerows(convert(args.pdf, args.main_article))
