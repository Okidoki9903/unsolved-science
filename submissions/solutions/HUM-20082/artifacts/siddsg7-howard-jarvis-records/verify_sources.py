#!/usr/bin/env python3
"""Verify byte identity of the inspected facsimiles and the account total."""

import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen


IIIF = "https://image-uab.canadiana.ca/iiif/2/69429%2F"
IMAGE = "/full/max/0/default.jpg"
SOURCES = [
    ("duggan-figure23.jpg",
     "https://figures.academia-assets.com/67253737/figure_024.jpg",
     "ef03504072a48c2b25e1bda476f4503f4dd8eec8924b39d66fd05dfa40751931"),
    ("jarvis-453.jpg", IIIF + "c0pg1hh83r89" + IMAGE,
     "79db9cc1c3991a037d777145ea2615e41bd93e3feba1d5d96e6dcee6e76c3645"),
    ("jarvis-454.jpg", IIIF + "c0jq0sr0g07n" + IMAGE,
     "16d09ee4a39d46e11277539d2a72e9e1d478ee5d44b8173b2f25d9453f80fa9b"),
    ("jarvis-456.jpg", IIIF + "c0959c555g53" + IMAGE,
     "eb6d9c500e33a817452f7dccf8e9755166acc563d39f4f9a9f32a7e5fdb8cea3"),
    ("ty-346.jpg", IIIF + "c0vt1gj1308t" + IMAGE,
     "3dab250cf5f411a1ef3ad733fbcabd066c91e30821ff5ddd809beeb5a09000eb"),
    ("ty-347.jpg", IIIF + "c0r20rr3f755" + IMAGE,
     "950e53396e35387a25c7f22136bd919c95969f435600a36d3ba4f771fe6a6e8c"),
    ("ty-348.jpg", IIIF + "c0m901z5sg10" + IMAGE,
     "899e83099eb3ac9aaaab071e34425d28fda8a074d6cc365779166b5659fb0a10"),
    ("ty-350.jpg", IIIF + "c0br8md0gx7h" + IMAGE,
     "190542fe61fc71b2043bfc7ef89a37231ab195113aa0383cdded7ed3516bdd8f"),
    ("ty-351.jpg", IIIF + "c0736m05pb23" + IMAGE,
     "6c85d0588e9060e4743d9df5fd0db68b7fd8f36a07a97b75ed2ef6ec713beeff"),
    ("howard.pdf",
     "https://archive.org/download/incidentsinlifeo00howa/incidentsinlifeo00howa.pdf",
     "64a90e122fc6ff016c02dba09a19f73551e4a076cca73f6ab90ce5f3ecfcc1e6"),
    ("bagot.pdf", "https://nctr.ca/wp-content/uploads/2021/01/Bagot-report.pdf",
     "264e91872134f31f5627ebc78e31f54d721c1524eb8358034f53caa77976d90a"),
]
FEES = [(4, 10), (3, 10), (25, 0), (30, 0)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="fetch missing files")
    parser.add_argument("source_dir", type=Path)
    args = parser.parse_args()

    if args.download:
        args.source_dir.mkdir(parents=True, exist_ok=True)
    for name, url, expected in SOURCES:
        path = args.source_dir / name
        fetched = args.download and not path.exists()
        if fetched:
            with urlopen(url, timeout=45) as response:
                contents = response.read()
        else:
            contents = path.read_bytes()
        actual = sha256(contents).hexdigest()
        if actual != expected:
            raise SystemExit(f"{name} differs from the inspected copy: {actual}")
        if fetched:
            path.write_bytes(contents)
        print(f"{name} OK")

    total = sum(20 * pounds + shillings for pounds, shillings in FEES)
    if total != 63 * 20:
        raise SystemExit(f"Fees total {total} shillings, expected 1260")
    print("Four fees sum to £63 exactly (1,260 shillings).")


if __name__ == "__main__":
    main()
