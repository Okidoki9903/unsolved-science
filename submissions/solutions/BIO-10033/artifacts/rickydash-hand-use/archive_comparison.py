"""Apply the full-cohort fit to hand-use summaries in an earlier published table."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

import numpy as np

from hand import read_hand, visit_mean


SOURCE = "2013-table4.xml"
DIGEST = "40ba70f0c9bcd3a30732447b842d6046b4defecdabcfb905bf9824b4676e0b6e"


def compare(root):
    with (root / SOURCE).open("rb") as f:
        if file_digest(f, "sha256").hexdigest() != DIGEST:
            raise ValueError("2013 archived table source changed")
    node = ET.parse(root / SOURCE)
    table = next(
        t for t in node.findall(".//table-wrap") if t.findtext("label") == "Table 4"
    )
    pairs = []
    for tr in table.findall(".//tbody/tr"):
        cells = tr.findall("td")
        if len(cells) == 1:
            continue
        if len(cells) != 4:
            raise ValueError("Unexpected table structure")
        hand_values = []
        for cell in cells[2:]:
            text = "".join(cell.itertext()).strip()
            match = re.fullmatch(r"([0-9.]+)\s*\([0-9.]+\)", text)
            if not match:
                raise ValueError("Unknown hand percentage format")
            hand_values.append(2 * float(match.group(1)) / 100 - 1)
        pairs.append(hand_values)
    if len(pairs) != 38:
        raise ValueError("Expected all 38 published rows")
    earlier, later = np.array(pairs).T
    _, infant, toddler = read_hand(root)
    x, y = visit_mean(infant, 6), visit_mean(toddler, 4)
    ok = np.isfinite(x) & np.isfinite(y)
    slope, intercept = np.polyfit(x[ok], y[ok], 1)
    predictions = {
        "training_mean": np.full(len(later), y[ok].mean()),
        "carry_forward": earlier,
        "primary_cohort_fit": intercept + slope * earlier,
    }
    return {
        "children_in_table": len(pairs),
        "fit_children": int(ok.sum()),
        "fit_slope": float(slope),
        "fit_intercept": float(intercept),
        "table_correlation": float(np.corrcoef(earlier, later)[0, 1]),
        "errors": {
            k: {
                "rmse": float(np.sqrt(np.mean((later - p) ** 2))),
                "mae": float(np.abs(later - p).mean()),
            }
            for k, p in predictions.items()
        },
        "overlap": "Unknown person overlap between publications. No pooled sample or independent replication claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("results", type=Path)
    a = parser.parse_args()
    a.results.mkdir(parents=True, exist_ok=True)
    (a.results / "archive_comparison.json").write_text(
        json.dumps(compare(a.source), indent=2, allow_nan=False) + "\n"
    )
