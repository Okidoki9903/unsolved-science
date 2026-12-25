"""Rebuild the geographic donor selections using pinned station metadata alone."""

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
META = HERE.parent / "metadata"
sys.path.insert(0, str(META))
from audit import audit, distance, read_stations, write_csv


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=META / "data")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    expected = json.loads((META / "inputs.sha256.json").read_text())
    stations, _ = read_stations(args.data, expected)
    by_id = {s.id: s for s in stations}
    pool = [s for s in stations if s.dataset == "camels"]
    _, pairs, _ = audit(stations)
    targets = [
        p for p in pairs if p["core_dataset"] == "camels" and p["country"] == "US"
    ]
    if len({p["national_id"] for p in targets}) != len(targets) or len(
        {p["grdc_id"] for p in targets}
    ) != len(targets):
        raise ValueError("Selected aliases must be one-to-one")
    results = []
    for row in targets:
        target = by_id[row["grdc_id"]]
        choices = sorted((distance(target, s), s.id, s.national_id) for s in pool)
        near = choices[0]
        distinct = next(x for x in choices if x[2] != row["national_id"])
        results.append(
            dict(
                target=target.id,
                national_id=row["national_id"],
                nearest=near[1],
                km_open=round(near[0], 6),
                distinct=distinct[1],
                km_blocked=round(distinct[0], 6),
            )
        )
    write_csv(args.out, results)
    print(f"{len(results)} targets, {len(pool)} candidate donors")


if __name__ == "__main__":
    main()
