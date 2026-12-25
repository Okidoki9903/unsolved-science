"""Compare deterministic regeneration with archive rows and the actual CPython RNG."""

import csv
import json
from pathlib import Path
import random
import sys
import zipfile
import numpy as np
from repetitions import encode


def main(path, dest):
    rng = random.Random(123456789)
    with (dest / "first-cohort-seeds.csv").open() as f:
        for i, (batch, seed) in enumerate(csv.reader(f)):
            assert i == int(batch) and rng.randint(0, 10**12) == int(seed)
            rng.seed(int(seed))
            for _ in range(25):
                for _ in range(40):
                    rng.sample(range(40), 2)
                for _ in range(40):
                    rng.choices([1, 0], weights=[0.5, 0.5], k=4)
    rows = json.loads((dest / "archive-periods.json").read_text())
    for k in [2, 3]:
        a = next(r for r in rows if (r["N"], r["K"]) == (40, k))
        with (dest / f"seed-cycle-{k}.csv").open() as f:
            b = next(csv.DictReader(f))
        assert (
            int(b["first_network"]) == a["transient_rows"]
            and int(b["period_networks"]) == a["period_rows"]
        )
    with zipfile.ZipFile(path) as z:
        data, width = encode(z, 40, 2)
    assert width == 1
    values = np.frombuffer(data, np.uint8)
    checkpoints = sorted(
        {
            0,
            len(values),
            *(range(250000, len(values), 250000)),
            *(v["one_pass_rows"] for v in rows if (v["N"], v["K"]) == (40, 2)),
        }
    )
    trajectory = []
    previous = count = 0
    for current in checkpoints:
        count += int(np.sum(values[previous:current] & 1))
        trajectory.append([current, count])
        previous = current
    (dest / "positive-discovery.json").write_text(
        json.dumps({"trajectory": trajectory}, indent=2) + "\n"
    )
    with (dest / "replay-probes.csv").open() as f:
        probes = list(csv.DictReader(f))
    assert all(
        values[int(p["zero_based_row"])] // 2 == int(p["effective_edges"])
        for p in probes
    )
    with (dest / "parity-pair-rows.csv").open() as f:
        hits = list(csv.DictReader(f))
    indices = set(int(h["zero_based_row"]) for h in hits)
    assert all(values[i] & 1 for i in indices)
    r = next(x for x in rows if (x["N"], x["K"]) == (40, 2))
    assert max(indices) < r["one_pass_rows"]
    out = dict(
        probe_effective_degrees_matched=len(probes),
        initial_CPython_cohort_seeds_matched=12,
        one_pass_networks=r["one_pass_rows"],
        one_pass_all_positive=r["one_pass_positive"],
        regenerated_two_node_cores=len(hits),
        one_pass_positive_networks_with_pair=len(indices),
        share_of_one_pass_positives_with_autonomous_pair=len(indices)
        / r["one_pass_positive"],
        observed_probability_with_pair=len(indices) / r["one_pass_rows"],
        positive_with_pair_in_cycle=sum(i >= r["transient_rows"] for i in indices),
        predicted_positive_archive_labels_matched=len(indices),
    )
    (dest / "seed-validation.json").write_text(json.dumps(out, indent=2) + "\n")
    print(out)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
