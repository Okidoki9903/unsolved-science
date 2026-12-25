"""Independently reproduce the leave-temperature-out predictions by block deletion."""

import argparse
from collections import Counter
import csv
import json
import math
from pathlib import Path
from statistics import mean

import numpy as np


def check(out):
    with (out / "predictions.csv").open(newline="") as stream:
        records = list(csv.DictReader(stream))
    with (out / "batches.csv").open(newline="") as stream:
        batch_table = { (r["species"], r["batch"]): r for r in csv.DictReader(stream)}
    results = json.loads((out / "results.json").read_text())
    n_predictions = 0
    n_pairs = 0
    for species in ("fly", "frog"):
        rows = [r for r in records if r["species"] == species]
        batch_counts = Counter(r["batch"] for r in rows)
        w = np.sqrt([1 / batch_counts[r["batch"]] for r in rows])
        temp = np.array([float(r["temp"]) for r in rows])
        early = np.log([float(r["early"]) for r in rows])
        target = np.log([float(r["later"]) for r in rows])
        u = (1/(temp+273.15) - 1/293.15) * 100000
        assert len(rows) == results[species]["embryos"]
        for model in ("temperature", "temperature_and_pace", "constant", "proportional"):
            features = [np.ones_like(u)]
            if model in ("temperature", "temperature_and_pace"):
                features.extend((u, u**2))
            if model == "temperature_and_pace":
                features.append(early)
            x = np.column_stack(features) * w[:, None]
            y = (target - (early if model == "proportional" else 0)) * w
            gram = np.einsum("ij,ik->jk", x, x)
            inverse_times_x = np.linalg.solve(gram, x.T)
            hat = np.einsum("ij,jk->ik", x, inverse_times_x)
            resid = y - np.einsum("ij,j->i", hat, y)
            expected = np.array([float(r[model]) for r in rows])
            for t in set(temp):
                held = np.flatnonzero(temp == t)
                deleted_resid = np.linalg.solve(np.eye(len(held)) - hat[np.ix_(held, held)], resid[held])
                independent = np.exp(target[held] - deleted_resid / w[held])
                np.testing.assert_allclose(independent, expected[held], rtol=1e-8, atol=1e-6)
                n_predictions += len(held)
        for b in batch_counts:
            group = [r for r in rows if r["batch"] == b]
            err = mean(abs(float(a["later"]) - float(d["temperature_and_pace"])) for a in group for d in group)
            assert math.isclose(err, float(batch_table[species,b]["within_batch_permuted"]), abs_tol=1e-9)
            n_pairs += len(group)**2
        for model, value in results[species]["batch_balanced_MAE_min"].items():
            expected = mean(float(batch_table[species, b][model]) for b in batch_counts)
            assert math.isclose(value, expected, abs_tol=1e-9)
    print(f"Reproduced {n_predictions} predictions by block deletion and {n_pairs} donor–recipient pairs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    check(parser.parse_args().out)
