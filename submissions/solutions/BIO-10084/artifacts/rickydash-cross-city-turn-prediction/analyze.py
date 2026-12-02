"""Cross-campaign tests of earlier companion motion on later pigeon turns."""

from argparse import ArgumentParser
from collections import Counter
import csv
import json
from pathlib import Path
import numpy as np

from features import HORIZONS, MODELS, build, design
from tracks import flights

PENALTY = 0.001


def prepare(source):
    records = {}
    inventory = []
    for camp, flight, names, first, grid, repairs in flights(source):
        data = build(names, first, grid)
        inventory.append(
            {
                "campaign": camp,
                "flight": flight,
                "archived_birds": len(names),
                "eligible_birds": 0 if data is None else len(set(data["birds"])),
                "eligible_cases": 0 if data is None else len(data["y"]),
                **repairs,
            }
        )
        if data is not None:
            records[camp, flight] = data
    return records, inventory


def training_set(records, model, h):
    x = np.concatenate([design(r, model, h) for r in records])
    y = np.concatenate([r["y"][:, h] for r in records])
    w = np.concatenate(
        [np.full(len(r["y"]), 1 / (len(records) * len(r["y"]))) for r in records]
    )
    return x, y, w


def fit(records, model, h):
    x, y, w = training_set(records, model, h)
    mean = w @ x
    scale = np.sqrt(w @ ((x - mean) ** 2))
    scale[scale < 1e-12] = 1
    target_mean = w @ y
    z = (x - mean) / scale
    gram = (z.T * w) @ z + PENALTY * np.eye(z.shape[1])
    coef = np.linalg.solve(gram, (z.T * w) @ (y - target_mean))
    return mean, scale, target_mean, coef


def predict(x, model):
    mean, scale, ym, coef = model
    v = (x - mean) / scale @ coef + ym
    norm = np.linalg.norm(v, axis=1)
    v[norm < 1e-14] = [1.0, 0.0]
    return v / np.linalg.norm(v, axis=1)[:, None]


def one_split(train, test):
    scores = []
    for j, horizon in enumerate(HORIZONS):
        for model in MODELS:
            result = fit(train, model, j)
            for (camp, flight), r in test.items():
                pred = predict(design(r, model, j), result)
                y = r["y"][:, j]
                angular = np.degrees(np.arccos(np.clip((pred * y).sum(axis=1), -1, 1)))
                cosine = 1 - (pred * y).sum(axis=1)
                scores.append(
                    dict(
                        campaign=camp,
                        flight=flight,
                        horizon=horizon,
                        model=model,
                        cases=len(y),
                        error_deg=float(angular.mean()),
                        cosine_loss=float(cosine.mean()),
                    )
                )
    return scores


def evaluate(records):
    scores = []
    for test_camp in ("D1", "D2"):
        train = [v for (c, _), v in records.items() if c != test_camp]
        test = {k: v for k, v in records.items() if k[0] == test_camp}
        scores += one_split(train, test)
    return scores


def report(scores):
    out = {}
    for tag in ("D1", "D2", "D2A", "D2B", "D2C"):
        selected = [
            r
            for r in scores
            if r["campaign"] == tag
            or (len(tag) == 3 and r["campaign"] == "D2" and r["flight"][2] == tag[-1])
        ]
        if not selected:
            continue
        out[tag] = {}
        for h in HORIZONS:
            per = {
                m: sorted(
                    (r for r in selected if r["horizon"] == h and r["model"] == m),
                    key=lambda r: r["flight"],
                )
                for m in MODELS
            }
            means = {
                m: float(np.mean([r["error_deg"] for r in rows]))
                for m, rows in per.items()
            }
            gains = np.array(
                [
                    a["error_deg"] - b["error_deg"]
                    for a, b in zip(per["geometry"], per["companions"], strict=True)
                ]
            )
            shifted_gain = np.array(
                [
                    a["error_deg"] - b["error_deg"]
                    for a, b in zip(per["geometry"], per["time_shift"], strict=True)
                ]
            )
            own = per["own"]
            out[tag][str(h)] = {
                "flights": len(own),
                "cases": sum(r["cases"] for r in own),
                "errors_deg": means,
                "companion_gain_over_geometry_deg": float(gains.mean()),
                "flights_improved": int((gains > 0).sum()),
                "gain_range_deg": [float(gains.min()), float(gains.max())],
                "shifted_companion_gain_deg": float(shifted_gain.mean()),
            }
    return out


def main(source, dest):
    records, inventory = prepare(source)
    scores = evaluate(records)
    without_ff2 = {k: r for k, r in records.items() if k != ("D1", "ff2")}
    sens = evaluate(without_ff2)
    dest.mkdir(exist_ok=True, parents=True)
    for fname, data in (("per-flight.csv", scores), ("source-audit.csv", inventory)):
        with (dest / fname).open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=data[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(data)
    summary = {
        "primary": report(scores),
        "omit_repeated_block_flight": report(sens),
        "eligible_rows": sum(len(r["y"]) for r in records.values()),
        "campaign_flights": dict(Counter(c for c, _ in records)),
    }
    (dest / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: v["2"] for k, v in summary["primary"].items()}, indent=2))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("source", type=Path)
    cli.add_argument("out", type=Path)
    a = cli.parse_args()
    main(a.source, a.out)
