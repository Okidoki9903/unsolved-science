"""Replay original weekly reports against two teams' real-time archive entries."""

import argparse
import csv
from datetime import date, timedelta
import io
import json
from math import expm1, log1p
from pathlib import Path
from statistics import mean
import subprocess

PIN = "661fc32c3146aa1c90e2c5369e28192699375ce8"
WEEK = timedelta(days=7)
LEVELS = (.025, .10, .25, .50, .75, .90, .975)
TEAMS = ("KIT-simple_nowcast", "NowcastHub-MedianEnsemble")
FIRST = date(2021, 7, 7)
START = date(2022, 1, 5)
END = date(2022, 6, 29)


def wednesdays(start, until):
    return [start + i * WEEK for i in range((until - start) // WEEK + 1)]


def load_panels(repo):
    def git(*args, **kwargs):
        return subprocess.check_output(["git", "--git-dir", str(repo), *args], **kwargs)

    tree = {}
    for line in git("ls-tree", "-r", PIN, "--", "data-processed", "data-truth/COVID-19/rolling-sum", text=True).splitlines():
        meta, name = line.split("\t", 1)
        tree[name] = meta.split()[2]
    sources = {}
    for d in wednesdays(FIRST, END + 12 * WEEK):
        sources[d, "RKI"] = f"data-truth/COVID-19/rolling-sum/{d}_COVID-19_hospitalization.csv"
        if START <= d <= END:
            for team in TEAMS:
                sources[d, team] = f"data-processed/{team}/{d}-{team}.csv"
    truth, published, absent = {}, {}, []
    for (d, series), path in sources.items():
        if path not in tree:
            absent.append(path)
            continue
        rows = csv.DictReader(io.StringIO(git("cat-file", "blob", tree[path]).decode("utf-8-sig")))
        if series == "RKI":
            truth[d] = {r["date"]: float(r["value"]) for r in rows if r["location"] == "DE" and r["age_group"] == "00+" and r["value"] not in ("NA", "")}
        else:
            values = {float(r["quantile"]):float(r["value"]) for r in rows if r["location"] == "DE" and r["age_group"] == "00+" and r["forecast_date"] == str(d) and r["target_end_date"] == str(d) and r["type"] == "quantile" and r["value"] not in ("NA", "")}
            if all(p in values for p in LEVELS):
                published[d, series] = [values[p] for p in LEVELS]
    return truth, published, absent


def predict(d, truth):
    current = truth.get(d, {})
    initial = current.get(str(d))
    if initial is None:
        return None
    pairs = []
    for age in range(6, 27):
        then = d - age * WEEK
        early = truth.get(then, {}).get(str(then))
        revised = current.get(str(then))
        if early is not None and revised is not None:
            pairs.append((log1p(revised) - log1p(early), 2 ** (-(age - 6) / 8)))
    if len(pairs) < 10:
        return None
    pairs.sort()
    total = sum(w for _, w in pairs)
    def quantile(p):
        cumul = 0.0
        for ratio, weight in pairs:
            cumul += weight
            if cumul >= p * total:
                return max(0.0, expm1(log1p(initial) + ratio))
        raise ArithmeticError("weighted quantile")
    return [quantile(p) for p in LEVELS]


def run(repo):
    truth, published, missing = load_panels(repo)
    cases, omitted = [], []
    for d in wednesdays(START, END):
        q = {"revision": predict(d, truth), **{t: published.get((d, t)) for t in TEAMS}}
        assert q["revision"] == predict(d, {k: v for k, v in truth.items() if k <= d})
        y = truth.get(d + 12 * WEEK, {}).get(str(d))
        if any(v is None for v in q.values()) or y is None:
            omitted.append({"day": str(d), "missing": [m for m, v in {**q, "reference": y}.items() if v is None]})
            continue
        cases.append({"day": str(d), "reference": y, "q": q})
    summary = {}
    for m in ("revision", *TEAMS):
        scores, covered80, covered95 = [], [], []
        for case in cases:
            y, q = case["reference"], case["q"][m]
            assert sorted(q) == q
            scores.append(2 / len(LEVELS) * sum(max(p*(y-x), (p-1)*(y-x)) for p,x in zip(LEVELS,q)))
            covered80.append(q[1] <= y <= q[-2])
            covered95.append(q[0] <= y <= q[-1])
        summary[m] = {"mean_wis": mean(scores), "coverage80": mean(covered80), "coverage95": mean(covered95)} if cases else None
    out = {"pin": PIN, "matched": len(cases), "omitted": omitted, "missing_files": missing, "summary": summary, "cases": cases}
    Path(__file__).with_name("results.json").write_text(json.dumps(out, indent=2)+"\n")
    print(json.dumps({k:out[k] for k in ("matched","omitted","summary")}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bare_clone", type=Path)
    run(parser.parse_args().bare_clone)
