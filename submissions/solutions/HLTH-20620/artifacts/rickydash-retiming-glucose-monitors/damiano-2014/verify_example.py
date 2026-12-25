"""Read Figure 1A using Poppler, then check its time match and assignment optima."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

import numpy as np
from scipy.optimize import linear_sum_assignment


PRIOR = Path(__file__).resolve().parents[1] / "damiano-2013" / "verify.py"
spec = importlib.util.spec_from_file_location("boston_2013_independent_checks", PRIOR)
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
DEVICES = ("Navigator", "G4", "Enlite")


def recover(svg):
    marks = defaultdict(list)
    vertical, horizontal = [], []
    for elem in ElementTree.parse(svg).iter("{http://www.w3.org/2000/svg}path"):
        color = elem.get("fill", "")
        if not color.startswith("rgb("):
            continue
        red, green, blue = map(float, prior.NUMBER.findall(color))
        shape = elem.get("d")
        ops = "".join(re.findall(r"[MLCZ]", shape))
        numbers = list(map(float, prior.NUMBER.findall(shape)))
        if not numbers:
            continue
        xs, ys = numbers[::2], numbers[1::2]
        width, height = max(xs)-min(xs), max(ys)-min(ys)
        mid = ((max(xs)+min(xs))/2, (max(ys)+min(ys))/2)
        if max(red,green,blue) < 20:
            if width < 0.21 and 2.02 < height < 2.14 and min(ys) > 260:
                vertical.append(mid[0])
            if width > 421 and height < 0.21 and len(ops) > 400:
                horizontal.append(mid[1])
        if min(red,green,blue) > 99:
            if ops == "MCCCC" and 1.45 < width < 1.55 and 1.45 < height < 1.55:
                marks["Navigator"].append(mid)
            if ops == "MLLLZM" and 1.15 < width < 1.25 and 1.15 < height < 1.25:
                marks["Enlite"].append(mid)
        if blue > 50 and red < 25 and ops == "MLLL" and width < 0.4 and 2.22 < height < 2.33:
            marks["G4"].append(mid)
    assert len(vertical) == 49 and len(horizontal) == 6
    x0, x48 = min(vertical), max(vertical)
    zero, y50, y70, y120, y180, y250 = sorted(horizontal, reverse=True)
    def value(y):
        return 50+(y-y50)*200/(y250-y50)
    assert [round(value(y)) for y in (zero,y70,y120,y180)] == [0,70,120,180]
    streams = {}
    for name in DEVICES:
        pts = marks[name]
        backwards = [i for i in range(1, len(pts)) if pts[i][0] < pts[i-1][0]-1]
        assert backwards == [len(pts)-1]  # the final mark is the legend swatch.
        readings = {}
        for x,y in pts[:-1]:
            cell = (x-x0)*13344/(x48-x0)
            t, g = round(cell), round(value(y))
            assert abs(t-cell) < 0.17 and abs(g-value(y)) < 0.15
            if 0 <= t <= 13344:
                assert t not in readings
                readings[t] = g
        streams[name] = readings
    return streams


def validate(pdf, result):
    assert sha256(pdf.read_bytes()).hexdigest() == result["article_sha256"]
    with TemporaryDirectory() as tmp:
        svg = Path(tmp) / "figure.svg"
        subprocess.run(["pdftocairo","-f","5","-l","5","-svg",str(pdf),str(svg)],check=True)
        streams = recover(svg)
    canonical = [[name, sorted(streams[name].items())] for name in DEVICES]
    checksum = sha256(json.dumps(canonical, separators=(",",":")).encode()).hexdigest()
    assert checksum == result["observations_sha256"]
    assert [len(streams[d]) for d in DEVICES] == [577,576,576]
    checked = positive = 0
    for threshold, case in result["results"].items():
        sums = defaultdict(Fraction)
        pairs_total = 0
        for a,b in combinations(DEVICES,2):
            x,y = streams[a],streams[b]
            row = case["device_pairs"][f"{a}/{b}"]
            choices = list(prior.time_dp(x,y,int(threshold),exhaustive=True))
            assert len(choices) == row["timing_optima"] == 1
            pairing = choices[0]
            assert len(pairing) == row["n"]
            checked += 1
            if not pairing:
                continue
            positive += 1
            tx,ty = np.array(pairing,dtype=int).T
            vx = [x[t] for t in tx]; vy = [y[t] for t in ty]
            chronological, unrestricted = prior.independent_costs(vx,vy,assignment=True)
            cost = np.abs(np.subtract.outer(vx,vy))
            lag = np.abs(tx[:,None]-ty)
            # Integer cross multiplication compares true plotted time with exactly 15 minutes.
            allowed = lag*(48*3600) <= 900*13344
            penalty = (int(cost.max())+1)*(len(cost)+1)
            left,right = linear_sum_assignment(np.where(allowed,cost,penalty))
            assert allowed[left,right].all()
            values = dict(original=chronological,unrestricted=unrestricted,fifteen_minutes=int(cost[left,right].sum()))
            assert row["sum_of_time_gaps_in_cells"] == int(abs(tx-ty).sum())
            assert values == row["sums_mg_dl"]
            pairs_total += len(pairing)
            for key,val in values.items():
                sums[key] += Fraction(val,len(pairing))
        assert pairs_total == case["pair_observations"]
        if all(s["n"] for s in case["device_pairs"].values()):
            assert {k:round(float(v/3),9) for k,v in sums.items()} == case["mean_mg_dl"]
            assert {k:round(float(sums[k]/sums["original"]),9) for k in ("fifteen_minutes","unrestricted")} == case["fractions"]
        else:
            assert not case["mean_mg_dl"] and not case["fractions"]
    return dict(poppler_source_digest=checksum, readings_recovered=sum(len(v) for v in streams.values()),
                timing_comparisons_verified=checked, positive_support_assignment_problems_verified=positive,
                all_printed_mean_results_verified=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pdf",type=Path)
    ap.add_argument("result",type=Path)
    args = ap.parse_args()
    print(json.dumps(validate(args.pdf,json.loads(args.result.read_text())),indent=2))
