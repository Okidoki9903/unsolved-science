"""Device agreement on the representative experiment shown in Boston Figure 1A."""

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re
import sys

import numpy as np
import pymupdf

from extract_legends import AUTHOR_PDF_SHA256, DEVICES, read_page

ARTIFACT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ARTIFACT / "openhumans"))
sys.path.insert(0, str(ARTIFACT))
from audit import edges_within, nearest_assignment
from fixed_window import fixed_cost


GRID = 13_344
SECONDS = 48*3600
LEVELS = (50, 70, 120, 180, 250)


def coordinates(pdf):
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == AUTHOR_PDF_SHA256
    with pymupdf.open(pdf) as doc:
        page = doc[4]
        legend = {row[1]: row[2:] for row in read_page(page.get_text(), 8)}
        words = page.get_text("words")
        clock = [w[4] for w in words if 260 < w[1] < 275 and re.fullmatch(r"\d{1,2}:00", w[4])]
        assert clock == [f"{(18+3*i)%24}:00" for i in range(17)]
        hours, levels = [], []
        markers = {name: [] for name in DEVICES}
        for shape in page.get_drawings():
            if not shape["fill"]:
                continue
            red, green, blue = shape["fill"]
            rect, n = shape["rect"], len(shape["items"])
            w, h = rect.width, rect.height
            center = ((rect.x0+rect.x1)/2, (rect.y0+rect.y1)/2)
            if max(red, green, blue) < 0.2:
                if n == 102 and 0.18 < w < 0.20 and h > 172:
                    hours.append(center[0])
                if n == 1 and 2 < w < 2.2 and rect.x1 < 99 and h < 0.3:
                    levels.append(center[1])
                if n == 20 and 1.8 < w < 2 and 1.8 < h < 2:
                    markers["Navigator"].append(center)
            if blue > 0.5 and red < 0.25 and n == 3 and 2.22 < w < 2.33 and 0.3 < h < 0.45:
                markers["G4"].append(center)
            if green > 0.5 and red < 0.25 and n == 16 and 1.5 < w < 1.7 and 1.5 < h < 1.7:
                markers["Enlite"].append(center)
        hours.sort()
        levels.sort(reverse=True)
        assert len(hours) == 49 and max(abs(np.array(hours)-np.linspace(hours[0],hours[-1],49))) < 0.002
        assert len(levels) == len(LEVELS)
        slope, origin = np.polyfit(LEVELS, levels, 1)
        assert max(abs((levels-origin)/slope-LEVELS)) < 0.04
        for level, y in zip(LEVELS, levels):
            assert any(w[4] == str(level) and w[1] < y < w[3] and w[2] < hours[0] for w in words)
        streams, stats = {}, {}
        for name, points in markers.items():
            swatch = points.pop()
            assert any(0 < label.x0-swatch[0] < 14 and label.y0-1 <= swatch[1] <= label.y1+1
                       for label in page.search_for(name))
            ts = [(x-hours[0])*GRID/(hours[-1]-hours[0]) for x, _ in points]
            vs = [(y-origin)/slope for _, y in points]
            time_res = max(abs(t-round(t)) for t in ts)
            value_res = max(abs(g-round(g)) for g in vs)
            assert time_res < 0.11 and value_res < 0.10
            records = {round(t): round(v) for t, v in zip(ts, vs)}
            assert len(records) == len(points)
            inside = {t:g for t,g in records.items() if 0 <= t <= GRID}
            values = list(inside.values())
            count, mean, sd, low, high, _, _ = legend[name]
            assert (len(inside), round(np.mean(values)), round(np.std(values)), min(values), max(values)) == (count, mean, sd, low, high)
            streams[name] = inside
            stats[name] = dict(inside=len(inside), before=sum(t<0 for t in records),
                               after=sum(t>GRID for t in records), printed_range=[low, high],
                               maximum_time_residual_grid_cells=round(time_res,5),
                               maximum_glucose_residual_mg_dl=round(value_res,5))
    return streams, stats


def digest(streams):
    payload = [[name, sorted(streams[name].items())] for name in DEVICES]
    return hashlib.sha256(json.dumps(payload, separators=(",",":")).encode()).hexdigest()


def pair_result(x, y, radius):
    pairs, ways = nearest_assignment(edges_within(x, y, radius))
    if not pairs:
        return dict(n=0, timing_optima=ways)
    tx, ty = np.array(pairs, dtype=np.int64).T
    vx = np.array([x[t] for t in tx]); vy = np.array([y[t] for t in ty])
    c = abs(vx[:,None]-vy); lag = abs(tx[:,None]-ty)
    vals = {"original":int(np.trace(c)), "unrestricted":int(abs(np.sort(vx)-np.sort(vy)).sum())}
    vals["fifteen_minutes"] = fixed_cost(c, lag, 900*GRID//SECONDS)["cost_sum"]
    assert vals["unrestricted"] <= vals["fifteen_minutes"] <= vals["original"]
    return dict(n=len(pairs), timing_optima=ways, sum_of_time_gaps_in_cells=int(abs(tx-ty).sum()),
                sums_mg_dl=vals)


def calculate(pdf):
    streams, quality = coordinates(pdf)
    results = {}
    for radius in (8, 9, 10, 11):
        rows = {f"{a}/{b}":pair_result(streams[a],streams[b],radius) for a,b in combinations(DEVICES,2)}
        avg = {}
        if all(v["n"] for v in rows.values()):
            for metric in ("original","fifteen_minutes","unrestricted"):
                avg[metric] = sum(Fraction(v["sums_mg_dl"][metric],v["n"]) for v in rows.values())/3
            fractions = {m:round(float(avg[m]/avg["original"]),9) for m in ("fifteen_minutes","unrestricted")}
        else:
            fractions = {}
        results[str(radius)] = dict(device_pairs=rows, pair_observations=sum(z["n"] for z in rows.values()),
                                    mean_mg_dl={k:round(float(v),9) for k,v in avg.items()}, fractions=fractions)
    return dict(article_sha256=AUTHOR_PDF_SHA256, supplemental_figure=8, article_figure="1A",
                elapsed_time_cells_in_48_hours=GRID, initial_120s_cells=120*GRID//SECONDS,
                initial_150s_cells=150*GRID//SECONDS, observations_sha256=digest(streams),
                source_checks=quality, results=results)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pdf", type=Path)
    print(json.dumps(calculate(ap.parse_args().pdf),indent=2))
