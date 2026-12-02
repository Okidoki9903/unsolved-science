"""Measure cross-imaging agreement of matched wings in two primary fly archives."""

import argparse
import csv
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import Request, urlopen

import numpy as np


SOURCES = {
    "all_wings.tsv": (
        "https://raw.githubusercontent.com/gigascience/Wing_Biometrics_2015/103d768e1df951906658c170d35a350817e67412/data/all_wings.tsv",
        "07dcac96465057e6b8f613a3c0292e5e12ce79937c102de3c03b3d3279733172",
    ),
    "pnas.2211210120.sd11.csv": (
        "https://pmc-oa-opendata.s3.amazonaws.com/PMC10175750.1/pnas.2211210120.sd11.csv",
        "121dd61ef6de21140540429c3b7c683ba902ddee2f3b89b88a135c3f84e26298",
    ),
}
SEED = 10029
DRAWS = 4000


def fetch(cache, filename):
    url, expected = SOURCES[filename]
    path = cache / filename
    if not path.exists():
        cache.mkdir(parents=True, exist_ok=True)
        req = Request(url, headers={"User-Agent": "Bilateral-growth-reanalysis/1.0"})
        with urlopen(req, timeout=55) as fd:
            content = fd.read()
        if sha256(content).hexdigest() != expected:
            raise ValueError("Unexpected source at " + url)
        path.write_bytes(content)
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError("Changed source at " + str(path))
    return path


def giga(path):
    rows = defaultdict(lambda: defaultdict(list))
    scales = defaultdict(lambda: defaultdict(list))
    by_config = defaultdict(Counter)
    with path.open(newline="") as fd:
        for r in csv.DictReader(fd, delimiter="\t"):
            who = (r["genotype"], r["sex"], r["ID"])
            config = (r["side"], r["microscope"], r["magnification"])
            image_setting = (r["dimensions"], r["Scale"])
            scales[who][config].append(image_setting)
            by_config[config[1:]][image_setting] += 1
            size = float(r["CentroidSize"])
            coords = [float(r[f"{axis}{i}"]) for i in range(1, 49) for axis in "XY"]
            assert size > 0 and np.isfinite(coords).all()
            rows[who][config].append(np.array([np.log(size), *coords]))
    profile = Counter((len(d), max(map(len, d.values()))) for d in rows.values())
    canonical = {k: max(count, key=count.get) for k, count in by_config.items()}
    subset_canonical = {}
    subset_same = {}
    for who, measurements in rows.items():
        defs = scales[who]
        if len(defs) != 8 or any(len(v) != 1 for v in defs.values()):
            continue
        if all(st[0] == canonical[key[1:]] for key, st in defs.items()):
            subset_canonical[who] = measurements
        if all(defs["L", *key][0] == defs["R", *key][0] for key in canonical):
            subset_same[who] = measurements
    return (
        rows,
        subset_canonical,
        subset_same,
        dict(
            settings={
                "/".join(key): {"/".join(setting): n for setting, n in cnt.items()}
                for key, cnt in by_config.items()
            },
            measurement_rows=sum(sum(map(len, a.values())) for a in rows.values()),
            distinct_flies=len(rows),
            flies_with_any_duplicate_channel=sum(
                m for (n, k), m in profile.items() if k > 1
            ),
            complete_eight_singleton_measurements=profile[8, 1],
        ),
    )


def giga_panel(rows, needed, arms, shape=False):
    groups = defaultdict(list)
    for (stock, sex, who), config in sorted(rows.items()):
        if any(
            len(config.get((side, *c), [])) != 1 for side in ["L", "R"] for c in needed
        ):
            continue

        def vector(side, arm):
            vv = np.mean([config[side, *c][0] for c in arm], axis=0)
            return vv[1:] if shape else vv[:1]

        groups[stock + "/" + sex].append(
            [vector(side, arm) for arm in arms for side in ["L", "R"]]
        )
    return {k: np.asarray(v) for k, v in groups.items()}


def sepsid(path):
    individuals = defaultdict(dict)
    with path.open(newline="", encoding="utf-8-sig") as fd:
        next(fd)
        next(fd)
        for r in csv.DictReader(fd, delimiter=";"):
            who, side, measure = (
                r[k].strip() for k in ("individual", "side", "measurement")
            )
            if not who or not side or not measure:
                continue
            taxon = r["taxon"].strip()
            d = individuals[taxon, who]
            assert (side, measure) not in d
            size = float(r["centroid size (in mm)"])
            assert size > 0 and np.isfinite(size)
            d[side, measure] = np.log(size)
    groups = defaultdict(list)
    for (taxon, _), row in sorted(individuals.items()):
        assert set(row) == {(s, m) for m in "12" for s in "12"}
        groups[taxon].append([[row[s, m]] for m in "12" for s in "12"])
    return {k: np.asarray(v) for k, v in groups.items()}


def moments(group, counts):
    # A-left, A-right, B-left, B-right. Rows of counts are whole-fly bootstrap draws.
    n = group.shape[0]
    weights = counts / n
    means = np.einsum("bi,ikd->bkd", weights, group, optimize=True)

    def covariance(i, j):
        raw = np.einsum("ij,ij->i", group[:, i, :], group[:, j, :])
        return weights @ raw - np.einsum("ij,ij->i", means[:, i, :], means[:, j, :])

    ll = covariance(0, 2)
    rr = covariance(1, 3)
    lr = covariance(0, 3)
    rl = covariance(1, 2)
    same = (ll + rr) - (lr + rl)
    other = ll + rr + (lr + rl) / (n - 1)
    return np.column_stack([same, other])


def extra_metrics(group, primary):
    a = group[:, 0, :] - group[:, 1, :]
    b = group[:, 2, :] - group[:, 3, :]
    a0, b0 = a - a.mean(axis=0), b - b.mean(axis=0)
    va, vb = np.mean(np.sum(a0 * a0, axis=1)), np.mean(np.sum(b0 * b0, axis=1))
    r = dict(
        signed_difference_channel_correlation=float(primary[0] / np.sqrt(va * vb)),
        raw_side_difference_rms_each_channel=np.sqrt(
            [np.mean(np.sum(a * a, axis=1)), np.mean(np.sum(b * b, axis=1))]
        ).tolist(),
        centered_side_difference_variance_each_channel=[float(va), float(vb)],
    )
    if group.shape[-1] == 1:
        r["mean_log_side1_minus_side2_each_channel"] = [
            float(a.mean()),
            float(b.mean()),
        ]
    return r


def point(value):
    same, other = map(float, value)
    assert other > 0
    return dict(
        repeatable_paired_difference_variance=same,
        unrelated_difference_variance=other,
        percent_reduction=100 * (1 - same / other),
        paired_repeatable_rms=float(np.sqrt(same)) if same >= 0 else None,
        unrelated_repeatable_rms=float(np.sqrt(other)),
    )


def intervals(draws):
    same, other = draws.T
    assert np.all(other > 0)
    return dict(
        percent_reduction=np.quantile(
            100 * (1 - same / other), [0.025, 0.975]
        ).tolist(),
        paired_repeatable_variance=np.quantile(same, [0.025, 0.975]).tolist(),
        unrelated_repeatable_variance=np.quantile(other, [0.025, 0.975]).tolist(),
    )


def analyze(groups):
    rng = np.random.default_rng(SEED)
    result, points, boot = {}, [], []
    for name, group in sorted(groups.items()):
        n = len(group)
        # Per-side offsets do not affect centered covariances. Reduce cancellation for log sizes.
        stabilized = group - group.mean(axis=0, keepdims=True)
        v = moments(stabilized, np.ones((1, n)))[0]
        vec = []
        for _ in range(DRAWS // 100):
            count = rng.multinomial(n, np.full(n, 1 / n), size=100)
            vec.append(moments(stabilized, count))
        draws = np.vstack(vec)
        points.append(v)
        boot.append(draws)
        result[name] = dict(
            flies=n,
            **point(v),
            **extra_metrics(group, v),
            bootstrap_95=intervals(draws),
        )
    return dict(
        groups=result,
        equal_group_weight=dict(
            flies=sum(len(v) for v in groups.values()),
            groups=len(groups),
            **point(np.mean(points, axis=0)),
            bootstrap_95=intervals(np.mean(boot, axis=0)),
        ),
    )


def main(cache, out):
    raw, canonical, same_settings, profile = giga(fetch(cache, "all_wings.tsv"))
    external = sepsid(fetch(cache, "pnas.2211210120.sd11.csv"))
    both = [(d, m) for d in ["lei", "oly"] for m in ["2X", "4X"]]
    by_device = [both[:2], both[2:]]
    low = [both[0], both[2]]
    high = [both[1], both[3]]
    panels = {
        "size_both_magnifications": giga_panel(raw, both, by_device),
        "size_2x": giga_panel(raw, both, [[low[0]], [low[1]]]),
        "size_4x": giga_panel(raw, both, [[high[0]], [high[1]]]),
        "size_across_magnifications": giga_panel(raw, both, [low, high]),
        "size_2x_available": giga_panel(raw, low, [[low[0]], [low[1]]]),
        "shape_48_points": giga_panel(raw, both, by_device, shape=True),
    }
    additional = {
        "size_canonical_settings": giga_panel(canonical, both, by_device),
        "size_same_settings_on_both_sides": giga_panel(same_settings, both, by_device),
        "shape_canonical_settings": giga_panel(canonical, both, by_device, shape=True),
        "shape_same_settings_on_both_sides": giga_panel(
            same_settings, both, by_device, shape=True
        ),
    }
    results = {
        "posthoc_settings": {k: analyze(panel) for k, panel in additional.items()},
        "sources": {k: v[1] for k, v in SOURCES.items()},
        "design_inventory": profile,
        "drosophila": {k: analyze(panel) for k, panel in panels.items()},
        "sepsis_size": analyze(external),
        "bootstrap_draws": DRAWS,
    }
    out.mkdir(parents=True, exist_ok=True)
    (out / "results.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )
    for name, res in results["drosophila"].items():
        v = res["equal_group_weight"]
        print(
            name,
            v["flies"],
            v["percent_reduction"],
            v["bootstrap_95"]["percent_reduction"],
            v["paired_repeatable_rms"],
            v["unrelated_repeatable_rms"],
        )
    for name, v in results["sepsis_size"]["groups"].items():
        print(
            name,
            v["flies"],
            v["percent_reduction"],
            v["bootstrap_95"]["percent_reduction"],
            v["paired_repeatable_rms"],
            v["unrelated_repeatable_rms"],
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache, a.out)
