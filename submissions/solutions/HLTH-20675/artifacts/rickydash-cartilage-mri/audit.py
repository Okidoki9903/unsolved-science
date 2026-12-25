"""Independent standard-library calculations; no NumPy/SciPy/analysis imports."""

import argparse, collections, csv, gzip, hashlib, json, math, re
from pathlib import Path

MODELS = ("mean", "region", "region_group", "region_group_t2", "region_group_cw100")


def read_rows(root):
    rows = list(csv.DictReader((root / "data/source_subset.csv").open()))
    for r in rows:
        r["sample_index"] = int(r["sample_index"])
        r["roi"] = int(r["roi"])
        for key, name in [("T2_profile_ms", "t2"), ("CW100_profile_ms", "cw100")]:
            vv = json.loads(r[key])
            ok = [x for x in vv if x is not None and math.isfinite(x) and x > 0]
            r[name] = math.fsum(ok) / len(ok) if len(ok) >= 10 else None
        for name, key in [("Eeq", "source_Eeq_Pa"), ("Edyn", "source_Edyn_Pa")]:
            r[name] = float(r[key]) / 1000000 if r[key] else None
    return rows


def solve(a, b):
    a = [list(row) + [bb] for row, bb in zip(a, b)]
    n = len(b)
    for k in range(n):
        pivot = max(range(k, n), key=lambda i: abs(a[i][k]))
        a[k], a[pivot] = a[pivot], a[k]
        assert abs(a[k][k]) > 1e-12, "Singular independent normal equation"
        scale = a[k][k]
        a[k] = [v / scale for v in a[k]]
        for i in range(n):
            if i == k:
                continue
            scale = a[i][k]
            a[i] = [x - scale * y for x, y in zip(a[i], a[k])]
    return [row[-1] for row in a]


def vector(r, model, regions):
    if model == "mean":
        return [1.0]
    v = [float(r["roi"] == i) for i in regions]
    if "group" in model:
        v.append(float(r["group"] == "experimental"))
    if model.endswith("_t2"):
        v.append(r["t2"])
    elif model.endswith("_cw100"):
        v.append(r["cw100"])
    return v


def independent_predict(train, test, model, target):
    regions = sorted({r["roi"] for r in train})
    xx = [vector(r, model, regions) for r in train]
    n = len(xx[0])
    # Column scaling improves normal-equation conditioning without changing OLS.
    scales = [math.sqrt(math.fsum(x[j] * x[j] for x in xx)) for j in range(n)]
    zz = [[v / s for v, s in zip(x, scales)] for x in xx]
    gram = [[math.fsum(x[i] * x[j] for x in zz) for j in range(n)] for i in range(n)]
    rhs = [math.fsum(x[i] * r[target] for x, r in zip(zz, train)) for i in range(n)]
    beta = solve(gram, rhs)
    return [
        math.fsum(b * v / s for b, v, s in zip(beta, vector(r, model, regions), scales))
        for r in test
    ]


def loo(rows, model, target):
    out = []
    for r in rows:
        train = [q for q in rows if q["animal_id"] != r["animal_id"]]
        out.append(independent_predict(train, [r], model, target)[0])
    return out


def donor_mse(rows, pred, target):
    aa = sorted({r["animal_id"] for r in rows})
    return {
        a: math.fsum(
            (p - r[target]) ** 2 for p, r in zip(pred, rows) if r["animal_id"] == a
        )
        / sum(r["animal_id"] == a for r in rows)
        for a in aa
    }


def faster_loo(rows, model, target):
    # Identical scalar solver, once per held-out animal instead of once per ROI.
    out = [None] * len(rows)
    for a in sorted({r["animal_id"] for r in rows}):
        idx = [i for i, r in enumerate(rows) if r["animal_id"] == a]
        pp = independent_predict(
            [r for r in rows if r["animal_id"] != a],
            [rows[i] for i in idx],
            model,
            target,
        )
        for i, p in zip(idx, pp):
            out[i] = p
    return out


def quantile(x, p):
    x = sorted(x)
    index = (len(x) - 1) * p
    lo = math.floor(index)
    hi = math.ceil(index)
    return x[lo] + (index - lo) * (x[hi] - x[lo])


def source_audit(root, source, rows):
    from mat5_source_reader import read_all_data

    raw = source.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == "f3f7ef4cd1860df31af4388cb519d0bd8d5c11510eee5e4f9639f554a1d5168f"
    mat = read_all_data(source)
    checked = 0
    for r in rows:
        sample = r["sample_index"] - 1
        roi = r["roi"] - 1
        name = mat.field("name", sample).text()
        m = re.search(r"Pony_(C\d+|\d+)_?([LR])_01$", name)
        assert m
        assert (r["animal_id"], r["side"]) == m.groups()
        assert r["group"] == (
            "control" if m.group(1).startswith("C") else "experimental"
        )
        q = mat.field("qMRI_Data", sample)
        candidates = {q.field("name", i).text(): i for i in range(q.count)}
        ti = next(i for name, i in candidates.items() if "_T2FSE_" in name)
        ci = next(i for name, i in candidates.items() if "_CWT1r_disp_" in name)
        for key, qi in [("T2_profile_ms", ti), ("CW100_profile_ms", ci)]:
            vals = q.field("NormROIsProf", qi).cell(0).cell(roi).numeric()
            expected = json.loads(r[key])
            assert len(vals) == len(expected) == 20
            for a, b in zip(vals, expected):
                assert (b is None and not math.isfinite(a)) or a == b
                checked += 1
        for name, key in [("E_eq", "source_Eeq_Pa"), ("E_dyn", "source_Edyn_Pa")]:
            v = mat.field(name, sample).cell(roi).numeric()
            assert len(v) == 1
            assert (not r[key] and not math.isfinite(v[0])) or v[0] == float(r[key])
            checked += 1
    return {
        "status": "PASS",
        "method": "Independent lazy MATLAB-v5 binary decoder using struct/zlib; no SciPy",
        "source_mat_sha256": sha,
        "source_numeric_values_exactly_checked": checked,
        "sample_animal_side_links_checked": 20,
    }


def audit(root, source=None):
    freeze = json.loads((root / "results/protocol_freeze.json").read_text())
    assert (
        hashlib.sha256((root / "protocol.json").read_bytes()).hexdigest()
        == freeze["protocol_sha256"]
    )
    rows = read_rows(root)
    assert len(rows) == 80
    assert all(
        sum(r["animal_id"] == a for r in rows) == 8
        for a in {r["animal_id"] for r in rows}
    )
    result = {
        "status": "PASS",
        "implementation": "Independent scalar OLS with partial-pivot elimination and column scaling; no imports from analysis.py",
    }
    result["source"] = (
        source_audit(root, source, rows)
        if source
        else {
            "status": "NOT_REPEATED",
            "reason": "Portable subset audit only; original MAT not supplied",
        }
    )
    summary = json.loads((root / "results/summary.json").read_text())
    folds = json.loads((root / "results/folds.json").read_text())
    stored = list(csv.DictReader((root / "results/predictions.csv").open()))
    maxdifference = 0.0
    checks = 0

    def check_predictions(data, pp, split, target, model, alignment="paired"):
        nonlocal maxdifference, checks
        ss = [
            r
            for r in stored
            if r["split"] == split
            and r["target"] == target
            and r["model"] == model
            and r["alignment"] == alignment
        ]
        lookup = {(int(r["sample_index"]), int(r["roi"])): r for r in ss}
        assert len(lookup) == len(data)
        for r, p in zip(data, pp):
            rr = lookup[(r["sample_index"], r["roi"])]
            assert float(rr["measured_MPa"]) == r[target]
            maxdifference = max(maxdifference, abs(p - float(rr["predicted_MPa"])))
            checks += 1

    # Verify all target/model folds, including all documented animal exclusions.
    for target in ("Eeq", "Edyn"):
        assert len(rows) == summary["eligibility"][target]["ROIs"]
        for model in MODELS:
            pp = faster_loo(rows, model, target)
            check_predictions(rows, pp, "leave_pony_out", target, model)
            mse = donor_mse(rows, pp, target)
            expect = summary["leave_pony_out"][target][model]
            assert math.isclose(
                math.sqrt(math.fsum(mse.values()) / len(mse)),
                expect["animal_balanced_RMSE_MPa"],
                rel_tol=1e-10,
                abs_tol=1e-12,
            )
            for a, v in mse.items():
                assert math.isclose(
                    v, expect["animal_MSE_MPa2"][a], rel_tol=1e-10, abs_tol=1e-12
                )
            assert sum(p < 0 for p in pp) == expect["negative_predictions"]
            for f in folds[target][model]:
                assert f["test_animal"] not in f["training_animals"]
                assert set(f["training_animals"]) == set(mse) - {f["test_animal"]}
                assert (
                    f["columns"]
                    == {
                        "mean": 1,
                        "region": 4,
                        "region_group": 5,
                        "region_group_t2": 6,
                        "region_group_cw100": 6,
                    }[model]
                )
        for g in ("experimental", "control"):
            train = [r for r in rows if r["group"] != g]
            test = [r for r in rows if r["group"] == g]
            assert {r["animal_id"] for r in train}.isdisjoint(
                {r["animal_id"] for r in test}
            )
            for model in ("region", "region_t2", "region_cw100"):
                pp = independent_predict(train, test, model, target)
                check_predictions(test, pp, "transfer_to_" + g, target, model)
                mse = donor_mse(test, pp, target)
                expect = summary["group_transfer"][target]["test_" + g]["models"][model]
                assert math.isclose(
                    math.sqrt(math.fsum(mse.values()) / len(mse)),
                    expect["animal_balanced_RMSE_MPa"],
                    rel_tol=1e-10,
                )
        lookup = {(r["sample_index"], r["roi"]): r for r in rows}
        interior = [r for r in rows if r["roi"] in (2, 3)]
        for shift in (-1, 0, 1):
            data = []
            for r in interior:
                z = dict(r)
                q = lookup[(r["sample_index"], r["roi"] + shift)]
                z["t2"] = q["t2"]
                z["cw100"] = q["cw100"]
                data.append(z)
            for model in ("region_group", "region_group_t2", "region_group_cw100"):
                pp = faster_loo(data, model, target)
                check_predictions(
                    data,
                    pp,
                    "interior_leave_pony_out",
                    target,
                    model,
                    f"ROI_shift_{shift:+d}",
                )
                mm = donor_mse(data, pp, target)
                ex = summary["spatial_specificity"][target][str(shift)]["models"][model]
                assert math.isclose(
                    math.sqrt(math.fsum(mm.values()) / len(mm)),
                    ex["animal_balanced_RMSE_MPa"],
                    rel_tol=1e-10,
                )
    assert checks == len(stored) and maxdifference < 1e-10
    result["prediction_checks"] = {
        "predictions": checks,
        "max_abs_difference_MPa": maxdifference,
        "animal_exclusion": "PASS",
        "negative_prediction_counts": "PASS",
    }
    # Use recorded fixed-seed design, but recompute each bootstrap mean/quantile.
    with gzip.open(root / "results/bootstrap_indices.json.gz", "rt") as f:
        boot = json.load(f)
    bootstrap_checks = 0
    ci_difference = 0.0
    for target in ("Eeq", "Edyn"):
        for baseline in ("region_group", "region_group_t2"):
            a = summary["leave_pony_out"][target][baseline]["animal_MSE_MPa2"]
            b = summary["leave_pony_out"][target]["region_group_cw100"][
                "animal_MSE_MPa2"
            ]
            delta = [a[x] - b[x] for x in boot["animals"]]
            means = [
                math.fsum(delta[i] for i in row) / len(row) for row in boot["indices"]
            ]
            ci = [quantile(means, p) for p in (0.025, 0.975)]
            expected = summary["comparisons"][target]["cw100_vs_" + baseline][
                "conditional_animal_bootstrap_95pct_MSE_difference_MPa2"
            ]
            ci_difference = max(
                ci_difference, max(abs(a - b) for a, b in zip(ci, expected))
            )
            bootstrap_checks += len(means)
    assert ci_difference < 1e-12
    result["bootstrap_checks"] = {
        "resampled_means": bootstrap_checks,
        "max_abs_CI_difference_MPa2": ci_difference,
        "design": "Recorded PCG64 assignments; scalar statistics independently calculated",
    }
    # Every null assignment and gain is checked with the independent solver.
    with gzip.open(root / "results/animal_bundle_null.json.gz", "rt") as f:
        null = json.load(f)
    groups = {
        a: next(r["group"] for r in rows if r["animal_id"] == a)
        for a in null["animals"]
    }
    lookup = {(r["animal_id"], r["side"], r["roi"]): r for r in rows}
    maxnull = 0.0
    gains = []
    bm = donor_mse(rows, faster_loo(rows, "region_group", "Eeq"), "Eeq")
    base = math.fsum(bm.values()) / len(bm)
    for assignment, expected in zip(null["assignments"], null["gains_MPa2"]):
        assert sorted(assignment) == list(range(10))
        mapping = {a: null["animals"][j] for a, j in zip(null["animals"], assignment)}
        assert all(groups[a] == groups[b] for a, b in mapping.items())
        changed = []
        for r in rows:
            z = dict(r)
            q = lookup[(mapping[r["animal_id"]], r["side"], r["roi"])]
            z["t2"] = q["t2"]
            z["cw100"] = q["cw100"]
            changed.append(z)
        mm = donor_mse(changed, faster_loo(changed, "region_group_cw100", "Eeq"), "Eeq")
        gain = base - math.fsum(mm.values()) / len(mm)
        gains.append(gain)
        maxnull = max(maxnull, abs(gain - expected))
    observed = summary["animal_bundle_null"]["observed_MSE_gain_MPa2"]
    tail = sum(x >= observed - 1e-14 for x in gains)
    assert (
        maxnull < 1e-10 and tail == summary["animal_bundle_null"]["at_least_observed"]
    )
    result["bundle_null_checks"] = {
        "assignments": len(gains),
        "tail_assignments": tail,
        "max_abs_gain_difference_MPa2": maxnull,
    }
    name = "audit_receipt.json" if source else "portable_audit_receipt.json"
    (root / "results" / name).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--source-mat", type=Path)
    a = p.parse_args()
    audit(a.root, a.source_mat)
