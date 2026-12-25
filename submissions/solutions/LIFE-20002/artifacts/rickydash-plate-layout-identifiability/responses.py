"""Measurement comparisons identifiable under additive letter and numbered-position effects."""

from itertools import combinations, product
import math
import numpy as np

from design import composition

MASSES = (3.75, 7.5, 15.0, 30.0)


def quantification(genes, matrix, metadata):
    use = np.array([g.startswith("ENSG") for g in genes])
    sp = np.array([g.startswith("ERCC") for g in genes])
    assert np.all(use | sp) and not np.any(use & sp)
    signal = matrix[:, use].sum(1).astype(float)
    spikes = matrix[:, sp].sum(1).astype(float)
    assert np.all(signal > 0) and np.all(spikes > 0)
    data = {}
    for r, n, e in zip(metadata, signal, spikes):
        data[(r["p_column"], int(r["p_row"]))] = dict(
            mass=float(r["mRNA_amount"]),
            mix=r["mix"],
            group=composition(r),
            endogenous=n,
            ERCC=e,
            log_endogenous=math.log2(n),
            log_ERCC=math.log2(e),
        )
    medians = []
    for mass in MASSES:
        z = [v for v in data.values() if mass == v["mass"]]
        medians.append(
            dict(
                input_pg=mass,
                wells=len(z),
                endogenous_median=float(np.median([v["endogenous"] for v in z])),
                ERCC_median=float(np.median([v["ERCC"] for v in z])),
            )
        )
    return data, medians


def fitted_position_profile(data, outcome):
    keys = sorted(data)
    letters = sorted({l for l, j in keys})
    numbers = sorted({j for l, j in keys})
    X = np.array(
        [
            [1]
            + [int(l == k) for k in letters[1:]]
            + [int(j == k) for k in numbers[1:]]
            for l, j in keys
        ]
    )
    y = np.array([data[k][outcome] for k in keys])
    b, _, rank, _ = np.linalg.lstsq(X, y, rcond=None)
    assert rank == len(b) == 39
    mean = np.r_[0.0, b[len(letters) :]]
    amounts = np.array(
        [next(v["mass"] for (l, j), v in data.items() if j == n) for n in numbers]
    )
    z = np.log2(amounts / MASSES[0])
    boundary = np.diff(z) > 0
    diff = np.diff(mean)
    fixed = diff[~boundary]
    jump = diff[boundary]
    assert np.allclose(np.diff(z)[boundary], 1)
    within = float(max(abs(fixed)))
    minimal = max(within, float(np.ptp(jump) / 2))
    any_zero = max(within, float(max(abs(jump))))
    interval = lambda B: [float(max(jump) - B), float(min(jump) + B)]
    return dict(
        position_log2_profile_relative_to_1=mean.tolist(),
        boundary_steps_log2=jump.tolist(),
        largest_absolute_within_dose_adjacent_step=within,
        minimum_drift_for_any_common_doubling_effect=minimal,
        minimum_drift_allowing_zero_effect=any_zero,
        sharp_doubling_effect_interval_at_minimal_drift=interval(minimal),
        sensitivity_at_1_25_times_minimal=interval(1.25 * minimal),
        sensitivity_at_1_5_times_minimal=interval(1.5 * minimal),
    )


def paired_rectangles(entire, planned):
    common = set.intersection(*(set(t) for t in entire.values()))
    rows = [
        (
            r["p_column"],
            int(r["p_row"]),
            composition(r),
            r["mix"],
            float(r["mRNA_amount"]),
        )
        for r in planned
    ]
    groups = sorted({v[2] for v in rows})
    group_letters = {g: sorted({l for l, j, h, p, m in rows if h == g}) for g in groups}
    design_masses = {m: sorted({j for l, j, h, p, d in rows if m == d}) for m in MASSES}
    contrasts = [
        (x, y, group_letters[x], group_letters[y]) for x, y in combinations(groups, 2)
    ]
    # Distinct preparations with the same nominal thirds provide a separate technical comparison.
    contrasts.append(("equal prep 1", "equal prep 2", ["A", "B"], ["C", "D"]))
    report = []
    for left, right, left_letters, right_letters in contrasts:
        for low, high in combinations(MASSES, 2):
            rectangles = []
            for a, b, j, k in product(
                left_letters, right_letters, design_masses[low], design_masses[high]
            ):
                corners = ((a, k), (a, j), (b, k), (b, j))
                if all(c in common for c in corners):
                    rectangles.append(corners)
            if not rectangles:
                report.append(
                    dict(
                        group1=left,
                        group2=right,
                        low_pg=low,
                        high_pg=high,
                        rectangles=0,
                        distinct_wells=0,
                        letter_pairs=0,
                        protocol="both",
                        mean_log2_contrast="",
                        fold_ratio="",
                        delete_one_well_min_fold="",
                        delete_one_well_max_fold="",
                        essential_wells="",
                    )
                )
                continue
            wells = sorted(set(c for rect in rectangles for c in rect))
            for protocol, plate in entire.items():
                values = np.array(
                    [
                        plate[a]["log_endogenous"]
                        - plate[b]["log_endogenous"]
                        - plate[c]["log_endogenous"]
                        + plate[d]["log_endogenous"]
                        for a, b, c, d in rectangles
                    ]
                )
                modified = []
                critical = 0
                for well in wells:
                    keep = np.array([well not in t for t in rectangles])
                    if any(keep):
                        modified.append(float(values[keep].mean()))
                    else:
                        critical += 1
                estimate = float(values.mean())
                report.append(
                    dict(
                        group1=left,
                        group2=right,
                        low_pg=low,
                        high_pg=high,
                        rectangles=len(rectangles),
                        distinct_wells=len(wells),
                        letter_pairs=len({(a[0], c[0]) for a, b, c, d in rectangles}),
                        protocol=protocol,
                        mean_log2_contrast=estimate,
                        fold_ratio=2**estimate,
                        delete_one_well_min_fold=2 ** min(modified) if modified else "",
                        delete_one_well_max_fold=2 ** max(modified) if modified else "",
                        essential_wells=critical,
                    )
                )
    return report
