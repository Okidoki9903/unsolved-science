"""Audit all fly pairings directly, including all off-diagonal comparisons."""

import argparse
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path

import numpy as np
import pandas as pd


EXPECTED = {
    "all_wings.tsv": "07dcac96465057e6b8f613a3c0292e5e12ce79937c102de3c03b3d3279733172",
    "pnas.2211210120.sd11.csv": "121dd61ef6de21140540429c3b7c683ba902ddee2f3b89b88a135c3f84e26298",
}


def close(actual, target, tol=1e-10):
    assert abs(actual - target) < tol, (actual, target)


def direct(array):
    n = array.shape[0]
    la, ra, lb, rb = array.transpose(1, 0, 2)
    # Subtract the mean side difference from every comparison, as specified.
    d1 = (la - ra).mean(axis=0)
    d2 = (lb - rb).mean(axis=0)
    same = math.fsum(np.einsum("ij,ij->i", la - ra - d1, lb - rb - d2)) / n
    grouped = []
    for i in range(n):
        idx = np.arange(n) != i
        grouped.append(
            math.fsum(np.einsum("ij,ij->i", la[i] - ra[idx] - d1, lb[i] - rb[idx] - d2))
        )
    other = math.fsum(grouped) / (n * (n - 1))
    return [same, other]


def validate_sets(panels, ref):
    checks = {}
    for variant, groups in panels.items():
        d = ref[variant]
        ss = []
        oo = []
        nobs = 0
        pairs = 0
        assert set(groups) == set(d["groups"])
        for name, group in groups.items():
            tgt = d["groups"][name]
            assert len(group) == tgt["flies"]
            same, other = direct(group)
            close(same, tgt["repeatable_paired_difference_variance"])
            close(other, tgt["unrelated_difference_variance"])
            close(100 * (1 - same / other), tgt["percent_reduction"], 1e-8)
            # Under a swap, (i,j) maps to (j,i); this also checks averaging of ordered pairs.
            reverse = direct(group[:, [1, 0, 3, 2], :])
            close(reverse[0], same)
            close(reverse[1], other)
            ss.append(same)
            oo.append(other)
            nobs += len(group)
            pairs += len(group) * (len(group) - 1)
        close(
            100 * (1 - math.fsum(ss) / math.fsum(oo)),
            d["equal_group_weight"]["percent_reduction"],
            1e-8,
        )
        checks[variant] = dict(
            group_count=len(groups),
            flies=nobs,
            distinct_ordered_fly_pairs=pairs,
            side_relabel_invariance=True,
        )
    return checks


def load_giga(file):
    df = pd.read_csv(file, sep="\t", dtype={"ID": str, "Scale": str})
    df["who"] = list(zip(df.genotype, df.sex, df.ID))
    df["channel"] = df.microscope + "/" + df.magnification
    df["setting"] = df.dimensions + "/" + df.Scale
    df["logsize"] = np.log(df.CentroidSize)
    channels = ["lei/2X", "lei/4X", "oly/2X", "oly/4X"]
    canonical = {
        k: sub.setting.value_counts().idxmax() for k, sub in df.groupby("channel")
    }
    df["canonical"] = df.apply(lambda x: x.setting == canonical[x.channel], axis=1)
    coords = [a + str(i) for i in range(1, 49) for a in ("X", "Y")]
    by_group = {}
    by_follow = {}

    def build(label, needed, arms, columns, mode=None):
        sub = df[df.channel.isin(needed)]
        counts = (
            sub.groupby(["who", "side", "channel"])
            .size()
            .unstack(["side", "channel"], fill_value=0)
        )
        ids = set(counts.index[counts.eq(1).all(axis=1)])
        if mode == "canonical":
            ids &= set(sub.groupby("who").canonical.all().loc[lambda v: v].index)
        if mode == "same_setting":
            oo = sub.groupby(["who", "channel"]).setting.nunique().groupby("who").max()
            ids &= set(oo.index[oo.eq(1)])
        sub = sub[sub.who.isin(ids)]
        groups = {}
        for key, frame in sub.groupby(["genotype", "sex"]):
            independently = []
            for arm in arms:
                mask = frame.channel.isin(arm)
                for side in ("L", "R"):
                    avg = (
                        frame[mask & frame.side.eq(side)]
                        .groupby("who", sort=True)[columns]
                        .mean()
                    )
                    independently.append(avg)
            assert all(x.index.equals(independently[0].index) for x in independently)
            groups["/".join(key)] = np.stack(
                [x.to_numpy() for x in independently], axis=1
            )
        (by_follow if mode else by_group)[label] = groups

    low = channels[::2]
    high = channels[1::2]
    device = [channels[:2], channels[2:]]
    build("size_both_magnifications", channels, device, ["logsize"])
    build("size_2x", channels, [[low[0]], [low[1]]], ["logsize"])
    build("size_4x", channels, [[high[0]], [high[1]]], ["logsize"])
    build("size_across_magnifications", channels, [low, high], ["logsize"])
    build("size_2x_available", low, [[low[0]], [low[1]]], ["logsize"])
    build("shape_48_points", channels, device, coords)
    for q, cols in [("size", ["logsize"]), ("shape", coords)]:
        for lab, mode in [
            ("canonical_settings", "canonical"),
            ("same_settings_on_both_sides", "same_setting"),
        ]:
            build(q + "_" + lab, channels, device, cols, mode)
    return by_group, by_follow


def external(file):
    d = pd.read_csv(
        file,
        sep=";",
        skiprows=2,
        encoding="utf-8-sig",
        dtype=str,
        keep_default_na=False,
    )
    d = d[
        d.measurement.isin(["1", "2"]) & d.side.isin(["1", "2"]) & d.individual.ne("")
    ].copy()
    coords = (
        d[[f"{a}{i}" for i in range(1, 12) for a in "xy"]]
        .to_numpy(float)
        .reshape(-1, 11, 2)
    )
    centroid = np.sqrt(
        np.sum((coords - coords.mean(axis=1, keepdims=True)) ** 2, axis=(1, 2))
    )
    mm = d["centroid size (in mm)"].astype(float).to_numpy()
    d["millimetres_per_coordinate_unit"] = np.round(mm / centroid, 9)
    assert (
        np.max(np.abs(centroid * d.millimetres_per_coordinate_unit.to_numpy() / mm - 1))
        < 7e-7
    )
    d["logsize"] = np.log(mm)
    groups = {}
    audit = {}
    for taxon, frame in d.groupby("taxon"):
        table = frame.pivot(
            index="individual", columns=["measurement", "side"], values="logsize"
        ).sort_index(axis=1)
        assert (
            list(table.columns) == [(m, s) for m in "12" for s in "12"]
            and not table.isna().any().any()
        )
        g = table.to_numpy()[:, :, None]
        groups[taxon] = g
        scales = frame.groupby("individual").millimetres_per_coordinate_unit.nunique()
        clean = table.index.isin(scales.index[scales.eq(1)])
        simple = direct(g[clean])
        audit[taxon] = dict(
            landmark_reconstructed_records=len(frame),
            different_size_values_on_second_digitization=int(
                np.sum(np.abs(g[:, 0] - g[:, 2]) > 0)
                + np.sum(np.abs(g[:, 1] - g[:, 3]) > 0)
            ),
            within_fly_single_coordinate_scale_count=int(sum(clean)),
            size_reduction_same_scale_only=100 * (1 - simple[0] / simple[1]),
        )
    return groups, audit


def main(cache, out):
    for name, sha in EXPECTED.items():
        assert sha256((cache / name).read_bytes()).hexdigest() == sha
    ref = json.loads((out / "results.json").read_text())
    d, follow = load_giga(cache / "all_wings.tsv")
    groups, scale = external(cache / "pnas.2211210120.sd11.csv")
    report = dict(
        original_checksums=EXPECTED,
        primary_and_sensitivity_checks=validate_sets(d, ref["drosophila"]),
        image_settings_checks=validate_sets(follow, ref["posthoc_settings"]),
        separate_sepsis_study_checks=validate_sets(
            {"size": groups}, {"size": ref["sepsis_size"]}
        ),
        independent_landmark_size_and_scale_check=scale,
    )
    (out / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    main(args.cache, args.out)
