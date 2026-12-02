import argparse
import csv
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import openpyxl
from scipy.ndimage import median_filter


def load_tracks(path):
    book = openpyxl.load_workbook(path, read_only=True, data_only=True)
    result = []
    for i in range(1, 9):
        sheet = book[f"Structure {i}"]
        rows = list(sheet.values)
        start = next(
            k
            for k, r in enumerate(rows)
            if r[:5] == ("Frame", "Time", "Sec7", "Vrg4", "Ypt6")
        )
        points = []
        for excel_row, row in enumerate(rows[start + 1 :], start + 2):
            if isinstance(row[1], (int, float)):
                assert all(
                    isinstance(v, (int, float)) and np.isfinite(v) for v in row[1:5]
                )
                points.append((excel_row, *row[1:5]))
        a = np.array(points, dtype=float)
        assert np.all(np.diff(a[:, 1]) == 2)
        assert np.all(a[:, 2:] >= 0)
        result.append(
            {
                "structure": i,
                "excel_rows": a[:, 0].astype(int),
                "time": a[:, 1],
                "signals": {"Sec7": a[:, 2], "Vrg4": a[:, 3], "Ypt6": a[:, 4]},
            }
        )
    return result


def crossing(time, values, threshold, up, peak):
    candidates = []
    for i in range(1, len(values) - 1):
        before = values[max(0, i - 2) : i]
        after = values[i : i + 2]
        if up:
            okay = (
                i <= peak and np.all(before < threshold) and np.all(after >= threshold)
            )
        else:
            okay = (
                i > peak and np.all(before >= threshold) and np.all(after < threshold)
            )
        if okay:
            f = (threshold - values[i - 1]) / (values[i] - values[i - 1])
            candidates.append(
                (
                    float(time[i - 1] + f * (time[i] - time[i - 1])),
                    float(time[i - 1]),
                    float(time[i]),
                )
            )
    if not candidates:
        return None
    return candidates[0] if up else candidates[-1]


def score(track, threshold, smooth=False):
    t = track["time"]
    row = {
        "structure": track["structure"],
        "threshold": threshold,
        "smoothing": "median3" if smooth else "none",
        "points": len(t),
        "duration_s": float(t[-1] - t[0]),
    }
    normalized = {}
    events = {}
    for name, raw in track["signals"].items():
        vals = median_filter(raw, size=3, mode="nearest") if smooth else raw.copy()
        scale = np.sort(vals)[-3:].mean()
        assert scale > 0
        v = vals / scale
        normalized[name] = v
        peak = int(np.argmax(v))
        arrival, departure = (
            crossing(t, v, threshold, True, peak),
            crossing(t, v, threshold, False, peak),
        )
        events[name] = (arrival, departure)
        row[f"{name}_scale"] = float(scale)
        row[f"{name}_peak_s"] = float(t[peak])
        for label, event in [("arrival", arrival), ("departure", departure)]:
            for field, value in zip(
                ["s", "bracket_low_s", "bracket_high_s"], event or [None] * 3
            ):
                row[f"{name}_{label}_{field}"] = value
        row[f"{name}_positive_duration_s"] = (
            departure[0] - arrival[0] if arrival and departure else None
        )
    va, vd = events["Vrg4"]
    sa, sd = events["Sec7"]
    early = (normalized["Vrg4"] >= threshold) & (normalized["Sec7"] < threshold)
    late = (normalized["Vrg4"] < threshold) & (normalized["Sec7"] >= threshold)
    early_times = [t[i] for i in range(len(t) - 1) if early[i] and early[i + 1]]
    late_times = [t[i] for i in range(len(t) - 1) if late[i] and late[i + 1]]
    missing = [
        f"{n}_{direction}"
        for n in ["Vrg4", "Sec7"]
        for direction, value in zip(["arrival", "departure"], events[n])
        if value is None
    ]
    ordered_states = bool(
        early_times and late_times and min(early_times) < max(late_times)
    )
    row["completed_marker_transition"] = bool(
        not missing and ordered_states and sa[0] > va[0]
    )
    row["failure_reason"] = ",".join(missing) or (
        ""
        if row["completed_marker_transition"]
        else "no ordered sustained early/late states"
    )
    row["arrival_lag_Sec7_minus_Vrg4_s"] = sa[0] - va[0] if sa and va else None
    row["peak_lag_Sec7_minus_Vrg4_s"] = row["Sec7_peak_s"] - row["Vrg4_peak_s"]
    row["signed_overlap_s"] = vd[0] - sa[0] if vd and sa else None
    row["overlap_bracket_low_s"] = vd[1] - sa[2] if vd and sa else None
    row["overlap_bracket_high_s"] = vd[2] - sa[1] if vd and sa else None
    return row, normalized


def main():
    parser = argparse.ArgumentParser()
    package = Path(__file__).resolve().parents[1]
    parser.add_argument("--data-dir", type=Path, default=package / "data")
    parser.add_argument("--out-dir", type=Path, default=package / "results/traces")
    args = parser.parse_args()
    root, out = args.data_dir, args.out_dir
    out.mkdir(parents=True, exist_ok=True)
    tracks = load_tracks(root / "vrg4_ypt6_sec7.xlsx")
    rows = [
        score(track, threshold, smooth)[0]
        for threshold in [0.25, 0.15, 0.35]
        for smooth in [False, True]
        for track in tracks
    ]
    with (out / "transition_scores.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tidy = []
    for track in tracks:
        for j, t in enumerate(track["time"]):
            tidy.append(
                {
                    "structure": track["structure"],
                    "excel_row": int(track["excel_rows"][j]),
                    "time_s": t,
                    **{name: float(x[j]) for name, x in track["signals"].items()},
                }
            )
    with (out / "raw_trajectories.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(tidy[0]))
        w.writeheader()
        w.writerows(tidy)
    summary = []
    for threshold in [0.25, 0.15, 0.35]:
        for smoothing in ["none", "median3"]:
            group = [
                r
                for r in rows
                if r["threshold"] == threshold and r["smoothing"] == smoothing
            ]
            d = {
                "threshold": threshold,
                "smoothing": smoothing,
                "tracks": len(group),
                "completed": sum(r["completed_marker_transition"] for r in group),
            }
            for var in [
                "arrival_lag_Sec7_minus_Vrg4_s",
                "peak_lag_Sec7_minus_Vrg4_s",
                "signed_overlap_s",
                "Vrg4_positive_duration_s",
                "Sec7_positive_duration_s",
            ]:
                a = [r[var] for r in group if r[var] is not None]
                d[var] = (
                    {
                        "n": len(a),
                        "median": float(np.median(a)),
                        "range": [min(a), max(a)],
                    }
                    if a
                    else None
                )
            summary.append(d)
    (out / "summary.json").write_text(
        json.dumps({"total_raw_points": len(tidy), "conditions": summary}, indent=2)
        + "\n"
    )
    fig, axes = plt.subplots(4, 2, figsize=(11, 10))
    for track, ax in zip(tracks, axes.ravel()):
        row, vs = score(track, 0.25)
        for name, color in [
            ("Vrg4", "#159949"),
            ("Ypt6", "#6470b0"),
            ("Sec7", "#d2353d"),
        ]:
            ax.plot(track["time"], vs[name], label=name, color=color)
        ax.axhline(0.25, color="#888888", lw=0.8, ls=":")
        ax.set(
            title=f"Structure {track['structure']}",
            xlabel="Time in selected trace (s)",
            ylabel="Signal / top-three mean",
            ylim=(-0.05, 1.45),
        )
    axes[0, 0].legend(ncol=3, fontsize=8)
    fig.suptitle(
        "Resident Golgi marker transitions in eight archived selected cisternae"
    )
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    fig.savefig(out / "trajectories.png", dpi=160)
    plt.close(fig)
    print(
        json.dumps(
            {
                "total_raw_points": len(tidy),
                "primary": summary[0],
                "individual_primary": [
                    {
                        k: r[k]
                        for k in [
                            "structure",
                            "completed_marker_transition",
                            "arrival_lag_Sec7_minus_Vrg4_s",
                            "signed_overlap_s",
                            "failure_reason",
                        ]
                    }
                    for r in rows[:8]
                ],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
