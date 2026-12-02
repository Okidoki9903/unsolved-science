"""Independent bounded numeric checks; does not import the analysis scripts."""

import argparse, csv, hashlib, json, math, statistics, zipfile
from pathlib import Path
import xml.etree.ElementTree as E

import numpy as np
from PIL import Image

N = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}


def read_csv(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def read_xlsx_raw(path):
    tracks = {}
    with zipfile.ZipFile(path) as z:
        # The first worksheet is Description; source structures occupy sheets2–9.
        for structure in range(1, 9):
            root = E.fromstring(z.read(f"xl/worksheets/sheet{structure + 1}.xml"))
            points = []
            for row in root.findall(".//s:row", N):
                cells = {}
                for cell in row.findall("s:c", N):
                    col = "".join(x for x in cell.attrib["r"] if x.isalpha())
                    value = cell.find("s:v", N)
                    if (
                        cell.attrib.get("t") not in ["s", "inlineStr", "str"]
                        and value is not None
                    ):
                        cells[col] = float(value.text)
                if all(k in cells for k in ["B", "C", "D", "E"]):
                    points.append(
                        {
                            "excel_row": int(row.attrib["r"]),
                            "time_s": cells["B"],
                            "Sec7": cells["C"],
                            "Vrg4": cells["D"],
                            "Ypt6": cells["E"],
                        }
                    )
            tracks[structure] = points
    return tracks


def independent_cross(t, v, h, rising, peak):
    found = []
    for j in range(1, len(t) - 1):
        before = v[max(0, j - 2) : j]
        after = v[j : j + 2]
        if rising:
            qualifies = j <= peak and max(before) < h and min(after) >= h
        else:
            qualifies = j > peak and min(before) >= h and max(after) < h
        if qualifies:
            found.append(
                t[j - 1] + (h - v[j - 1]) * (t[j] - t[j - 1]) / (v[j] - v[j - 1])
            )
    return (found[0] if rising else found[-1]) if found else None


def verify(package, image_dir):
    sources = json.loads((package / "sources.json").read_text())["sources"]
    data = package / "data"
    results = package / "results"
    receipt = {"raw_source_checks": {}, "independent_xlsx_parser": "PASS"}
    for row in sources:
        path = data / row["file"]
        if path.exists():
            assert hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"]
            receipt["raw_source_checks"][row["file"]] = "PASS"
    tracks = read_xlsx_raw(data / "vrg4_ypt6_sec7.xlsx")
    tidy = read_csv(results / "traces/raw_trajectories.csv")
    expected = [{"structure": s, **row} for s, rows in tracks.items() for row in rows]
    assert len(expected) == len(tidy) == 601
    for a, b in zip(expected, tidy):
        for key in a:
            assert float(a[key]) == float(b[key]), (a, b, key)
    receipt["raw_trajectory_rows_checked"] = len(tidy)
    scored = read_csv(results / "traces/transition_scores.csv")
    assert len(scored) == 48
    for row in scored:
        structure = int(row["structure"])
        points = tracks[structure]
        t = [p["time_s"] for p in points]
        h = float(row["threshold"])
        events = {}
        normalized = {}
        for channel in ["Sec7", "Vrg4", "Ypt6"]:
            v = [p[channel] for p in points]
            if row["smoothing"] == "median3":
                v = [
                    statistics.median(
                        [v[max(0, i - 1)], v[i], v[min(len(v) - 1, i + 1)]]
                    )
                    for i in range(len(v))
                ]
            scale = sum(sorted(v)[-3:]) / 3
            v = [x / scale for x in v]
            normalized[channel] = v
            peak = v.index(max(v))
            assert float(row[f"{channel}_peak_s"]) == t[peak]
            events[channel] = (
                independent_cross(t, v, h, True, peak),
                independent_cross(t, v, h, False, peak),
            )
            for label, event in zip(["arrival", "departure"], events[channel]):
                recorded = row[f"{channel}_{label}_s"]
                assert (recorded == "") == (event is None)
                if event is not None:
                    assert abs(float(recorded) - event) < 1e-10
        early = [
            i
            for i in range(len(t) - 1)
            if all(
                normalized["Vrg4"][j] >= h and normalized["Sec7"][j] < h
                for j in [i, i + 1]
            )
        ]
        late = [
            i
            for i in range(len(t) - 1)
            if all(
                normalized["Vrg4"][j] < h and normalized["Sec7"][j] >= h
                for j in [i, i + 1]
            )
        ]
        va, vd = events["Vrg4"]
        sa, sd = events["Sec7"]
        complete = bool(
            all(x is not None for x in [va, vd, sa, sd])
            and early
            and late
            and early[0] < late[-1]
            and sa > va
        )
        assert (row["completed_marker_transition"] == "True") == complete
    receipt["independent_transition_rule_rows_checked"] = 48
    primary = [
        r for r in scored if r["threshold"] == "0.25" and r["smoothing"] == "none"
    ]
    lags = [float(r["peak_lag_Sec7_minus_Vrg4_s"]) for r in primary]
    assert all(x > 0 for x in lags) and statistics.median(lags) == 70
    receipt["primary_peak_lags_s"] = lags
    receipt["primary_completion_count"] = sum(
        r["completed_marker_transition"] == "True" for r in primary
    )
    # A second two-point axis calibration checks the figure digitization scale.
    cargo = json.loads((results / "context/published_cargo_endpoint.json").read_text())
    mean = (2033 - 1751) * 2 / (2033 - 1683.5)
    sem = (1789 - 1713.5) / (2033 - 1683.5)
    assert abs(mean - cargo["mean_relative_Axl2_signal"]) < 0.005
    assert abs(sem - cargo["reported_SEM_reconstructed"]) < 0.005
    assert abs(cargo["mean_relative_Axl2_signal"] - 1.62) < 0.02
    assert abs(cargo["reported_SEM_reconstructed"] - 0.22) < 0.02
    receipt["cargo_endpoint_manual_and_alternate_axis_check"] = "PASS"
    table = read_csv(data / "losev2006_tableS2.csv")
    check = [
        (1, 4.6, 15, 23, 12),
        (2, 7.8, 26, 39, 17),
        (3, 9.9, 33, 50, 30),
        (4, 8.0, 26, 40, 21),
    ]
    for a, b in zip(table, check):
        assert (
            tuple(
                float(a[k])
                for k in [
                    "cell",
                    "mean_early_cisternae",
                    "expected_low",
                    "expected_high",
                    "observed_transitions",
                ]
            )
            == b
        )
    receipt["published_four_cell_table_visual_transcription"] = "PASS"
    if image_dir:
        import tifffile

        receipt["independent_image_pixel_checks"] = {}
        for structure in [1, 2]:
            name = f"vrg4_ypt6_sec7_structure{structure}.tif"
            pin = next(r for r in sources if r["file"] == name)
            path = image_dir / name
            assert (
                path.stat().st_size == pin["bytes"]
                and hashlib.sha256(path.read_bytes()).hexdigest() == pin["sha256"]
            )
            x = tifffile.imread(path)
            assert x.shape[1:] == (4, 470, 461)
            assert np.all(x[:, :, 230:240] == 0)
            times = tracks[structure]
            assert len(times) == len(x)
            correlations = {}
            # Independently sum each selected pixel plane, including zero spacer.
            for c, label in enumerate(["Sec7", "Vrg4", "Ypt6"]):
                sums = np.array(
                    [float(np.sum(frame[c, 240:, :], dtype=np.uint64)) for frame in x]
                )
                target = np.array([r[label] for r in times])
                centered = sums - sums.mean()
                tc = target - target.mean()
                correlation = float(
                    np.dot(centered, tc)
                    / math.sqrt(np.dot(centered, centered) * np.dot(tc, tc))
                )
                assert correlation > 0.9999
                correlations[label] = correlation
            receipt["independent_image_pixel_checks"][str(structure)] = correlations
    else:
        receipt["optional_image_pixel_checks"] = (
            "NOT RUN; pass --image-dir with the two TIFFs"
        )
    receipt["status"] = "PASS"
    (package / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--image-dir", type=Path)
    a = p.parse_args()
    verify(a.package, a.image_dir)
