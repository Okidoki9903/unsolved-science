"""Reproduce the numerical rotation-curve panel for UGCA 442 (Lelli+2016 Fig. 5).

Only public HTTPS GETs, hash checks, arithmetic, and local plot/report writes.
No fitting, significance test, or claim to resolve the galaxy rotation problem.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
import os
import pathlib
import platform
import sys
import urllib.request
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
DATASETS = {
    "Rotmod_LTG.zip": (
        "https://astroweb.case.edu/SPARC/Rotmod_LTG.zip",
        "0a80cc90714828cc28b7dd57923576714d209f2490328c087c4a4ad607faf588",
    ),
    "SPARC_Lelli2016c.mrt": (
        "https://astroweb.case.edu/SPARC/SPARC_Lelli2016c.mrt",
        "5aa0501f6b0d881fa579030e315e7b5b6ef561a5bd3a07472f9929c7e5728243",
    ),
}
FIELDS = ["radius_kpc", "vobs_kms", "err_vobs_kms", "vgas_kms", "vdisk_ml1_kms", "vbulge_ml1_kms"]


def source_bytes(name: str, cache: pathlib.Path, offline: bool) -> bytes:
    url, expected = DATASETS[name]
    file = cache / name
    if file.exists():
        data = file.read_bytes()
    elif offline:
        raise ValueError("Missing cached source: " + str(file))
    else:
        request = urllib.request.Request(url, headers={"User-Agent": "UGCA442-reproduction/1.0"})
        with urllib.request.urlopen(request, timeout=30) as response:
            data = response.read(10_000_001)
        if len(data) > 10_000_000:
            raise ValueError("Source exceeds 10 MB download limit")
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {name}: expected {expected}, received {actual}")
    cache.mkdir(parents=True, exist_ok=True)
    if not file.exists():
        file.write_bytes(data)
    return data


def vbar(row: dict[str, float]) -> float:
    # Lelli+2016 Eq. (2): signed squares retain outward gas-force contributions.
    square = (row["vgas_kms"] * abs(row["vgas_kms"])
              + 0.5 * row["vdisk_ml1_kms"] * abs(row["vdisk_ml1_kms"])
              + 0.7 * row["vbulge_ml1_kms"] * abs(row["vbulge_ml1_kms"]))
    if square < 0:
        raise ValueError("Net outward baryonic force: no real circular-speed baseline")
    return math.sqrt(square)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=pathlib.Path, default=HERE / ".cache")
    parser.add_argument("--output", type=pathlib.Path, default=HERE / "output")
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if platform.python_version() != "3.9.13":
        raise ValueError("Pinned runtime is CPython 3.9.13; found " + platform.python_version())

    # Do not write a matplotlib cache in the user's home directory.
    os.environ["MPLCONFIGDIR"] = str(args.cache.resolve() / "matplotlib")
    import matplotlib
    matplotlib.use("Agg")
    matplotlib.rcParams["svg.hashsalt"] = "ugca442-baseline-v1"
    import matplotlib.pyplot as plt
    if matplotlib.__version__ != "3.9.4":
        raise ValueError("Pinned matplotlib version is 3.9.4")

    archive = source_bytes("Rotmod_LTG.zip", args.cache, args.offline)
    table1 = source_bytes("SPARC_Lelli2016c.mrt", args.cache, args.offline).decode("utf-8")
    # Read one named archive member in memory; never extract an archive to disk.
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        raw = zipped.read("UGCA442_rotmod.dat").decode("utf-8")
    rows = []
    for line in raw.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        values = [float(x) for x in line.split()]
        if len(values) != 8 or not all(math.isfinite(x) for x in values):
            raise ValueError("Malformed/non-finite SPARC row")
        rows.append(dict(zip(FIELDS, values[:6])))
    if len(rows) != 8 or any(r["err_vobs_kms"] <= 0 for r in rows):
        raise ValueError("Expected eight rows with positive observed-velocity errors")
    if any(a["radius_kpc"] >= b["radius_kpc"] for a, b in zip(rows, rows[1:])):
        raise ValueError("Radius must increase strictly")
    if not raw.startswith("# Distance = 4.35 Mpc"):
        raise ValueError("Unexpected adopted distance")
    galaxy_lines = [line for line in table1.splitlines() if line.split() and line.split()[0] == "UGCA442"]
    if len(galaxy_lines) != 1:
        raise ValueError("Expected exactly one UGCA442 galaxy row")
    galaxy = galaxy_lines[0].split()
    # Table 1 column definitions: name,T,D,eD,fD,i,ei,...,Vf,eVf,Q,Ref.
    metadata = {"distance_mpc": float(galaxy[2]), "distance_error_mpc": float(galaxy[3]),
                "inclination_deg": float(galaxy[5]), "inclination_error_deg": float(galaxy[6]),
                "quality_flag": int(galaxy[-2]), "original_rotation_curve_reference": galaxy[-1]}
    expected_metadata = {"distance_mpc": 4.35, "distance_error_mpc": 0.22,
                         "inclination_deg": 64.0, "inclination_error_deg": 7.0,
                         "quality_flag": 1, "original_rotation_curve_reference": "Co00"}
    if metadata != expected_metadata:
        raise ValueError("Adopted SPARC metadata differs from pinned reference")

    # Independent paper transcription, recorded before the first numerical run.
    reference = json.loads((HERE / "table2-reference.json").read_text(encoding="utf-8"))
    ref_rows = [dict(zip(FIELDS, row)) for row in reference["rows"]]
    if len(rows) != len(ref_rows):
        raise ValueError("Source row count mismatch")
    maxima = {field: max(abs(a[field] - b[field]) for a, b in zip(rows, ref_rows)) for field in FIELDS}
    comparisons = []
    for field, delta in maxima.items():
        tolerance = 0.0051 if field == "radius_kpc" else 0.051
        comparisons.append({"metric": field, "max_absolute_difference": delta,
                            "tolerance": tolerance, "pass": delta <= tolerance})
    bar_delta = max(abs(vbar(a) - vbar(b)) for a, b in zip(rows, ref_rows))
    comparisons.append({"metric": "vbar_from_rounded_table2_kms", "max_absolute_difference": bar_delta,
                        "tolerance": 0.1, "pass": bar_delta <= 0.1})
    for row in rows:
        row["vbar_kms"] = vbar(row)
        row["residual_kms"] = row["vobs_kms"] - row["vbar_kms"]
        row["vbar_over_vobs"] = row["vbar_kms"] / row["vobs_kms"]
    results = {
        "scope": "Numerical reproduction of UGCA442 rotation-curve baseline in Lelli+2016 Fig.5 lower-right; not a solution or novel result",
        "source_comparison": "Machine-readable SPARC data versus printed Table2 (p6), plus Eq2 with Fig5 mass-to-light ratios; no pixel-level comparison",
        "source_checks_pass": all(c["pass"] for c in comparisons),
        "n_points": len(rows), "parameters": {"disk_mass_to_light": 0.5, "bulge_mass_to_light": 0.7},
        "metadata": metadata, "comparisons": comparisons,
        "max_vbar_kms": max(row["vbar_kms"] for row in rows),
        "r_at_sampled_max_vbar_kpc": max(rows, key=lambda r: r["vbar_kms"])["radius_kpc"],
        "outermost_vbar_kms": rows[-1]["vbar_kms"],
        "outermost_vobs_kms": rows[-1]["vobs_kms"],
        "outermost_residual_kms": rows[-1]["residual_kms"],
        "outermost_vbar_over_vobs": rows[-1]["vbar_over_vobs"],
        "environment": {"python": platform.python_version(), "matplotlib": matplotlib.__version__},
        "source_sha256": {name: values[1] for name, values in DATASETS.items()},
        "limitations": ["Published measurement uncertainties are not numerical replication tolerances.",
                        "Distance, inclination, stellar M/L, and correlated errors are fixed, not fit or marginalized.",
                        "Tabulated Vgas already includes helium; it is not multiplied by 1.33 again.",
                        "No dark halo or modified-gravity fit, model selection, or significance claim.",
                        "Observed curve and baryonic model are reused public reductions, not an independent reduction of telescope observations."]
    }
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "results.json").write_bytes((json.dumps(results, indent=2, allow_nan=False) + "\n").encode("utf-8"))
    with (args.output / "curve.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    x = [r["radius_kpc"] for r in rows]
    fig, ax = plt.subplots(figsize=(7.5, 5.4))
    fig.subplots_adjust(left=0.11, right=0.98, top=0.91, bottom=0.21)
    ax.errorbar(x, [r["vobs_kms"] for r in rows], yerr=[r["err_vobs_kms"] for r in rows],
                fmt="o", color="black", capsize=3, label="Observed (SPARC)", zorder=4)
    ax.plot(x, [r["vgas_kms"] for r in rows], color="#299447", linestyle=":", linewidth=2, label="Gas (helium included)")
    ax.plot(x, [math.sqrt(0.5) * r["vdisk_ml1_kms"] for r in rows], color="#b24a3a", linestyle="--", linewidth=2, label="Stellar disk (M/L = 0.5)")
    ax.plot(x, [r["vbar_kms"] for r in rows], color="#2666a5", linewidth=2.2, label="Total baryons (Eq. 2)")
    ax.set(xlim=(0, 7), ylim=(0, 70), xlabel="Radius [kpc]", ylabel="Circular speed [km/s]",
           title="UGCA 442: published rotation-curve baseline")
    ax.grid(alpha=0.2)
    ax.legend(loc="upper left", frameon=False, fontsize=9)
    fig.text(0.5, 0.035, "Lelli, McGaugh & Schombert (2016), Fig. 5 lower-right / Table 2\nNumerical reconstruction at 8 published radii; fixed SPARC distance and inclination", ha="center", fontsize=8)
    fig.savefig(args.output / "ugca442-baseline.png", dpi=180, bbox_inches="tight")
    fig.savefig(args.output / "ugca442-baseline.svg", bbox_inches="tight", metadata={"Date": None})
    # Keep the generated text identical to Git's LF-normalized public blob.
    svg_path = args.output / "ugca442-baseline.svg"
    svg_path.write_bytes(svg_path.read_bytes().replace(b"\r\n", b"\n"))
    plt.close(fig)
    print(json.dumps(results, indent=2, allow_nan=False))
    return 0 if results["source_checks_pass"] else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, KeyError, zipfile.BadZipFile) as error:
        print("FAIL: " + str(error), file=sys.stderr)
        raise SystemExit(1)
