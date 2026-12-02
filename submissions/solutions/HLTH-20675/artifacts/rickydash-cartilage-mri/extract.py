"""Extract only animal IDs, selected profiles, and independent mechanical data."""

import argparse, csv, hashlib, json, math, re
from pathlib import Path
import numpy as np
from scipy.io import loadmat


def normalized(v):
    return [
        float(x) if math.isfinite(float(x)) else None for x in np.asarray(v).reshape(-1)
    ]


def extract(source, root):
    assert (
        hashlib.sha256(source.read_bytes()).hexdigest()
        == "f3f7ef4cd1860df31af4388cb519d0bd8d5c11510eee5e4f9639f554a1d5168f"
    ), "Unexpected source MAT bytes"
    data = loadmat(source, simplify_cells=True)["all_data"]
    assert len(data) == 20
    rows = []
    ids = []
    schema = []
    for sample, x in enumerate(data, 1):
        m = re.search(r"Pony_(C\d+|\d+)_?([LR])_01$", x["name"])
        assert m
        animal, side = m.groups()
        group = "control" if animal.startswith("C") else "experimental"
        ids.append((animal, side))
        t2 = [(i, q) for i, q in enumerate(x["qMRI_Data"], 1) if "_T2FSE_" in q["name"]]
        cw = [
            (i, q)
            for i, q in enumerate(x["qMRI_Data"], 1)
            if "_CWT1r_disp_" in q["name"]
        ]
        assert len(t2) == len(cw) == 1
        ti, tq = t2[0]
        ci, cq = cw[0]
        assert len(cq["NormROIsProf"]) == 9 and len(tq["NormROIsProf"]) == 4
        pulses = np.asarray(cq["Raw_Data"]["PROCPAR"]["pat_mlev"]).reshape(-1)
        amps = []
        for p in pulses:
            a = re.search(r"x(\d+)_pulse", str(p))
            if a and int(a.group(1)) not in amps:
                amps.append(int(a.group(1)))
        assert amps == [40, 80, 120, 160, 200, 240, 320, 400, 800]
        schema.append(
            {
                "source_sample_index": sample,
                "animal_id": animal,
                "side": side,
                "t2_qMRI_entry": ti,
                "cw_qMRI_entry": ci,
                "ordered_relative_pulse_amplitudes": amps,
            }
        )
        for roi in range(1, 5):
            tp = normalized(tq["NormROIsProf"][roi - 1])
            cp = normalized(cq["NormROIsProf"][0][roi - 1])
            assert len(tp) == len(cp) == 20
            eq = float(x["E_eq"][roi - 1])
            dy = float(x["E_dyn"][roi - 1])
            rows.append(
                {
                    "sample_index": sample,
                    "animal_id": animal,
                    "side": side,
                    "group": group,
                    "roi": roi,
                    "T2_profile_ms": json.dumps(
                        tp, allow_nan=False, separators=(",", ":")
                    ),
                    "CW100_profile_ms": json.dumps(
                        cp, allow_nan=False, separators=(",", ":")
                    ),
                    "source_Eeq_Pa": eq if math.isfinite(eq) else "",
                    "source_Edyn_Pa": dy if math.isfinite(dy) else "",
                    "T2_source": f"all_data({sample}).qMRI_Data({ti}).NormROIsProf{{1}}{{1,{roi}}}",
                    "CW100_source": f"all_data({sample}).qMRI_Data({ci}).NormROIsProf{{1}}{{1,{roi}}}",
                    "Eeq_source": f"all_data({sample}).E_eq{{{roi}}}",
                    "Edyn_source": f"all_data({sample}).E_dyn{{{roi}}}",
                }
            )
    assert len(set(ids)) == 20
    assert all({s for a, s in ids if a == d} == {"L", "R"} for d in {a for a, s in ids})
    root.mkdir(parents=True, exist_ok=True)
    with (root / "source_subset.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    receipt = {
        "source_mat_bytes": source.stat().st_size,
        "source_mat_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "source_samples": len(data),
        "animals": sorted({a for a, s in ids}),
        "nominal_ROIs": len(rows),
        "schema": schema,
        "frequency_note": "First of nine CWT profiles is the lowest amplitude; ascending pulse codes corroborate the published 100,200,300,400,500,600,800,1000,2000Hz order. Absolute calibration was not independently measured.",
        "privacy": "No source folder paths, acquisition dates, scanner usernames or human demographics exported",
    }
    (root / "extraction_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "schema"}, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("source_mat", type=Path)
    p.add_argument(
        "--out", type=Path, default=Path(__file__).resolve().parents[1] / "data"
    )
    a = p.parse_args()
    extract(a.source_mat, a.out)
