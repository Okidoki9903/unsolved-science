"""Fit the empirical LG+F+G4 model on each of the three frozen quartet topologies."""

import argparse
import csv
import itertools
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from quartets import EXTERNAL, FOCAL, ORDERS, OTHERS, STANDARD, matrix


def main(executable, cache, out):
    version = subprocess.check_output([executable, "--version"], text=True).splitlines()[0]
    if not re.search(r"\bversion 2\.4\.0\b", version):
        raise ValueError(f"Expected IQ-TREE 2.4.0, found {version}")
    seq = matrix(cache)
    rows = []
    with tempfile.TemporaryDirectory(prefix="quartet-model-", dir=cache) as temporary:
        root = Path(temporary).resolve()
        for other, external in itertools.product(OTHERS, EXTERNAL):
            ids = (*FOCAL, other, external)
            columns = [tuple(col) for col in zip(*(seq[i] for i in ids)) if set(col) <= STANDARD]
            folder = root / f"{other}-{external}"
            folder.mkdir()
            (folder/"quartet.phy").write_text(f"4 {len(columns)}\n" +
                "".join(label+" "+"".join(residues)+"\n" for label,residues in zip("ABCD",zip(*columns))))
            fits = []
            for name, order in ORDERS.items():
                a,b,c,d = ("ABCD"[i] for i in order)
                (folder/f"{name}.nwk").write_text(f"(({a},{b}),{c},{d});\n")
                command = [str(executable), "-s", "quartet.phy", "-st", "AA", "-m", "LG+F+G4",
                           "-te", f"{name}.nwk", "-nt", "1", "-seed", "20261202", "-pre", name, "-quiet"]
                subprocess.run(command, cwd=folder, check=True)
                report = (folder/f"{name}.iqtree").read_text()
                score = re.search(r"Log-likelihood of the tree:\s*(-?[\d.]+)", report)
                alpha = re.search(r"Gamma shape alpha:\s*([\d.]+)",report)
                if not score or not alpha or "LG+F+G4" not in report:
                    raise ValueError(f"Missing report fields for {name}")
                fits.append({"other":other,"external_reference":external,"tongue_worm_pairs_with":name,
                             "complete_sites":len(columns),"log_likelihood":float(score[1]),"gamma_shape":float(alpha[1])})
            best = max(r["log_likelihood"] for r in fits)
            rows.extend({**r,"delta_log_likelihood_below_best": best-r["log_likelihood"]} for r in fits)
    out.mkdir(parents=True, exist_ok=True)
    with (out/"empirical-model.csv").open("w",newline="") as stream:
        writer=csv.DictWriter(stream,fieldnames=rows[0].keys(),lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    selected = [r for r in rows if r["delta_log_likelihood_below_best"] == 0]
    (out/"empirical-results.json").write_text(json.dumps({"iqtree_version": "2.4.0",
        "model":"LG+F+G4","fixed_topologies_scored":len(rows),"best_placement_per_quartet":selected,
        "primary_scores":rows[:3]},indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    parser.add_argument("cache",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    resolved = shutil.which(args.executable) or args.executable
    main(Path(resolved).resolve(),args.cache,args.out)
