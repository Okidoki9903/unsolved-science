#!/usr/bin/env bash
# Reproduces every number of the BIO-0001-B1 CS audit. Requires: Python 3.12 with requirements-wsl.lock,
# the PeptoneBench archive (Zenodo 17306061: PeptoneDBs.tar.gz, Predictions.tar.gz) and POTENCI at commit
# c9a6e83c8274bc6628858855f651c8bd43e3da7c. Usage: bash reproduce.sh <work_dir> <PeptoneDBs dir> <Predictions dir> <potenci.py3>
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); W=$1
mkdir -p "$W"/{code,data/sets,data/meta,data/blacklist,data/peptonedb,data/predictions/Predictions,results/sim,third_party/POTENCI}
cp "$HERE"/code/*.py "$W/code/"; cp "$HERE/requirements-wsl.lock" "$W/"
cp "$HERE/data/split.json" "$HERE/data/metapredict.json" "$W/data/sets/"
cp "$HERE/data/clusters.json" "$W/results/sim/"; cp "$HERE/data/potenci_training_bmrb.txt" "$W/data/blacklist/"
cp "$HERE/data/bmrb_release_dates.json" "$W/data/meta/"; cp "$4" "$W/third_party/POTENCI/potenci.py3"
ln -sfn "$(realpath "$2")/PeptoneDB-CS" "$W/data/peptonedb/PeptoneDB-CS"
ln -sfn "$(realpath "$3")" "$W/data/predictions/Predictions/PeptoneDB-CS-expt"
cd "$W"
python code/h1_pipeline.py score --part DEV --all-generators
python code/h1_pipeline.py freeze
python code/h1_pipeline.py score --part CONFIRM
python "$HERE/verify_numbers.py" "$W" "$HERE/../../thomasrbr-spec-audit-b1-cs-null.json"
