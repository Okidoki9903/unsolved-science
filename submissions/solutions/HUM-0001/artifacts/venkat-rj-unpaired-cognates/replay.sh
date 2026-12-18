#!/bin/sh
set -eu
# The data directory may be read-only when both pinned files are present.
cd "$(dirname "$0")"
outdir=${1:?supply an output directory}
datadir=${2:?supply the dataset directory}
mkdir -p "$outdir" "$datadir"
rev=480bad2487820e3737fecfdd108214efa769e34b
for file in linear_b-greek.cog uga-heb.no_spe.cog
do
    if [ ! -f "$datadir/$file" ]; then
        curl -fsSL --retry 2 "https://raw.githubusercontent.com/j-luo93/NeuroDecipher/$rev/data/$file" -o "$datadir/$file"
    fi
done
${CXX:-c++} -std=c++17 -O3 rank.cpp -o "$outdir/rank"
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"${PYTHON:-python3}" benchmark.py "$datadir" "$outdir/rank" > "$outdir/first.jsonl"
"${PYTHON:-python3}" benchmark.py "$datadir" "$outdir/rank" --second --rankings "$outdir/rankings" > "$outdir/second.jsonl"
diff results.jsonl "$outdir/first.jsonl"
diff confirmed.jsonl "$outdir/second.jsonl"
diff -r rankings "$outdir/rankings"
