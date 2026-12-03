#!/usr/bin/env bash
set -euo pipefail
mkdir -p source
base='https://raw.githubusercontent.com/SkyMason/unsolved-science/63ffaf424ca4fdbfcdb5680f5541c23dd08b09fa/submissions/solutions/PHYS-0001/artifacts/skymason-three-opposite-sector-detectors'
for f in three.py herald.py source/{family,flag_memory,parallel_circuit,decoder,physical_dem,block_readout}.py source/calendar.json; do
  curl -fSs "$base/$f" -o "$f"
done
sha256sum -c baseline_sha256.txt
