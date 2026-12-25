#!/usr/bin/env bash
# Regenerate and independently verify every certificate in RESULTS.md.
# Requires: python3 -m pip install python-sat   (CaDiCaL 1.9.5 generates, MiniSat 2.2 verifies)
set -euo pipefail
run() { k=$1; l=$2; m=$3
  python3 cegar.py "$k" --blue "$l" --k 100 --save "r_${k}_${l}.clauses"
  python3 verify.py "r_${k}_${l}.clauses" "$k" "$l" "$m"
  sha256sum "r_${k}_${l}.clauses"; }
run 4 4 11; run 4 5 13; run 4 6 15; run 4 7 17; run 4 8 19
run 5 5 14; run 5 6 16; run 5 7 18
run 6 6 17; run 6 7 19
run 5 8 20; run 4 9 21
