#!/usr/bin/env bash
# Reproduces every "infeasible"/"feasible" verdict used in the README. Pure Python 3 (standard library only).
# Run from anywhere inside a checkout of the repository:
#     bash submissions/graveyard/PHYS-0001/artifacts/smazhara-72-12-6-neighbourhood-hitting-lemma/src/run_all.sh
# Environment: BB72 = path of rynkatze-bb72-12-6.json (default: the repo artifact, relative to this folder)
#              OUT  = output folder (default: ../rerun next to src/)
#              QUICK=1 skips the four-minute test(12,3) searches.
# Uses 4 processes, about 4 minutes wall, under 100 MB of memory each.
set -u
cd "$(dirname "$0")"
BB72=${BB72:-../../../../../solutions/PHYS-0001/artifacts/rynkatze-bb72-12-6.json}
BB72=$(cd "$(dirname "$BB72")" && pwd)/$(basename "$BB72"); export BB72
SRC=$(pwd); OUT=${OUT:-../rerun}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
ulimit -v 8000000
T="Z,0,11 X,0,11 Z,6,4 X,6,4"; [ "${QUICK:-0}" = 1 ] || T="$T Z,12,3 X,12,3"

# 0. seeds: direct checks of the word lists, equivalence of the three presentations
for p in "$BB72 bb72" "seeds/a4c3_72_12_6.json a4c3" "seeds/gate_c66_72_12_6.json c66" "seeds/pivoted_72_12_6_nonBB.json pivot"; do
  python3 check_inputs.py $p "$OUT/words_${p##* }.txt"; done > "$OUT/check_inputs.log" 2>&1
for s in a4c3_72_12_6 gate_c66_72_12_6 pivoted_72_12_6_nonBB; do
  echo "== A = rynkatze-bb72-12-6.json  B = $s.json"; python3 equiv.py "$BB72" seeds/$s.json; done > "$OUT/equiv.log" 2>&1

# 1. judge implementation (lemma.py), all four seeds, one process
( cd judge
  for p in "$BB72 bb72" "../seeds/a4c3_72_12_6.json a4c3" "../seeds/gate_c66_72_12_6.json c66" "../seeds/pivoted_72_12_6_nonBB.json pivot"; do
    python3 lemma.py $p $T; done
  python3 lemma.py "$BB72" bb72 Z,24,2 X,24,2 ) > "$OUT/judge_lemma_main.log" 2>&1 &

# 2. branch implementation (lw.py word lists, then hit2.py), three processes
W=$(mktemp -d); ( cd "$W" && PYTHONPATH="$SRC/branch" python3 "$SRC/branch/lw.py" bb72 pivot a4c3 c66 ) > "$OUT/branch_lw.log" 2>&1
B="Z,6,4 X,6,4"; [ "${QUICK:-0}" = 1 ] || B="$B Z,12,3 X,12,3"
( cd "$W" && PYTHONPATH="$SRC/branch" python3 "$SRC/branch/hit2.py" bb72 $B ) > "$OUT/branch_hit2_bb72.log" 2>&1 &
( cd "$W" && PYTHONPATH="$SRC/branch" python3 "$SRC/branch/hit2.py" a4c3 $B ) > "$OUT/branch_hit2_a4c3.log" 2>&1 &
( cd "$W" && PYTHONPATH="$SRC/branch" python3 "$SRC/branch/hit2.py" c66 $B
  PYTHONPATH="$SRC/branch" python3 "$SRC/branch/hit2.py" pivot $B ) > "$OUT/branch_hit2_c66_pivot.log" 2>&1 &
wait
# 3. first branch implementation (hit.py); its built-in 1e7-node limit is too small for bb72 Z,12,3
[ "${QUICK:-0}" = 1 ] || ( cd "$W" && HIT_LIMIT=1e9 PYTHONPATH="$SRC/branch" python3 "$SRC/branch/hit_run.py" bb72 Z,12,3 X,12,3 ) > "$OUT/branch_hit_bb72.log" 2>&1
rm -rf "$W"
echo "infeasible verdicts: $(cat "$OUT"/judge_lemma_main.log "$OUT"/branch_hit*.log | grep -c -i 'feasible[ =]False')"
echo "feasible verdicts:   $(cat "$OUT"/judge_lemma_main.log "$OUT"/branch_hit*.log | grep -c -i 'feasible[ =]True')"
echo "LIMIT lines:         $(cat "$OUT"/judge_lemma_main.log "$OUT"/branch_hit*.log | grep -c 'LIMIT')"
