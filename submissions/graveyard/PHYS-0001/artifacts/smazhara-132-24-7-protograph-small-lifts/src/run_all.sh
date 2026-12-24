#!/bin/bash
# Reproduces every re-run number of this package. Run from this directory (src/).
# Needs: g++, gcc, python3 (numpy for part.py/drv.py; pynauty optional for quotient_gate.py and equiv_check.py).
# REPO = path to a checkout of the unsolved-science repository (for the [[132,24,7]] artifact and the verifier).
# QUICK=1 skips the runs longer than a few seconds (C4, V4, C5, C6, S3 twin runs, lift.c L = 4, 5, gauge-fixing).
# About 13 minutes of wall time on 5 cores; every process stays far below 1 GB of memory.
set -e
REPO=$(cd "${REPO:-../../../../../..}" && pwd)
ART=$REPO/submissions/solutions/PHYS-0001/artifacts/sanjog-p-phys-0001-132-24-7.json
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"; OUT=${OUT:-$HERE/out}; mkdir -p "$OUT"
ulimit -v 8000000
g++ -O2 -o plift plift.cpp
gcc -O2 -shared -fPIC -o liblift.so lift.c
B=1000000000000   # "no cap" for the leaf and node limits
run() { name=$1; shift; mkdir -p "$OUT/w_$name"; cp proto.txt "$OUT/w_$name/"; (cd "$OUT/w_$name" && env "$@" > "$OUT/$name.log" 2> "$OUT/$name.err"); }

python3 twin_certificate.py proto.txt > "$OUT/twin_certificate.log"            # < 1 s
python3 z2lift_independent.py "$ART" aut.json > "$OUT/z2lift_independent.log"  # ~4 s
python3 quotient_gate.py "$ART" > "$OUT/gate.log" 2>&1 || echo "quotient_gate.py needs numpy + pynauty"

# plift arguments: degree group mode restarts leafcap nodecap seed.  TWIN=1: prune when a twin pair has a
# coincident ratio point (weight-2 logical, see README); TWIN2=1: degree-2 twins only; MINCYC=m: every
# degree-2 twin ratio has all cycles of length >= m; TL: CPU time limit in seconds.
run C2          "$HERE/plift" 2 C2 exh 1 $B $B 1                                  # 65,536 lifts, all d = 2
run C2_twin2    TWIN=1 TWIN2=1 "$HERE/plift" 2 C2 exh 1 $B $B 1                   # 0 lifts
run C3          "$HERE/plift" 3 C3 exh 1 $B $B 1                                  # 902,953 lifts, ~3 s
run C6_mc6      TWIN=1 TWIN2=1 MINCYC=6 "$HERE/plift" 6 C6 exh 1 $B $B 1          # 0 lifts
run S3reg_mc3   TWIN=1 TWIN2=1 MINCYC=3 "$HERE/plift" 6 S3reg exh 1 $B $B 1       # 58,880 lifts, ~3 s
if [ -z "$QUICK" ]; then
run C4          "$HERE/plift" 4 C4 exh 1 $B $B 1 &                                # 11,392,832 lifts, ~75 s
run V4          "$HERE/plift" 4 V4 exh 1 $B $B 1 &                                # 18,389,632 lifts, ~100 s
run C5_twin     TWIN=1 "$HERE/plift" 5 C5 exh 1 $B $B 1 &                         # 550,816 lifts, ~25 s
run C6_twin2    TWIN=1 TWIN2=1 "$HERE/plift" 6 C6 exh 1 $B $B 1 &                 # 5,087,680 lifts, ~3 min; writes the 12 codes
run S3reg_twin2 TWIN=1 TWIN2=1 "$HERE/plift" 6 S3reg exh 1 $B $B 1 &              # 5,419,184 lifts, ~3.5 min
wait
run C6_mc3      TWIN=1 TWIN2=1 MINCYC=3 "$HERE/plift" 6 C6 exh 1 $B $B 1          # 816,128 lifts, ~35 s
fi

# second program (lift.c): cyclic groups, different gauge tree; histogram of the FIRST sector's minimum weight
for L in 2 3 ${QUICK:+} $([ -z "$QUICK" ] && echo 4 5); do (cd "$OUT" && python3 "$HERE/part.py" $L 600 0 0 1 | tail -1 > "$OUT/liftc_L$L.log"); done   # L = 5: ~3.5 min on 5 cores

# the twelve [[72,14,6]] payloads and the rebuilt [[132,24,7]]
for f in $([ -n "$QUICK" ] && echo ../codes/c6_lift_72_14_6_00.json || echo ../codes/*.json); do
  b=$(basename $f .json); abs=$(cd "$(dirname $f)" && pwd)/$(basename $f)
  (cd "$REPO" && python3 tools/unsolved.py verify PHYS-0001 "$abs" > "$OUT/verify_$b.out" 2>&1; echo "exit=$?" >> "$OUT/verify_$b.out") || true
  python3 independent_check.py $f > "$OUT/indep_$b.out"
  [ -n "$QUICK" ] || case $b in c6_*) python3 gaugefix_k14.py $f > "$OUT/gaugefix_$b.out";; esac
done
[ -n "$QUICK" ] || python3 equiv_check.py ../codes/c6_*.json > "$OUT/equiv.log"
grep -h "leaves=" "$OUT"/*.log; cat "$OUT"/liftc_L*.log; [ -n "$QUICK" ] || tail -3 "$OUT/equiv.log"
