#!/usr/bin/env bash
# Rebuild every result file and re-check it. Needs g++ (C++17) and python3. About 4 minutes for
# k=2,n<=8 plus the k>=3 runs on one core and about 2.5 GB RAM (the n=9 run takes much longer).
set -euo pipefail
g++ -O2 -std=c++17 -o ups ups.cpp
ulimit -s unlimited || true
for n in 1 2 3 4 5 6 7 8; do ./ups kron $n 2 > k2_n$n.txt; done
for n in 1 2 3 4 5 6; do ./ups kron $n 3 > k3_n$n.txt; done
for n in 1 2 3 4 5; do ./ups kron $n 4 > k4_n$n.txt; done
for n in 3 4; do ./ups kron $n 5 > k5_n$n.txt; done
# optional, long: MEMOCAP=40000000 ./ups kron 9 2 > k2_n9.txt
# independent re-derivation with Macdonald's reduced-word identity (exact, pure Python)
for f in "k2_n5.txt 2" "k2_n6.txt 2" "k3_n4.txt 3" "k4_n3.txt 4"; do set -- $f; python3 crosscheck.py $1 $2; done
python3 summarize.py
grep -l VIOLATION k*_n*.txt && echo "COUNTEREXAMPLE FOUND" || echo "no violations"
python3 closedform_check.py
