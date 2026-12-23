#!/bin/sh
# Brute-force ground truth: every h for odd m = 5..19 (m = 19 needs about 15 GB of RAM and roughly half an hour).
cd "$(dirname "$0")"
cc -O2 -o bf bf.c
for m in $(seq 5 2 19); do ./bf $m dh8 > out/dh8_m$m.txt; done
