#!/bin/zsh
# usage: full_pipeline.sh MU TAG   -> map50_TAG.json fully processed (one-step Lyapunov, cycles, history-h Lyapunov)
PY=/private/tmp/claude-501/-Users-desenyon--claude-spares-spare-aAz1c6/b48e92c1-fe37-449e-a1a9-b22d81cfb67c/scratchpad/venv/bin/python
MU=$1; TAG=$2; F=map50_$TAG.json
$PY run_map.py $MU ${3:-50} $F 2>/dev/null | tail -1
$PY resolve_none.py 24 $MU $F 2>/dev/null | tail -1
$PY certify_h_all.py $MU $F 2>/dev/null >/dev/null
$PY certify_h_rest.py $MU $F 2>/dev/null >/dev/null
python3 -I verify_map.py $F $MU
