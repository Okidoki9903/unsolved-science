#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
geng=${GENG:-geng}
cxx=${CXX:-c++}
mode=${1:-}
shard=${2:-}
case "$mode:$shard" in
  empty-bipartite:[0-7]|rooted-bipartite:[0-7]|rooted-tree:[0-3]) ;;
  *) echo 'Usage: bash replay.sh {empty-bipartite|rooted-bipartite|rooted-tree} SHARD' >&2; exit 2 ;;
esac

build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
if [[ $mode == empty-bipartite ]]; then
  "$cxx" -std=c++17 -O3 -Wall -Wextra -Werror OrdinaryGame.cpp -o "$build/ordinary"
  "$geng" -q -b 13 "$shard/8" | "$build/ordinary" graph6 0 3 > "$build/result"
else
  "$cxx" -std=c++17 -O3 -Wall -Wextra -Werror RootedMaskCensus.cpp -o "$build/rooted"
  if [[ $mode == rooted-bipartite ]]; then
    "$geng" -q -c -b 11 | "$build/rooted" "$shard" 8 | tail -n 1 > "$build/result"
  else
    "$geng" -q -c 12 11:11 | "$build/rooted" "$shard" 4 12 | tail -n 1 > "$build/result"
  fi
fi

diff -u "recorded/$mode-$shard.txt" "$build/result"
cat "$build/result"
