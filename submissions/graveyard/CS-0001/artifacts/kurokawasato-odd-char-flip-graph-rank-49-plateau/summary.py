"""Markdown table of a run directory: one row per walker log.

usage: python3 -I summary.py runs/prod
"""
import glob
import os
import re
import sys

rows = []
for log in sorted(glob.glob(os.path.join(sys.argv[1], "*", "log-*.txt"))):
    text = open(log).read().splitlines()
    head = text[0]
    p = re.search(r"p=(\d+)", head).group(1)
    start = re.search(r"best=(\d+)", head).group(1)
    stats = [l for l in text if " flips " in l and "M/s" in l]
    last = stats[-1] if stats else ""
    secs = int(re.match(r"(\d+)s", last).group(1)) if last else 0
    flips = int(re.search(r"flips (\d+)", last).group(1)) if last else 0
    plus = re.search(r"plus (\d+)", last)
    bests = [l for l in text if re.match(r"\d+s best \d+ \(", l)]
    best = re.search(r"best (\d+)", bests[-1]).group(1) if bests else start
    when = re.match(r"(\d+)s", bests[-1]).group(1) if bests else "-"
    pools = last.split("pools")[-1].strip() if last else ""
    rows.append((os.path.basename(os.path.dirname(log)), p, start, best, when, secs, flips,
                 int(plus.group(1)) if plus else 0, pools))

print("| Walker | p | Start rank | Best rank | Reached at (s) | Run time (s) | Flips | Plus transitions | Pool sizes at the end |")
print("|---|---|---|---|---|---|---|---|---|")
for r in rows:
    print(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]} | {r[6]:.2e} | {r[7]:.1e} | {r[8]} |")
print(f"\nTotal: {sum(r[5] for r in rows) / 3600:.1f} core-hours, {sum(r[6] for r in rows):.2e} flips")
