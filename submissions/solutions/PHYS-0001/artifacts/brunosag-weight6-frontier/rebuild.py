#!/usr/bin/env python3
"""Rebuild any of the 31 Pareto-optimal weight-6 CSS code payloads from records.json.

Usage:
  python3 rebuild.py --list
  python3 rebuild.py "[[1577,249,15]]" -o payload_1577_249_15.json
  python3 rebuild.py --all -o ./rebuilt/
"""
from __future__ import annotations
import argparse, json, pathlib, sys


def build_matrices(rec: dict) -> tuple[list[list[int]], list[list[int]]]:
    X, Z, L = rec["X"], rec["Z"], int(rec["L"])
    grp = rec["group"]
    if len(grp) != 1:
        raise ValueError(f"Expected cyclic lift group [P], got {grp}")
    P = int(grp[0])
    n = L * P
    volt = rec["volt"]
    order = rec["qubit_order"]
    inv_order = [0] * n
    for new_i, old_i in enumerate(order):
        inv_order[old_i] = new_i

    nx_entries = sum(len(r) for r in X)
    hx_rows, hz_rows = [], []
    idx = 0
    for r_cols in X:
        shifts = volt[idx:idx + len(r_cols)]
        idx += len(r_cols)
        for g in range(P):
            row = [0] * n
            for u, s in zip(r_cols, shifts):
                old_q = u * P + ((g + s) % P)
                row[inv_order[old_q]] = 1
            hx_rows.append(row)
    assert idx == nx_entries
    for r_cols in Z:
        shifts = volt[idx:idx + len(r_cols)]
        idx += len(r_cols)
        for g in range(P):
            row = [0] * n
            for u, s in zip(r_cols, shifts):
                old_q = u * P + ((g + s) % P)
                row[inv_order[old_q]] = 1
            hz_rows.append(row)
    return hx_rows, hz_rows


def build_payload(rec: dict) -> dict:
    hx, hz = build_matrices(rec)
    return {
        "name": f"{rec['code']} weight-6 pair-partition CPM lift ({rec['template']}, {rec['lift_group']})",
        "H_X": hx,
        "H_Z": hz,
        "max_weight_limit": 6,
        "claimed_distance": int(rec["d"]),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("code", nargs="?", help='Code string e.g. "[[1577,249,15]]"')
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("-o", "--out", default="-")
    args = ap.parse_args()
    recs = json.loads((pathlib.Path(__file__).parent / "records.json").read_text())
    if args.list:
        for r in recs:
            print(f"{r['code']:16s} rate={r['rate']:.4f}  template={r['template']:6s}  lift={r['lift_group']:12s}  d=({r['d_X']},{r['d_Z']})")
        return 0
    if args.all:
        outdir = pathlib.Path(args.out if args.out != "-" else "rebuilt")
        outdir.mkdir(parents=True, exist_ok=True)
        for r in recs:
            slug = f"payload_{r['n']}_{r['k']}_{r['d']}.json"
            (outdir / slug).write_text(json.dumps(build_payload(r)) + "\n")
        print(f"Wrote {len(recs)} payloads to {outdir}")
        return 0
    if not args.code:
        ap.error("Provide a code name, --list, or --all")
    matches = [r for r in recs if r["code"] == args.code]
    if not matches:
        sys.exit(f"Code {args.code!r} not found in records.json")
    payload = build_payload(matches[0])
    txt = json.dumps(payload) + "\n"
    if args.out == "-":
        sys.stdout.write(txt)
    else:
        pathlib.Path(args.out).write_text(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
