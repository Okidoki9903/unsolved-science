#!/usr/bin/env python3
"""Standalone replay of the exact-distance certificate for [[240, 40, 10]].

This script does not depend on the Qualia search package. It compiles the
sibling C++20 full-root enumerator (no cyclic-symmetry assumption), runs it
on the registered PHYS-0001 payload, and checks that every SAT support is a
genuine CSS logical.

Usage (this directory, needs g++ with -std=c++20):

    python3 certify_distance.py
    python3 certify_distance.py phys0001_payload.json --cpp full_root_distance.cpp

Exit 0 only if the payload is a weight-6 CSS code with n=240 and k=40, the
search is UNSAT at cap 9 in both sectors, and SAT at cap 10 with verified
weight-10 X and Z logicals (exact d = 10).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED_N = 240
EXPECTED_K = 40
EXPECTED_MAX_CHECK = 6
EXPECTED_PAYLOAD_SHA256 = "e39be0c5aac737ff6524f2920279650f64917f8dfbcf9cdfee7e270ffafc87bb"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for v in rows:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return len(basis)


def rows_to_ints(matrix: list[list[int]]) -> list[int]:
    return [sum((int(v) & 1) << i for i, v in enumerate(row)) for row in matrix]


def support_int(support: list[int]) -> int:
    x = 0
    for i in support:
        x |= 1 << i
    return x


def reduce_vec(v: int, rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for row in rows:
        while row:
            lead = row.bit_length() - 1
            if lead in basis:
                row ^= basis[lead]
            else:
                basis[lead] = row
                break
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def syndrome(check_rows: list[int], x: int) -> bool:
    """True if every check inner product with x is even (zero syndrome)."""
    return all((row & x).bit_count() % 2 == 0 for row in check_rows)


def valid_logical(check_rows: list[int], stab_rows: list[int], support: list[int]) -> bool:
    x = support_int(support)
    return bool(x) and syndrome(check_rows, x) and reduce_vec(x, stab_rows) != 0


def audit(payload: dict) -> dict:
    hx = [[int(v) % 2 for v in row] for row in payload["H_X"]]
    hz = [[int(v) % 2 for v in row] for row in payload["H_Z"]]
    n = len(hx[0])
    if not hx or not hz or n == 0 or any(len(r) != n for r in hx) or any(len(r) != n for r in hz):
        raise SystemExit("payload matrices are malformed")
    hx_i, hz_i = rows_to_ints(hx), rows_to_ints(hz)
    violations = sum((a & b).bit_count() % 2 for a in hx_i for b in hz_i)
    rx, rz = gf2_rank(hx_i), gf2_rank(hz_i)
    k = n - rx - rz
    max_check = max(max(sum(r) for r in hx), max(sum(r) for r in hz))
    col_x = [sum(hx[r][c] for r in range(len(hx))) for c in range(n)]
    col_z = [sum(hz[r][c] for r in range(len(hz))) for c in range(n)]
    combined = [col_x[c] + col_z[c] for c in range(n)]
    return {
        "n": n,
        "k": k,
        "rank_x": rx,
        "rank_z": rz,
        "commutation_violations": violations,
        "max_check": max_check,
        "max_sector_degree": max(max(col_x), max(col_z)),
        "max_combined_degree": max(combined),
        "hx_ints": hx_i,
        "hz_ints": hz_i,
        "hx": hx,
        "hz": hz,
    }


def write_instance(check: list[list[int]], stabilizer: list[list[int]], cap: int) -> str:
    n = len(check[0])
    lines = [f"{n} {len(check)} {len(stabilizer)} {cap}"]
    for matrix in (check, stabilizer):
        for row in matrix:
            support = [i for i, v in enumerate(row) if v]
            lines.append(" ".join(map(str, [len(support), *support])))
    return "\n".join(lines) + "\n"


def decide(binary: str, check: list[list[int]], stabilizer: list[list[int]], cap: int, timeout: int) -> dict:
    reply = subprocess.run(
        [binary],
        input=write_instance(check, stabilizer, cap),
        capture_output=True,
        text=True,
        check=True,
        timeout=timeout,
    ).stdout.split()
    if not reply or reply[0] not in {"sat", "unsat"}:
        raise SystemExit(f"unexpected enumerator output: {reply!r}")
    state = reply[0]
    visited = int(reply[1])
    witness = [int(v) for v in reply[2:]]
    if (state == "sat") != bool(witness):
        raise SystemExit(f"inconsistent enumerator output: {reply!r}")
    return {"state": state, "visited": visited, "witness": witness, "witness_weight": len(witness)}


def compile_cpp(src: Path, dest: Path) -> None:
    subprocess.run(
        ["g++", "-O3", "-std=c++20", str(src), "-o", str(dest)],
        check=True,
        timeout=30,
    )


def selftest(binary: str) -> None:
    ones = [[1, 1, 1, 1]]
    unsat = decide(binary, ones, ones, 1, timeout=10)
    sat = decide(binary, ones, ones, 2, timeout=10)
    if unsat["state"] != "unsat" or sat["state"] != "sat" or sat["witness_weight"] != 2:
        raise SystemExit(f"C++ self-test failed: {unsat} {sat}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", nargs="?", type=Path, default=HERE / "phys0001_payload.json")
    parser.add_argument("--cpp", type=Path, default=HERE / "full_root_distance.cpp")
    parser.add_argument("--timeout", type=int, default=600, help="seconds per (sector, cap) call")
    args = parser.parse_args()
    payload_path = args.payload.resolve()
    cpp_path = args.cpp.resolve()
    if not payload_path.is_file():
        print(f"missing payload: {payload_path}", file=sys.stderr)
        return 2
    if not cpp_path.is_file():
        print(f"missing C++ enumerator: {cpp_path}", file=sys.stderr)
        return 2

    digest = sha256(payload_path)
    payload = json.loads(payload_path.read_text(encoding="utf-8"))
    info = audit(payload)
    print(json.dumps({
        "payload": str(payload_path),
        "payload_sha256": digest,
        "payload_sha256_matches_expected": digest == EXPECTED_PAYLOAD_SHA256,
        "n": info["n"],
        "k": info["k"],
        "rank_x": info["rank_x"],
        "rank_z": info["rank_z"],
        "commutation_violations": info["commutation_violations"],
        "max_check": info["max_check"],
        "max_sector_degree": info["max_sector_degree"],
        "max_combined_degree": info["max_combined_degree"],
    }, indent=2), flush=True)

    if info["commutation_violations"] != 0:
        print("FAIL: H_X and H_Z do not commute", file=sys.stderr)
        return 1
    if info["n"] != EXPECTED_N or info["k"] != EXPECTED_K or info["max_check"] > EXPECTED_MAX_CHECK:
        print("FAIL: payload does not have parameters [[240, 40, *]] with check weight <= 6", file=sys.stderr)
        return 1

    # X logicals are in the kernel of H_Z and outside the rowspan of H_X.
    # Z logicals are in the kernel of H_X and outside the rowspan of H_Z.
    sectors = {
        "X": (info["hz"], info["hx"], info["hz_ints"], info["hx_ints"]),
        "Z": (info["hx"], info["hz"], info["hx_ints"], info["hz_ints"]),
    }

    with tempfile.TemporaryDirectory(prefix="full-root-distance-") as tmp:
        binary = str(Path(tmp) / "full_root_distance")
        compile_cpp(cpp_path, Path(binary))
        selftest(binary)
        decisions = []
        for cap in (9, 10):
            for sector, (check, stab, check_i, stab_i) in sectors.items():
                result = decide(binary, check, stab, cap, timeout=args.timeout)
                result.update(sector=sector, cap=cap)
                if result["state"] == "sat":
                    ok = valid_logical(check_i, stab_i, result["witness"])
                    result["witness_verified"] = ok
                    if not ok:
                        print(json.dumps(result, indent=2))
                        print("FAIL: enumerator returned a support that is not a CSS logical", file=sys.stderr)
                        return 1
                print(json.dumps({k: v for k, v in result.items() if k != "unused"}), flush=True)
                decisions.append(result)

    unsat9 = all(r["state"] == "unsat" for r in decisions if r["cap"] == 9)
    sat10 = all(
        r["state"] == "sat" and r["witness_weight"] == 10 and r.get("witness_verified")
        for r in decisions if r["cap"] == 10
    )
    ok = unsat9 and sat10
    summary = {
        "unsat_at_cap_9_both_sectors": unsat9,
        "sat_weight_10_both_sectors": sat10,
        "exact_distance": 10 if ok else None,
        "verified": ok,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
