"""Compile both integer counters, compare all results and check the CRT residues."""
from pathlib import Path
from parity17 import fixed_count
import os
import sys
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    (3, 12): 3_070_632,
    (3, 13): 1_054_766_238_025,
    (3, 14): 32_270_390_930_248_105_454_063,
    (3, 15): 1_546_189_971_427_840_004_383,
    (2, 13): 3_520_439_410,
    (2, 14): 22_335_698_237_108,
    (2, 15): 10_890_147_942_719_398_154_048_639,
}


def verify_program(source, directory):
    binary = Path(directory, source.stem)
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    subprocess.run([*compiler, "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
    output = subprocess.run([str(binary)], capture_output=True, text=True, check=True).stdout
    counts = {}
    for line in output.splitlines():
        parts = line.split()
        if parts[-4] != "mod" or parts[-2] != "=":
            raise ValueError(line)
        n, count, p, residue = map(int, (parts[0], parts[-5], parts[-3], parts[-1]))
        if (p, n) in counts or residue != count % p:
            raise ValueError(line)
        counts[p, n] = count
    if source.stem == "congruences":
        direct = counts.pop((2, 17))
        fixed = fixed_count()
        if direct != 1_982_242_635_801 or fixed != 249_995 or direct % 2 != fixed % 2:
            raise RuntimeError(f"Unexpected D(17) counts {direct}, {fixed}")
        print(f"D(17) is odd. Nested pairs {direct}, fixed pairs {fixed}.", flush=True)
    if counts != EXPECTED:
        raise RuntimeError(f"{source.name}: unexpected counts {counts}")
    return counts


def main():
    subprocess.run([sys.executable, "-B", str(HERE / "extensions" / "reproduce.py")], check=True)
    subprocess.run([sys.executable, "-B", str(HERE / "sixteen" / "test.py")], check=True)
    with tempfile.TemporaryDirectory() as directory:
        for name in ("congruences.cpp", "crosscheck.cpp"):
            counts = verify_program(HERE / name, directory)
            print(f"{name} reproduced all seven exact counts.", flush=True)
    for n, expected in [(13, 4), (14, 2), (15, 1)]:
        compatible = [r for r in range(6) if all(r % p == counts[p, n] % p for p in (2, 3))]
        if compatible != [expected]:
            raise RuntimeError(f"Inconsistent congruences at n={n}")
        print(f"D({n}) = {expected} (mod 6)")


if __name__ == "__main__":
    main()
