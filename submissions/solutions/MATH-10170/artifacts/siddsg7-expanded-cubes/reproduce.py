"""Replay the seeded searches in a temporary directory and compare witnesses."""

import subprocess
import tempfile
from pathlib import Path

DIR = Path(__file__).resolve().parent


def main():
    plan = [
        (27, 1, 25000, 'seed26', 'n27'),
        (28, 18, 75000, 'n27', 'n28'),
        (29, 29, 75000, 'n28', 'n29'),
        (30, 30, 75000, 'n29', 'n30'),
        (31, 31, 75000, 'n30', 'n31'),
        (32, 32, 75000, 'n31', 'intermediate32'),
        (32, 81, 200000, 'n31', 'n32'),
        (33, 33, 75000, 'intermediate32', 'n33'),
        (34, 34, 75000, 'n33', 'n34'),
        (35, 78, 200000, 'n34', 'n35'),
    ]
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        binary = folder / 'search'
        subprocess.run(['c++', '-O3', '-std=c++17', str(DIR / 'search.cpp'), '-o', str(binary)], check=True)
        for size, seed, iterations, parent, output in plan:
            source = (DIR if parent == 'seed26' else folder) / f'{parent}.txt'
            witness = folder / f'{output}.txt'
            cmd = [str(binary), str(size), str(size - 1), str(seed), str(iterations), str(source), str(witness)]
            subprocess.run(cmd, capture_output=True, text=True, check=True)
            if output != 'intermediate32':
                assert witness.read_bytes() == (DIR / f'{output}.txt').read_bytes(), output
                print(f'{output}: reproduced', flush=True)


if __name__ == '__main__':
    main()
