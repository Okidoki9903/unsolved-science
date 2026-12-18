"""Run integrity tests and verify that an offline rerun reproduces numeric outputs."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results'


def run(arguments, log_name):
    result = subprocess.run([sys.executable, *arguments], cwd=ROOT, capture_output=True, text=True)
    (OUT / log_name).write_text(result.stdout+result.stderr, encoding='utf-8')
    if result.returncode:
        raise RuntimeError(f'{arguments} failed; see results/{log_name}')
    return result.stdout


def numeric_snapshot():
    csv = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in OUT.glob('*.csv')}
    with np.load(OUT / 'bootstrap_samples.npz', allow_pickle=False) as archive:
        arrays = {key: archive[key].copy() for key in archive.files}
    return csv, arrays


def main():
    OUT.mkdir(exist_ok=True)
    report = {'checked_at_utc': datetime.now(timezone.utc).isoformat(), 'success': False}
    # Write a pending record immediately so a failed rerun cannot leave a stale pass.
    (OUT / 'verification.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    run(['-m', 'unittest', '-v', 'test_analysis'], 'test_results.txt')
    run(['-m', 'pip', 'check'], 'dependency_check.txt')
    if not (OUT / 'bootstrap_samples.npz').exists():
        run(['analysis.py'], 'initial_run_log.txt')
    before_csv, before_arrays = numeric_snapshot()
    run(['analysis.py'], 'run_log.txt')
    after_csv, after_arrays = numeric_snapshot()
    csv_equal = before_csv == after_csv
    array_checks = {}
    for key in sorted(before_arrays.keys() | after_arrays.keys()):
        if key not in before_arrays or key not in after_arrays:
            array_checks[key] = False
            continue
        a, b = before_arrays[key], after_arrays[key]
        array_checks[key] = bool(np.array_equal(a, b, equal_nan=True)) if a.dtype.kind in 'fc' else bool(np.array_equal(a, b))
    report.update({'tests_passed': True, 'dependency_check_passed': True,
                   'csv_files_checked': len(before_csv), 'csv_sha256': after_csv,
                   'csv_exact_match': csv_equal, 'bootstrap_array_exact_match': array_checks,
                   'scope': 'Same-environment offline rerun; CSV bytes and uncompressed NPZ arrays. Figure rendering visually reviewed separately; timestamps and compressed ZIP metadata are not compared.',
                   'success': csv_equal and all(array_checks.values())})
    (OUT / 'verification.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    if not report['success']:
        raise RuntimeError('Numeric reproducibility check failed; see results/verification.json')
    print(f'Tests and dependencies passed; {len(before_csv)} CSV files and {len(array_checks)} bootstrap arrays reproduced exactly.')


if __name__ == '__main__':
    main()
