"""Rebuild and verify the finite PHYS-0001 code using the registered adapter and source certificates."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def checked_json(command):
    proc = subprocess.run(command, check=True, capture_output=True, text=True)
    return json.loads(proc.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True, help='path to the Unsolved Science checkout')
    parser.add_argument('--stored', action='store_true', help='verify stored search receipts without repeating large traversals')
    args = parser.parse_args()
    repo = args.repo.resolve()
    spec = json.loads((HERE / 'repro.json').read_text())
    schema = json.loads((repo / 'schemas/repro-manifest.schema.json').read_text())
    try:
        from jsonschema import Draft202012Validator
    except ImportError:
        if not args.stored:
            raise SystemExit('Install the pinned release requirements or run replay.py directly.')
        sys.path.insert(0, str(repo / 'tools'))
        from submission_lib import validate_schema
        errors = validate_schema(spec, schema)
        if errors:
            raise ValueError(errors)
    else:
        Draft202012Validator(schema).validate(spec)
    for item in spec['files']:
        path = HERE / item['path']
        if path.parent != HERE or path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
            raise ValueError('file differs from the release manifest: ' + item['path'])
    with TemporaryDirectory() as tmp:
        payload = Path(tmp) / 'solution.json'
        report = Path(tmp) / 'replay.json'
        run = [sys.executable, '-B', str(HERE / 'replay.py'), '--payload', str(payload), '--report', str(report)]
        if args.stored:
            run += ['--search', 'none']
        else:
            run += ['--search','both','--sector-distance']
        subprocess.run(run, check=True, stdout=subprocess.DEVNULL)
        if payload.read_bytes() != gzip.decompress((HERE / 'solution.json.gz').read_bytes()):
            raise ValueError('generated and archived native inputs differ')
        digest = hashlib.sha256(payload.read_bytes()).hexdigest()
        native = checked_json([sys.executable, str(repo / 'tools/unsolved.py'), 'verify', 'PHYS-0001', str(payload)])
        stored = json.loads((HERE / 'native.json').read_text())
        if native != stored or not native['verified'] or not native['meets_spec_targets']:
            raise ValueError('registered verifier differs from archived receipt')
        print('Registered verifier accepted the exact native input, SHA-256 ' + digest, flush=True)
        orbits = checked_json([sys.executable, '-B', str(HERE / 'orbit_audit.py'), '--input', str(payload)])
        if orbits != json.loads((HERE / 'orbit_receipt.json').read_text()):
            raise ValueError('witness orbit or group action changed')
        large = json.loads((HERE / 'distance_receipt.json').read_text())
        fresh = json.loads(report.read_text())
        if args.stored:
            if any(fresh[k] != large[k] for k in ('matrix', 'verified_witness_weights')):
                raise ValueError('recomputed matrix/witness data differs')
        elif fresh != large:
            raise ValueError('large certified searches differ from the archived receipt')
    if not args.stored:
        with TemporaryDirectory() as tmp:
            control_report = Path(tmp) / 'controls.json'
            subprocess.run([sys.executable, '-B', str(HERE / 'search_controls.py'), '--sources', str(HERE), '--output', str(control_report)], check=True)
            if json.loads(control_report.read_text()) != json.loads((HERE / 'search_controls.json').read_text()):
                raise ValueError('independent small-code controls differ')
    companion_command = [sys.executable, '-B', str(HERE / 'companion_2945.py')]
    if args.stored:
        companion_command.append('--quick')
    subprocess.run(companion_command, check=True)
    with TemporaryDirectory() as tmp:
        companion_payload = Path(tmp) / 'companion.json'
        companion_payload.write_bytes(gzip.decompress((HERE / 'solution_2945.json.gz').read_bytes()))
        native = checked_json([sys.executable, str(repo / 'tools/unsolved.py'), 'verify', 'PHYS-0001', str(companion_payload)])
        if native != json.loads((HERE / 'adapter_2945.json').read_text()) or not native['verified']:
            raise ValueError('native check of 2945-qubit matrices differs')
    print('Verified the bundled input, generator, deck symmetries and all file hashes.')
    print('Stored exhaustive-search receipts checked.' if args.stored else 'Reproduced the exhaustive distances d_Z=18 and d_X=20 and the small-code controls.')


if __name__ == '__main__':
    main()
