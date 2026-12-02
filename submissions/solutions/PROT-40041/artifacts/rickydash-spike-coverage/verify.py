"""Recount support by independent SQL on the archived feature rows and check both recipes."""
import argparse
import csv
import sqlite3
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent


def records(path):
    with path.open() as source:
        return list(csv.DictReader(source, delimiter='\t'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache', type=Path)
    parser.add_argument('run', type=Path)
    args = parser.parse_args()
    for path in HERE.glob('*.tsv'):
        assert path.read_bytes() == (args.run / path.name).read_bytes(), path.name
    provided = records(args.run / 'support.tsv')
    checks = 0
    for study in ('PXD001819', 'PXD002099'):
        db = sqlite3.connect(':memory:')
        db.execute('CREATE TABLE feats (dose TEXT, run TEXT, name TEXT, intensity REAL)')
        with (args.cache / (study + '.csv')).open() as f:
            def tuples():
                for r in csv.DictReader(f):
                    if 'DECOY_' in r['ProteinName']:
                        continue
                    if study == 'PXD001819':
                        amount = Decimal(r['Condition'].split('|')[1].split()[0]) / 1000
                    else:
                        amount = Decimal(r['Condition'].split('=')[-1].split()[0])
                    yield (str(amount), r['Reference'], r['ProteinName'], float(r['Intensity']))
            db.executemany('INSERT INTO feats VALUES (?,?,?,?)', tuples())
        # Summarize independent of the Python accession parser in audit.py.
        query = '''SELECT dose, name, COUNT(DISTINCT run) FROM feats WHERE intensity>0
                   AND name LIKE '%_HUMAN_UPS' GROUP BY dose, name'''
        counts = {(l, n.split('|')[0].removesuffix('ups')): k for l,n,k in db.execute(query)}
        repeated = [r for r in provided if r['study'] == study]
        for r in repeated:
            assert counts.get((r['level'], r['accession']), 0) == int(r['n_runs'])
            checks += 1
        token = 'ups' if study == 'PXD001819' else 'UPS'
        counts_by_dose = dict(db.execute('SELECT dose, COUNT(DISTINCT name) FROM feats '
            'WHERE instr(name, ?) > 0 GROUP BY dose', [token]))
        for r in records(args.run / 'dose_counts.tsv'):
            if r['study'] == study:
                assert counts_by_dose[r['level']] == int(r['notebook_groups'])
        for r in records(args.run / 'coverage.tsv'):
            if r['study'] != study:
                continue
            truth = {x['accession'] for x in repeated if int(x[r['recipe']])}
            assert len(truth) == int(r['total']) == 48
            eligible = sum(all(counts.get((l, a), 0) >= int(r['min_runs']) for l in (r['low'], r['high'])) for a in truth)
            assert eligible == int(r['eligible']) and int(eligible / len(truth) >= .65) == int(r['can_reach_65pct'])
        db.close()
    print(f'Independent SQL recounted {checks} dose/accession cells and all reported coverage bounds.')


if __name__ == '__main__':
    main()
