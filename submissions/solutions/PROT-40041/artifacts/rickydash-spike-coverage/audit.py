"""Audit replicate coverage of physical UPS1 targets from the two deposited quantms analyses."""
import argparse
import csv
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import tempfile
from collections import Counter, defaultdict
from decimal import Decimal
from pathlib import Path

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
STUDIES = ('PXD001819', 'PXD002099')
ID = r'[OPQ][0-9][A-Z0-9]{3}[0-9](?:-\d+)?'
TAGGED = re.compile(rf'({ID})ups\|[^|;,]+_HUMAN_UPS')


def inputs(cache):
    cache.mkdir(parents=True, exist_ok=True)
    for item in json.loads((HERE / 'repro.json').read_text())['datasets']:
        dest = cache / item['name']
        def check(path):
            with path.open('rb') as f:
                if hashlib.file_digest(f, 'sha256').hexdigest() != item['sha256']:
                    raise ValueError(f'Input hash failed for {item["name"]}')
        if dest.exists():
            check(dest)
            continue
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as handle:
            temp = Path(handle.name)
        try:
            subprocess.run(['curl', '-fsSL', '--retry', '2', '-o', str(temp), item['url']], check=True)
            check(temp)
            os.replace(temp, dest)
        finally:
            temp.unlink(missing_ok=True)


def recipes(pdf):
    pages = PdfReader(pdf).pages
    text = '\n'.join(page.extract_text(extraction_mode='layout') for page in pages[1:])
    entries = re.findall(rf'^\s*({ID})\**(?=\s)', text, re.MULTILINE)
    current = set(entries)
    replaced, replacements = {'P07339', 'P08311'}, {'O76070', 'P01579'}
    assert len(entries) == len(current) == 48 and replacements <= current and current.isdisjoint(replaced)
    front = pages[0].extract_text()
    assert all(x in front for x in replaced | replacements)
    return {'updated': current, 'previous': current - replacements | replaced}


def dose(condition):
    number, unit = re.search(r'(\d+(?:\.\d+)?) (amol|fmol)$', condition).groups()
    return Decimal(number) / (1000 if unit == 'amol' else 1)


def read_study(cache, study, truth):
    nb = json.loads((cache / (study + 'Benchmark.ipynb')).read_text())
    code = next(''.join(c['source']) for c in nb['cells'] if 'number_of_ups1 = dict()' in ''.join(c['source']))
    token = re.search(r'''ProteinName'\]\.str\.contains\("(\w+)"\)''', code)[1]
    run_map, support, original = {}, defaultdict(set), defaultdict(set)
    anomalies, tally = Counter(), Counter()
    with (cache / (study + '.csv')).open() as f:
        for row in csv.DictReader(f):
            tally['feature_rows'] += 1
            level, run, name = dose(row['Condition']), row['Reference'], row['ProteinName']
            if run in run_map and run_map[run] != (level, row['Run']):
                raise ValueError('Run reference has inconsistent condition or identifier')
            run_map[run] = (level, row['Run'])
            if 'DECOY_' in name:
                tally['decoy_rows'] += 1
                continue
            if token in name:
                original[level].add(name)
            intensity = float(row['Intensity'])
            if not math.isfinite(intensity) or intensity <= 0:
                tally['nonpositive_or_nonfinite_rows'] += 1
                continue
            target = TAGGED.fullmatch(name)
            if target:
                accession = target[1]
                if accession not in truth:
                    raise ValueError(f'Unmapped tagged single target {accession}')
                support[level, accession].add(run)
            elif 'ups' in name.lower():
                anomalies[level, name, run] += 1
    levels = sorted({v[0] for v in run_map.values()})
    assert len(run_map) == len({v[1] for v in run_map.values()}) == 3 * len(levels)
    assert all(sum(v[0] == l for v in run_map.values()) == 3 for l in levels)
    return levels, support, original, anomalies, tally, token


def tsv(path, rows, keys):
    with path.open('w', newline='') as dest:
        writer = csv.DictWriter(dest, keys.split(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data-dir', type=Path, default=Path('cache'))
    parser.add_argument('--out', type=Path, default=Path('run'))
    args = parser.parse_args()
    inputs(args.data_dir)
    forms = recipes(args.data_dir / 'ups1dat.pdf')
    targets = set.union(*forms.values())
    cover, counts, details, exceptions, inputs_used = [], [], [], [], []
    matched = {}
    for study in STUDIES:
        levels, hits, notebook, anomalies, tally, token = read_study(args.data_dir, study, targets)
        for (l, name, run), n in sorted(anomalies.items()):
            exceptions.append(dict(study=study, level=l, protein_group=name, run=run, features=n))
        strict = {target for (l, target), runs in hits.items() if runs}
        inputs_used.append(dict(study=study, feature_rows=tally['feature_rows'], decoy_rows=tally['decoy_rows'],
            nonpositive_or_nonfinite=tally['nonpositive_or_nonfinite_rows'], runs=3 * len(levels),
            notebook_token=token, notebook_union=len(set.union(*notebook.values())),
            updated_union=len(strict & forms['updated']), previous_union=len(strict & forms['previous'])))
        for l in levels:
            for a in sorted(targets):
                runs = sorted(hits.get((l, a), set()))
                details.append(dict(study=study, level=l, accession=a, updated=int(a in forms['updated']),
                               previous=int(a in forms['previous']), n_runs=len(runs), runs=','.join(runs) or '-'))
            strict_names = {a for a in forms['updated'] if hits.get((l, a))}
            counts.append(dict(study=study, level=l, notebook_groups=len(notebook[l]),
                               updated_targets=len(strict_names), difference=len(notebook[l])-len(strict_names)))
        for low, high in itertools.combinations(levels, 2):
            if high != 2 * low:
                continue
            for recipe, truth in forms.items():
                for k in [1, 2, 3]:
                    eligible = {a for a in truth if min(len(hits.get((low,a), [])), len(hits.get((high,a), []))) >= k}
                    cover.append(dict(study=study, low=low, high=high, recipe=recipe, min_runs=k,
                                      eligible=len(eligible), total=48, can_reach_65pct=int(len(eligible) >= 32)))
                    if (low, high) == (25, 50):
                        matched[study, recipe, k] = eligible
    overlap = []
    for recipe, k in itertools.product(forms, [1,2,3]):
        first, second = (matched[s, recipe, k] for s in STUDIES)
        overlap.append(dict(recipe=recipe, min_runs=k, shared=len(first & second),
            only_PXD001819=','.join(sorted(first - second)) or '-', only_PXD002099=','.join(sorted(second - first)) or '-',
            neither=','.join(sorted(forms[recipe] - first - second)) or '-'))
    args.out.mkdir(parents=True, exist_ok=True)
    for name, rows, keys in [
        ('inputs', inputs_used, 'study feature_rows decoy_rows nonpositive_or_nonfinite runs notebook_token notebook_union updated_union previous_union'),
        ('dose_counts', counts, 'study level notebook_groups updated_targets difference'),
        ('support', details, 'study level accession updated previous n_runs runs'),
        ('coverage', cover, 'study low high recipe min_runs eligible total can_reach_65pct'),
        ('overlap_25_50', overlap, 'recipe min_runs shared only_PXD001819 only_PXD002099 neither'),
        ('name_matches_outside_standard', exceptions, 'study level protein_group run features')]:
        tsv(args.out / (name+'.tsv'), rows, keys)


if __name__ == '__main__':
    main()
