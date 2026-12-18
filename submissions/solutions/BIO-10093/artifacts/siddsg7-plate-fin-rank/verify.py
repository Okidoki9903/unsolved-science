"""Audit plate-area and plate-base rank reversals from Saitta's workbook."""

import argparse
import hashlib
import itertools
import json
import math
import warnings
from collections import Counter
from pathlib import Path

import openpyxl

DIGEST = '3876465530bbac8d3a73d4cf22e6d8c61a654358a4c9c6e20347b0162d163fd2'
GREEN, BLUE = 11, 40


def workbook_records(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == DIGEST
    with warnings.catch_warnings(), path.open('rb') as source:
        warnings.filterwarnings('ignore', message='Unknown extension is not supported.*')
        sheets = openpyxl.load_workbook(source, data_only=True)
    records = []
    for sheet in sheets:
        headers = {cell.value: cell.column - 1 for cell in sheet[8]}
        for cells in sheet.iter_rows(min_row=9):
            morph = cells[headers['S. mjosi morph']].value
            if morph not in ('Wide', 'Tall'):
                continue
            identifier = cells[headers['Bone or specimen ID number.']]
            area = cells[headers['Surface area (cm2)']]
            base = cells[headers['Length of base (cm)']]
            assert all(isinstance(c.value, int) and c.value > 0 for c in (area, base))
            records.append({
                'plate': identifier.value.strip(), 'sheet': sheet.title, 'row': identifier.row,
                'morph': morph, 'two_face_area_cm2': area.value, 'base_cm': base.value,
                'green_outline': identifier.fill.fgColor.value == GREEN,
                'estimated_area': area.fill.fgColor.value == BLUE,
                'estimated_base': base.fill.fgColor.value == BLUE,
            })
    return records


def spans_order(pair, hidden_percent, base_percent):
    a, b = pair
    alo, ahi = sorted((a['two_face_area_cm2'], b['two_face_area_cm2']))
    blo, bhi = sorted((a['base_cm'], b['base_cm']))
    # Scale by two to incorporate independent rounding of half a unit.
    return ((2*ahi-1)*(100-hidden_percent) > (2*alo+1)*100
            and (2*bhi-1)*(100-base_percent) > (2*blo+1)*(100+base_percent))


def summarize(pairs):
    reversed_pairs = []
    counts = Counter()
    for a, b in pairs:
        size = a['two_face_area_cm2'] - b['two_face_area_cm2']
        base = a['base_cm'] - b['base_cm']
        if size*base < 0:
            reversed_pairs.append((a, b))
            counts['wide_larger_area' if size > 0 else 'tall_larger_area'] += 1
        elif size*base > 0:
            counts['same_direction'] += 1
        else:
            counts['one_or_more_ties'] += 1
    scenarios = [(0, 0), (5, 0), (10, 0), (20, 0), (10, 5), (10, 10), (20, 10)]
    return {
        'pairs': len(pairs),
        'rank_reversals': len(reversed_pairs),
        **dict(counts),
        'sensitivity': [{'maximum_hidden_percent': hidden, 'base_perturbation_percent': base,
                         'reversals_remaining_after_rounding': sum(spans_order(pair, hidden, base)
                                                                      for pair in reversed_pairs)}
                        for hidden, base in scenarios],
    }


def crossover(pair):
    a, b = pair
    aw, ab = a['two_face_area_cm2'], a['base_cm']
    bw, bb = b['two_face_area_cm2'], b['base_cm']

    def sign_at(depth):
        return ab*math.tanh(aw/(2*ab*depth)) - bb*math.tanh(bw/(2*bb*depth))

    assert (aw-bw)*(ab-bb) < 0
    lo, hi = 0.01, 100000.
    assert sign_at(lo)*sign_at(hi) < 0
    for _ in range(44):
        mid = (lo+hi)/2
        if sign_at(lo)*sign_at(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert sign_at(lo)*sign_at(hi) <= 0
    return [lo, hi]


def within_quarter(pair):
    areas = sorted(row['two_face_area_cm2'] for row in pair)
    return 4*areas[1] <= 5*areas[0]


def clean_outline(p):
    return p['green_outline'] and not (p['estimated_area'] or p['estimated_base'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workbook', type=Path)
    args = parser.parse_args()
    records = workbook_records(args.workbook)
    by_morph = {morph: [r for r in records if r['morph'] == morph] for morph in ('Wide', 'Tall')}
    assert [len(rows) for rows in by_morph.values()] == [20, 20]
    pairs = list(itertools.product(*by_morph.values()))
    green_pairs = [pair for pair in pairs if all(map(clean_outline, pair))]
    groups = {
        'all': summarize(pairs),
        'area_ratio_at_most_1.25': summarize([pair for pair in pairs if within_quarter(pair)]),
        'green_unestimated': summarize(green_pairs),
        'green_unestimated_area_ratio_at_most_1.25': summarize([pair for pair in green_pairs if within_quarter(pair)]),
    }
    assert [g['rank_reversals'] for g in groups.values()] == [33, 19, 12, 7]
    named = (
        ('JRDI 5ES-256', 'JRDI 5ES-237'),
        ('VFSMA 001; most anterior caudal plate on mount', 'SMA 0092; last caudal plate on mount'),
    )
    examples = []
    for wide, tall in named:
        pair, = [pair for pair in pairs if (pair[0]['plate'], pair[1]['plate']) == (wide, tall)]
        examples.append({'plates': pair, 'equal_area_base_rectangle_crossover_cm': crossover(pair)})
    maxima = {morph: max(rows, key=lambda row: row['two_face_area_cm2']) for morph, rows in by_morph.items()}
    print(json.dumps({'observed_plates': {k: len(v) for k, v in by_morph.items()},
                      'comparisons': groups, 'maximum_area_records': maxima, 'examples': examples}, indent=2))


if __name__ == '__main__':
    main()
