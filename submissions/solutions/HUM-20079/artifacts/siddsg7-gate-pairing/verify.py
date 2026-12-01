"""Audit the printed Oxford pair list. Requires pdfplumber and the cited PDF."""

import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

import pdfplumber

SOURCE_SHA256 = 'e4bec5c2ae6b4881bcd4e10cc3f02e2314b31e5dfee48ee28835c40cdd2f83a2'
ALPHABET = 'אבגדהוזחטיכלמנסעפצקרשת'
FINAL_FORMS = str.maketrans('ךםןףץ', 'כמנפצ')
# The embedded font's Unicode layer misidentifies these glyphs. Widths are
# in ems. The replacements were checked against rasterized glyph shapes.
GLYPHS = {
    (' ', 0.491): 'ב',
    ('ב', 0.207): ' ',
    ('ב', 0.655): 'ש',
    ('א', 0.469): 'ר',
    ('י', 0.515): 'א',
    ('ר', 0.292): 'י',
    ('ﭏ', 0.476): 'אל',
}
# Independently read complete right-hand groups on Vat. ebr. 299, fol. 67r.
# Hashes encode contiguous normalized Hebrew letters in reading order.
VATICAN = {
    15: (13, '1a2610b2deab77abc21da4962a04f44762cb188e4a7e7f256919d802813246a5'),
    16: (15, 'c4c1ef3038a8d423ac14f52d25131e42fa6f4d25094e3ebfe7c612e6a6cf8c8c'),
    17: (17, 'b1772d634be16f4cd1c9776aac7991f115bf87d2e15eacb7f6b0f023d8b91e12'),
    19: (21, '286eebba7c49b875db0992c16306e7ab2f758b5860a97eedcd719ad5236d28f9'),
}


def extract_groups(pdf):
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == SOURCE_SHA256
    baselines = (392.3, 404.0, 415.7, 427.4, 439.1, 450.8, 462.5, 474.2, 485.9, 497.6)
    with pdfplumber.open(pdf) as src:
        chars = src.pages[91].chars  # p. 318, apparatus to line 104
    lines = []
    for baseline in baselines:
        line = [char for char in chars if abs(char['top'] - baseline) < 1.3]
        line.sort(key=lambda char: char['x0'], reverse=True)
        lines.append(''.join(GLYPHS.get((c['text'], round(c['adv'], 3)), c['text']) for c in line))
    left, opening, remainder = ' '.join(lines).partition('ואלו הן ')
    body, closing, tail = remainder.rpartition(' ת |')
    assert left.strip() and opening and closing and not tail.strip()
    groups = [''.join(group.split()) for group in body.split(':') if group.strip()]
    # The first colon contains two consecutive eleven-pair groups.
    assert len(groups[0]) == 44 and groups[0][:4] == 'אלבת' and groups[0][22:26] == 'אבגת'
    groups = [groups[0][:22], groups[0][22:], *groups[1:]]
    groups = [group.translate(FINAL_FORMS) for group in groups]
    assert all(group[0] == 'א' and len(group) % 2 == 0 for group in groups)
    assert set(''.join(groups)) == set(ALPHABET)
    return groups


def audit(groups):
    pairs = [group[i:i+2] for group in groups for i in range(0, len(group), 2)]
    counts = Counter(''.join(sorted(pair)) for pair in pairs)
    target = set(''.join(pair) for pair in itertools.combinations(ALPHABET, 2))
    coverage = 0
    for first, second in pairs:
        if first != second:
            lo, hi = sorted(map(ALPHABET.index, (first, second)))
            coverage |= 1 << (hi * (hi - 1) // 2 + lo)
    assert coverage.bit_count() == len(target & counts.keys())
    repeats = {pair: count for pair, count in counts.items() if pair[0] == pair[1]}
    return {
        'groups': len(groups),
        'groups_with_all_22_letters': sum(len(set(group)) == 22 for group in groups),
        'group_lengths_in_pairs': [len(group) // 2 for group in groups],
        'pair_slots': len(pairs),
        'distinct_pairs_of_two_different_letters': coverage.bit_count(),
        'absent_pairs_of_two_different_letters': len(target - counts.keys()),
        'self_pairs': repeats,
        'repeated_slots_beyond_first_occurrence': len(pairs) - len(counts),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tarbiz_pdf', type=Path)
    args = parser.parse_args()
    groups = extract_groups(args.tarbiz_pdf)
    results = audit(groups)
    assert (results['groups'], results['pair_slots']) == (29, 318)
    assert results['group_lengths_in_pairs'] == [11] * 6 + [10] + [11] * 22
    assert (results['distinct_pairs_of_two_different_letters'], results['absent_pairs_of_two_different_letters']) == (216, 15)
    assert results['self_pairs'] == {'ממ': 1}
    assert [group[:2] for group in groups[5:11]] == [group[:2] for group in groups[11:17]]
    results['vatican_folio_67r_right_group_matches'] = {}
    for line, (index, wanted) in VATICAN.items():
        actual = hashlib.sha256(groups[index - 1].encode()).hexdigest()
        assert actual == wanted, (line, index, actual)
        results['vatican_folio_67r_right_group_matches'][str(line)] = index
    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
