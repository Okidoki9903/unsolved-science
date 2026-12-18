"""Summarize the hand-coded critical-edition evidence and check the web edition."""

import argparse
import csv
import json
import string
from collections import Counter
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent


def check_edition_pages(directory):
    from lxml import html

    score = {}
    for number in range(65, 102):
        page = html.fromstring((directory / f'law{number}.html').read_bytes())
        assert page.findtext('.//title').strip().startswith(f'§ {number} - ')
        fields = {}
        for title in page.xpath('//*[@class="law-title"]'):
            category = ' '.join(title.text_content().split())
            body = title.getparent().xpath('.//*[@class="law-content"]')
            content = ' '.join(body[0].text_content().split()) if body else ''
            if category == 'Cuneiform' and body and body[0].xpath('.//img'):
                content = 'image'
            fields[category] = content
        assert set(fields) == {'Cuneiform', 'Transliteration', 'Normalization', 'Translation'}
        score[number] = fields
    gap = range(66, 100)
    editions = {name: [i for i in gap if score[i][name]]
                for name in ('Cuneiform', 'Transliteration', 'Normalization', 'Translation')}
    assert editions == {'Cuneiform': [], 'Transliteration': [66, 75],
                        'Normalization': [66, 75], 'Translation': [66, 75]}
    for number in (66, 75):
        assert score[number]['Transliteration'].startswith('šum-ma a-wi-lum ')
        assert score[number]['Normalization'].startswith('šumma awīlum ')
    assert score[100]['Transliteration'].startswith('|…')
    assert score[100]['Normalization'].startswith('šumma tamkārum ')
    return editions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ehammurabi-directory', type=Path,
                        help='optionally check archived law65.html through law101.html')
    args = parser.parse_args()
    with (DIRECTORY / 'gaps.csv').open(encoding='utf-8') as source:
        rows = list(csv.DictReader(source))
    assert [r['roth_id'] for r in rows] == list(string.ascii_lowercase) + ['aa', 'bb', 'cc']
    groups = {}
    for row in rows:
        groups.setdefault(row['prefix_coding'], []).append(row['roth_id'])
    assert {k: len(v) for k, v in groups.items()} == {'intact_match': 4, 'restored_match': 6,
                                                    'undetermined': 10, 'different_opening': 9}
    by_id = {row['roth_id']: row for row in rows}
    istanbul_only = [r['roth_id'] for r in rows if r['witnesses'] == 't']
    assert istanbul_only == list('hijklmnopqr')
    separate_entries = {(r['page'], r['locus']) for r in rows}
    assert len(separate_entries) == 26
    assert by_id['a']['borger'] == '66' and by_id['z']['borger'] == '75+e'
    result = {'edition_labels': len(rows), 'separately_printed_entries': len(separate_entries),
              'prefix_classes': groups,
              'witness_unit_counts': dict(Counter(w for r in rows for w in r['witnesses'].split('|'))),
              'units_where_roth_cites_only_istanbul_tablet': istanbul_only}
    if args.ehammurabi_directory:
        result['ehammurabi_text_fields_available_inside_numeric_gap'] = check_edition_pages(args.ehammurabi_directory)
        result['ehammurabi_match_to_roth'] = {'66': 'a', '75': 'z'}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
