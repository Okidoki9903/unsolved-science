"""Recheck the frozen two-minute case from public archives using SQLite."""

from hashlib import sha256
from pathlib import Path
import gzip
import json
import sqlite3

from audit import PROJECT, catalog, fetch


def main():
    saved = json.loads(Path(__file__).with_name('results.json').read_text())
    db = sqlite3.connect(':memory:')
    db.executescript('''
        CREATE TABLE raw (donor INTEGER, device TEXT, t NUMERIC, value NUMERIC, units TEXT, valid INTEGER);
    ''')
    owners, checksums = {}, []
    for record in catalog(2):
        if record['source_project'] != PROJECT or not record['metadata'].get('description', '').startswith('Nightscout entries data'):
            continue
        key = json.dumps(record['user'], sort_keys=True)
        donor = owners.setdefault(key, len(owners))
        archive = fetch(record['download_url'])
        checksums.append(sha256(archive).hexdigest())
        rows = json.loads(gzip.decompress(archive))
        db.executemany('INSERT INTO raw VALUES (?,?,?,?,?,?)', (
            (donor, r.get('device') or '', r.get('date'), r.get('sgv'), r.get('units') or '',
             int(r.get('isValid') not in (False, 'false', 'False')))
            for r in rows if r.get('type', 'sgv') == 'sgv' and isinstance(r.get('sgv'), (int, float))
        ))
    fingerprint = sha256(('\n'.join(sorted(checksums)) + '\n').encode()).hexdigest()
    if fingerprint != saved['public_file_census']['sha256_of_sorted_archive_sha256s_joined_by_newlines']:
        raise SystemExit('The public archive snapshot has changed. Reassess eligibility before comparison.')
    db.executescript('''
        CREATE TABLE samples AS
        WITH labels AS (
          SELECT donor,
                 CASE WHEN t >= 946684800000 THEN CAST(t AS INTEGER) ELSE CAST(t * 1000 AS INTEGER) END AS ms,
                 value, (lower(device) LIKE '%dexcom%') AS d,
                 (lower(device) LIKE '%libre%' OR lower(device) LIKE '%abbott%') AS l,
                 (lower(device) LIKE '%medtronic%' OR lower(device) LIKE '%enlite%' OR lower(device) LIKE '%guardian%') AS m
          FROM raw
          WHERE valid AND value BETWEEN 40 AND 400 AND value = CAST(value AS INTEGER)
            AND lower(replace(units,' ','')) IN ('','mg/dl','mgdl')
            AND ((t>=946684800000 AND t<2208988800000) OR (t>=946684800 AND t<2208988800))
        )
        SELECT donor, CASE WHEN d THEN 'Dexcom' WHEN l THEN 'Libre' ELSE 'Medtronic' END AS vendor,
               ms, min(value) AS value
        FROM labels WHERE d+l+m=1 GROUP BY donor,vendor,ms HAVING min(value)=max(value);
        CREATE UNIQUE INDEX streams ON samples(donor,vendor,ms);
        CREATE TABLE vendors AS SELECT DISTINCT donor,vendor FROM samples;
        CREATE TABLE combinations AS
        SELECT a.donor,a.vendor AS first,b.vendor AS second FROM vendors AS a
        JOIN vendors AS b ON a.donor=b.donor AND a.vendor<b.vendor;
        CREATE TABLE candidate AS
        SELECT c.donor,c.first,c.second,a.ms AS t,b.ms AS u,a.value AS x,b.value AS y
        FROM combinations AS c CROSS JOIN samples AS a CROSS JOIN samples AS b
        WHERE a.donor=c.donor AND a.vendor=c.first AND b.donor=c.donor AND b.vendor=c.second
          AND b.ms BETWEEN a.ms-120000 AND a.ms+120000;
    ''')
    cases = db.execute('SELECT count(*) FROM (SELECT DISTINCT donor, first, second FROM candidate)').fetchone()[0]
    assert cases == 1
    n, nx, ny, ordinary = db.execute('SELECT count(*),count(DISTINCT t),count(DISTINCT u),sum(abs(x-y)) FROM candidate').fetchone()
    assert n == nx == ny
    ranked = db.execute('''
        WITH a AS (SELECT x, row_number() OVER (ORDER BY x) AS k FROM candidate),
             b AS (SELECT y, row_number() OVER (ORDER BY y) AS k FROM candidate)
        SELECT sum(abs(x-y)) FROM a JOIN b USING(k);
    ''').fetchone()[0]
    primary = saved['same_person_distinct_manufacturer_cases'][0]['range_40_400']['by_maximum_clock_difference_seconds']['120']
    assert (n, ordinary, ranked) == (primary['pairs'], primary['sum_absolute_glucose_differences'],
                                      primary['minimum_sum_after_reassignment'])
    print(f'{n} disjoint two-minute candidate edges, chronological sum {ordinary}, sorted sum {ranked}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions execute.')
    main()
