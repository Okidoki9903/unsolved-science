"""Independent primary endpoint replay in SQLite, with checksum and decimal checks."""
import csv
from collections import Counter
from decimal import Decimal
import hashlib
import json
from math import isclose
from pathlib import Path
import sqlite3
import sys


def main():
    base=Path(sys.argv[1])
    here=Path(__file__).parent
    s=json.loads((here/'results.json').read_text())
    market=json.loads((here/'market-evidence.json').read_text())['products']
    db=sqlite3.connect(':memory:')
    db.execute('create table raw(drug text, site text, block real, decimal_block text)')
    for name,h in s['manifest'].items():
        assert hashlib.sha256((base/name).read_bytes()).hexdigest()==h
        if not name.endswith('.csv'):continue
        with (base/name).open(encoding='utf-8-sig') as f:
            for row in csv.DictReader(f):
                if row['drug'] in market and row['units']=='nM' and Decimal(row['conc'])==10000 and row['channel']=='hERG':
                    db.execute('insert into raw values(?,?,?,?)',(row['drug'],Path(name).stem.split('_')[0],float(row['block']),row['block']))
    db.execute('create view sites as select drug,site,avg(block) as mu,count(*) as n,min(block) as lo,max(block) as hi from raw group by drug,site having count(*)>=3')
    db.execute('create view pairs as select a.drug,a.site as left_lab,b.site as right_lab,(a.mu<20)!=(b.mu<20) as disagree,(a.hi<20 and b.lo>=20) or (b.hi<20 and a.lo>=20) as ranges_opposite, (a.mu<15 and b.mu>=25) or (b.mu<15 and a.mu>=25) as margin_disagree from sites a join sites b on a.drug=b.drug and a.site<b.site')
    data={r['drug']:r for r in map(json.loads,(here/'primary.jsonl').read_text().splitlines())}
    stats={}
    for drug,n,disagree,opp,margin in db.execute('select drug,count(*),sum(disagree),sum(ranges_opposite),sum(margin_disagree) from pairs group by drug'):
        assert data[drug]['discordant_pairs']==disagree and data[drug]['total_pairs']==n
        stats[drug]=dict(pairs=n,disagree=disagree,opposite_ranges=opp,five_point_margin=margin)
        for site,avg,count in db.execute('select site,mu,n from sites where drug=?',(drug,)):
            records=[Decimal(v[0]) for v in db.execute('select decimal_block from raw where drug=? and site=?',(drug,site))]
            exact=sum(records,Decimal(0))/count
            rec=data[drug]['sites'][site]
            assert count==rec['n'] and isclose(float(exact),rec['estimate'],abs_tol=1e-10)
            assert (exact<20)==rec['pass_gate']
    assert set(stats)==set(data)
    calls=Counter()
    for r in data.values():
        for case in r['held_out']:
            calls[str((case['predicted_mean']<20,case['actual']<20))]+=1
    out={'per_drug':stats,'predicted_pass_actual_pass_confusion':dict(calls)}
    (here/'audit-results.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('Decimal and SQL replay passed.',sum(v['opposite_ranges'] for v in stats.values()),'pairs with all readouts on opposite sides.',out['predicted_pass_actual_pass_confusion'])


if __name__=='__main__':main()
