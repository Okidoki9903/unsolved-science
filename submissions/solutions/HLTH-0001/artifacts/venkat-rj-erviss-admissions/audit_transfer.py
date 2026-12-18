"""Check every score and test invariance to removal of future releases."""
from collections import defaultdict
from datetime import date
import hashlib
import json
from math import isclose
from pathlib import Path
from random import Random
from statistics import mean
import sys
from transfer import HERE,LEVELS,MODELS,evaluate


def lock():
    for name,value in json.loads((HERE/'transfer-lock.json').read_text()).items():
        assert hashlib.sha256((HERE/name).read_bytes()).hexdigest()==value


def forecasts_at(rows,cutoff):
    return {(r['week'],r['country'],r['lag']):(
        r['issue'],r['training'],[(r['models'][m]['quantiles'],r['models'][m]['alarm']) for m in MODELS])
        for r in rows if r['issue']<=cutoff}


def block_interval(rows,other):
    # Sample synchronized, non-overlapping eight-calendar-week blocks with replacement.
    start=min(date.fromisoformat(r['week']) for r in rows)
    groups=defaultdict(list)
    for r in rows:
        block=(date.fromisoformat(r['week'])-start).days//56
        groups[block].append(r['models']['conditional']['wis']-r['models'][other]['wis'])
    block_totals=[(sum(g),len(g)) for g in groups.values()]
    rng=Random(143709)
    samples=[]
    for _ in range(2000):
        selected=rng.choices(block_totals,k=len(block_totals))
        samples.append(sum(x for x,n in selected)/sum(n for x,n in selected))
    samples.sort()
    return {'blocks':len(block_totals),'mean_delta':mean(x for g in groups.values() for x in g),
            'percentile_025':samples[49],'percentile_975':samples[1949]}


def audit(cohort):
    lock()
    src='vintages.jsonl' if cohort=='COVID19' else 'confirmation-vintages.jsonl'
    snaps=[json.loads(l) for l in (HERE/src).read_text().splitlines()]
    if cohort!='COVID19':snaps=[{**s,'data':s['data'][cohort]} for s in snaps]
    source={s['issue']:s['data'] for s in snaps}
    dest=HERE/'transfer-results'
    all_rows=[json.loads(l) for l in (dest/f'{cohort}-scores.jsonl').read_text().splitlines()]
    stats=json.loads((dest/f'{cohort}-summary.json').read_text())
    for r in all_rows:
        week=date.fromisoformat(r['week']).strftime('%G-W%V')
        obs=source[r['issue']].get(r['country'],{}).get(week)
        assert obs==r['first']
        if 'outcome' not in r:continue
        y=source[r['mature']][r['country']][week]
        assert y==r['outcome']
        d=(date.fromisoformat(r['mature'])-date.fromisoformat(r['initial'])).days
        assert 56<=d<=70
        for m in MODELS:
            item=r['models'][m]
            q=item['quantiles']
            pin=2/5*sum(max(p*(y-x),(p-1)*(y-x)) for p,x in zip(LEVELS,q))
            assert isclose(pin,item['wis'],abs_tol=1e-8,rel_tol=1e-10)
    for count in (54,87,111):
        prefix,_=evaluate(snaps[:count])
        day=snaps[count-1]['issue']
        assert forecasts_at(prefix,day)==forecasts_at(all_rows,day)
    initial=[r for r in all_rows if 'outcome' in r and r['lag']==0]
    def subset(rows):
        return {'n':len(rows),'wis':{m:mean(r['models'][m]['wis'] for r in rows) for m in MODELS}}
    rows_by_country=defaultdict(list)
    for r in initial:rows_by_country[r['country']].append(r)
    out=dict(score_rows=len(all_rows),prefix_lengths=[54,87,111],initial_present=subset([r for r in initial if r['first'] is not None]),
             initial_missing=subset([r for r in initial if r['first'] is None]) if any(r['first'] is None for r in initial) else None,
             zero_width=sum(abs(r['models']['conditional']['quantiles'][-1]-r['models']['conditional']['quantiles'][0])<1e-8 for r in initial),
             block_intervals={m:block_interval(initial,m) for m in MODELS[1:]},
             country_wins={m:sum(sum(r['models']['conditional']['wis']-r['models'][m]['wis'] for r in rs)<0 for rs in rows_by_country.values()) for m in MODELS[1:]})
    for m in MODELS:assert isclose(mean(r['models'][m]['wis'] for r in initial),stats['pooled'][m]['wis'])
    (dest/f'{cohort}-audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(cohort,'forecast prefixes and independent quantile scores passed',flush=True)


if __name__=='__main__':
    for c in sys.argv[1:]:audit(c)
