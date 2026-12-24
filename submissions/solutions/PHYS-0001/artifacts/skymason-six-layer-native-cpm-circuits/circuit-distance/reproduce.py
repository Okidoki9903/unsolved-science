#!/usr/bin/env python3
"""Re-run the reported bounded searches and audit the idle-padding signature sets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from replay_dem import trace

a=argparse.ArgumentParser(description=__doc__)
a.add_argument('output',type=Path)
a.add_argument('binary',type=Path)
a.add_argument('--workers',type=int,default=1)
o=a.parse_args();p=o.output
cases=[(f'{n}-{b}-{s}',5 if (n,b,s)==('348-58-11','Z','serial') else 6)
       for n in ('348-58-11','372-62-11') for b in 'XZ' for s in ('six','serial')]

def run(job):
    name,bound=job
    q=subprocess.run([str(o.binary.resolve()),str(p/(name+'.txt')),str(bound),'--all-roots'],
                     check=True,capture_output=True,text=True)
    d=json.loads(q.stdout)
    assert d['rows']==d['roots'] and d['witness_rows']==[]
    print(name,d,flush=True)
    return {'case':name,**d}

for n in ('348-58-11','372-62-11'):
    for b in 'XZ':
        assert (p/f'{n}-{b}-six.txt').read_bytes()==(p/f'{n}-{b}-pad.txt').read_bytes()
with ThreadPoolExecutor(max_workers=o.workers) as ex: rows=list(ex.map(run,cases))
(p/'exhaustive.json').write_text(json.dumps(rows,indent=2)+'\n')

expected=json.loads(Path(__file__).with_name('replay-seven.json').read_text())
replays=[]
for w in expected:
    n,b,s=w['code'],w['basis'],w['schedule']
    replay=trace(n,b,s,p/f'{n}-{b}-{s}.txt',w['witness_rows'])
    assert replay==w
    replays.append(replay)
(p/'replay-seven.json').write_text(json.dumps(replays,indent=2)+'\n')
