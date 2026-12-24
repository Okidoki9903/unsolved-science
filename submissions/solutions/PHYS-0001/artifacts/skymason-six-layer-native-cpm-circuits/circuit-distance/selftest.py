#!/usr/bin/env python3
"""Cross-check the exact-search implementation against brute-force tiny models."""
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

rng=random.Random(635)
def nontrivial_quiet(records):
    d=l=0
    for x,y in records:d^=x;l^=y
    return d==0 and l!=0

checker=Path(sys.argv[1]).resolve()
with TemporaryDirectory() as directory:
    path=Path(directory)/'model.txt'
    for _ in range(150):
        data=list(dict.fromkeys((rng.randrange(1,1<<7),rng.randrange(4))
                                for _ in range(rng.randrange(3,18))))
        path.write_text(f'7 {len(data)}\n'+''.join(
            f'1 {l} {d.bit_count()} '+' '.join(str(j) for j in range(7) if d>>j&1)+'\n'
            for d,l in data))
        for w in range(1,7):
            q=subprocess.run([checker,path,str(w),'--all-roots'],capture_output=True,text=True)
            assert q.returncode in (0,10),q.stderr
            expected=any(nontrivial_quiet(c) for k in range(1,w+1) for c in combinations(data,k))
            ans=json.loads(q.stdout)['witness_rows']
            assert (q.returncode==10)==expected==bool(ans)
            if ans:
                assert len(ans)==len(set(ans))<=w and nontrivial_quiet([data[j] for j in ans])
print('900 bounded comparisons agreed with direct subset enumeration')
