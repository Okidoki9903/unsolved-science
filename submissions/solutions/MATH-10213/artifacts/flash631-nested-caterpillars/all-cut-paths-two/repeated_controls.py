"""Controls with an early F collision in the repeated-center O'Keefe graph."""
from collections import Counter
from pathlib import Path
from runpy import run_path
from random import Random
import json
D=run_path(str(Path(__file__).parent/'direct.py'))
R=D['R']
audit=D['audit']
rng=Random(9912)
out=Counter()
for m in (100,101,120,168):
    c=2*m
    for j in range(m+1,4*m//3):
        # First F high hits late G high when j-1 physical moves contain 2m+1-j Ls.
        for direction in (0,1):
            seq=['R']*(4*m+1)
            seq[m+4]='L'
            block=list(range(2*m+2,2*m+2+j-1))
            if direction:block.reverse()
            for pos in block[:2*m+1-j]:seq[pos]='L'
            w=''.join(seq)
            graph,_,e,turn=R['okeefe_same'](m,w,True)
            if graph is None or e!=1:raise ValueError(m,j,'F-high')
            audit(m,graph,w)
            out['majority F-high']+=1
            if turn:
                out['F-high hit a G-high']+=1
                frame=R['FRAME'](R['okeefe_rows'](m),w)
                U=frame[-1][0]
                for i,(l,r,g,part) in enumerate(frame):
                    if part=='early' and l+g>U and graph[i][2]==r-g:
                        out['consequent early switch']+=1
    for a,b in ((1,0),(1,1),(2,2),(6,3),(m//3,m//3-1)):
        for _ in range(8):
            left=''.join(rng.choices('LR',weights=[1,9],k=c-a-1))
            right=''.join(rng.choices('LR',weights=[1,9],k=c-b-1))
            w=left+'R'+'L'*(a+b+1)+'R'+right
            graph,method=R['solve'](m,w)
            if graph is None:raise ValueError(m,a,b)
            audit(m,graph,w)
            out[str(method[0])]+=1
# Deliberate failure rejects a duplicated tip.
bad=list(graph)
i=7
bad[i]=(bad[i][0],bad[i][1],bad[i][1])
try:audit(m,bad,w)
except ValueError:out['rejected injected duplicate']=1
else:raise ValueError('negative control')
if min(out['F-high hit a G-high'],out['consequent early switch'])==0:raise ValueError(dict(out))
print(json.dumps(dict(out),indent=2))
