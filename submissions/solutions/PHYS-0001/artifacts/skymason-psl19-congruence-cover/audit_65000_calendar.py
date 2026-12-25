"""Transfer the eight-layer calendar without running a noisy decoder."""
import json,collections
from pathlib import Path
n,N=64980,3420
H=json.loads(Path('screen/19-1/psl19-matrix-sparse.json').read_text())
C=json.loads(Path('calendar_8.json').read_text())['calendar']
assert len(C)==16 and all(len(set(ts))==8 and set(ts)==set(range(1,9)) for ts in C)
for r in C:
    s=sorted(r[:6]);assert r[6]<s[1] and r[7]>s[4]
cells=[set() for i in range(8)]
Zon=collections.defaultdict(list); Xrows=[]
for b in (0,1):
 for j,row in enumerate(H[b]):
    global_meter=b*8*N+j
    meter=n+global_meter;flag=n+16*N+global_meter
    times=C[b*8+j//N]
    for wire,t in zip(row+[flag,flag],times):
        assert meter not in cells[t-1] and wire not in cells[t-1]
        cells[t-1].update((meter,wire))
    if b==1:
     for wire,t in zip(row,times):Zon[wire].append((j,t))
    else:Xrows.append((row,times))
counts=collections.Counter()
for j,(row,ts) in enumerate(Xrows):
 for u,t in zip(row,ts):
    for k,z in Zon[u]:
      counts[j,k]^=int(t<z)
assert not any(counts.values())
assert len(cells[0])//2==16*N and all(len(g)==len(cells[0]) for g in cells)
cnot_data=16*N*6
r=dict(data=n,checks=16*N,ancillas=32*N,layers=8,checked_measuring_parities=len(counts),entangling_gates_per_layer=len(cells[0])//2,modeled_data_idles_four_rounds=4*(10*n-cnot_data))
Path('calendar-19-1-audit.json').write_text(json.dumps(r,indent=2)+'\n')
print(r)
