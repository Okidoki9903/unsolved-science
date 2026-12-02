"""Solver-free exhaustive check of the four-doubled-vane cases on the 36 bulk marks."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


HERE=Path(__file__).resolve().parent
TOOLS=run_path(str(HERE.parent/'mixed-windmills/check.py'))


def enumerate_groups():
    forms=TOOLS['bulk_forms']()
    marks=[(0,)*len(forms[0]),*forms]
    edge={}
    for i,mark in enumerate(forms,1):
        edge[mark]=edge[tuple(-x for x in mark)]=i
    signature={}
    for row in combinations(range(37),3):
        ds=[edge.get(tuple(x-y for x,y in zip(marks[i],marks[j]))) for i,j in combinations(row,2)]
        if None not in ds and len(set(ds))==3: signature[row]=tuple(sorted(ds))
    root=[r for r in signature if r[0]==0]
    pend=[r for r in signature if r[0]!=0]
    vans=[]
    for r in root:
        tips=set(r[1:])
        leaves=[(t,next(iter(tips.intersection(t)))) for t in pend if len(tips.intersection(t))==1]
        for (u,h),(v,k) in combinations(leaves,2):
            if set(u).intersection(v) != ({h} if h==k else set()): continue
            part=tuple(sorted((signature[r],signature[u],signature[v])))
            ds=set().union(*map(set,part))
            if len(ds)!=9: continue
            occupied=set(r[1:])|set(u)|set(v)
            assert len(occupied)==6
            vans.append((sum(1<<(x-1) for x in ds),sum(1<<(x-1) for x in occupied),part,int(h==k)))
    diffs=[0]*36
    verts=[0]*36
    for idx,(m,v,_,_) in enumerate(vans):
        bit=1<<idx
        for i in range(36):
            if m&(1<<i): diffs[i]|=bit
            if v&(1<<i): verts[i]|=bit
    compatible=[]
    for m,v,_,_ in vans:
        omit=0
        for i in range(36):
            if m&(1<<i): omit|=diffs[i]
            if v&(1<<i): omit|=verts[i]
        compatible.append(~omit)
    covers=defaultdict(set)
    raw=defaultdict(int)
    def visit(left,available,part,stacks):
        if not left:
            raw[stacks]+=1
            covers[stacks].add(tuple(sorted(part)))
            return
        opts=None
        for i in range(36):
            if not left&(1<<i): continue
            choices=available&diffs[i]
            if not choices: return
            if opts is None or opts.bit_count()>choices.bit_count(): opts=choices
        while opts:
            bit=opts&-opts
            opts-=bit
            idx=bit.bit_length()-1
            mask,_,rows,stack=vans[idx]
            visit(left^mask,available&compatible[idx],part+rows,stacks+stack)
    visit((1<<36)-1,(1<<len(vans))-1,(),0)
    return vans,raw,covers


if __name__=='__main__':
    vans,raw,covers=enumerate_groups()
    assert len(covers[4])==8 and not covers[4]&covers[0]
    assert all(not covers[i] for i in (1,2,3))
    saved=json.loads((HERE/'bulk-menu.json').read_text())['extreme_partitions']
    assert covers[4]=={tuple(tuple(t) for t in x['partition']) for x in saved}
    print(json.dumps({'possible_vane_placements':len(vans),'full_packings_by_stack_count':[raw[i] for i in range(5)],
                      'partitions_by_stack_count':[len(covers[i]) for i in range(5)]},indent=2))
