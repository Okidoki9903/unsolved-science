"""Decode optional-high packages directly from the symbolic seed and slot positions."""
import json
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,seed,extremal,need,skeleton


def export():
    src=json.loads((HERE/'ordered-four.json').read_bytes())
    entries=json.loads((HERE/'prefix-packs.json').read_bytes())
    lines=set()
    for res in entries:
        name,o,b,c=res['task'];w=6-o-b-c;rec=src[res['src']]
        old,lab,R,U,V=seed((name,o,b,c),rec)
        W=-lab[w]
        need(R%4<2 and min(U,V,W)>max(x for tri in old for x in tri if x>=0),'ordinary source')
        head=res['head'];h=len(head);Q=[tuple(x) for x in head]+[(2*h+x,2*h+y) for x,y in extremal(R+h+1)] if res.get("bulk",True) else [tuple(x) for x in head]
        p=len(Q);need(res['p']==p,'package order')
        need(sorted(q for t in Q for q in t)==list(range(1,2*p+1)) and sorted(y-x for x,y in Q)==list(range(R+1,R+p+1)),'prefix matching')
        need((R+p)%4<2,'ordinary enlarged seed')
        choices=res['plan'];allentries=[i for l in choices for i in l]
        need(len(allentries)==len(set(allentries)) and all(0<=i<p for i in allentries),'owner selection')
        occ=[]
        for u,iv in zip((U,V,W),choices):occ.extend(u-q for i in iv for q in Q[i])
        need(len(occ)==len(set(occ)),'cross-center low labels')
        count=[len(a) for a in choices];need(count==res['quota'],'declared capacity')
        cuts=[{q for q in t if q<4} for t in skeleton(name)]
        for perm in permutations(range(4)):
            if all({perm[q] for q in t} in cuts for t in cuts):
                lines.add((name,perm[o],perm[b],perm[c],perm[w],3*(R+p)+1,*count))
    (HERE/'boxes.txt').write_text('\n'.join(' '.join(map(str,row)) for row in sorted(lines))+'\n',encoding='ascii')
    print('witnesses',len(entries),'named boxes',len(lines))
