"""Construct compact integer trees certifying the cycle claims for the quotient graphs."""
import json
from pathlib import Path
from random import Random
from itertools import permutations
from collections import Counter
from census import classes,graph
from lift import constraints
import sys

HERE=Path(__file__).parent

def find(cycles,thetas,seed,maxdepth=5,limit=200):
    rng=Random(seed)
    ti=list(range(len(thetas)));rng.shuffle(ti)
    cs=set(cycles); idx={c:i for i,c in enumerate(cycles)}
    ti.sort(key=lambda i:-len(cs.intersection(thetas[i])))
    remaining=limit
    def visit(known,depth):
        nonlocal remaining
        good=known&cs
        if good:return -1-idx[min(good)]
        remaining-=1
        if depth==maxdepth or remaining<0:return None
        cache={}
        best=-1
        for i in ti:
            tr=thetas[i]
            if any(w in known for w in tr):continue
            for w in tr:
                if w not in cache:cache[w]= w in cs or any(abs(v+w) in cs or abs(v-w) in cs for v in known)
            score=sum(cache[w] for w in tr)
            if score>best:
                best=score;branch=i
            if best==3:break
        if best<0:return None
        children=[]
        for w in thetas[branch]:
            nk=known|{abs(v+w) for v in known}|{abs(v-w) for v in known}
            ch=visit(nk,depth+1)
            if ch is None:return None
            children.append(ch)
        return [branch,*children]
    return visit({0},0)

def census(d):
    reps=classes(d)
    output=HERE/f'certificates-{d}.json'
    states=json.loads(output.read_text()) if output.exists() else [None]*len(reps)
    for i,(lab,weight) in enumerate(reps):
        if states[i] is not None:continue
        c,t=constraints(graph(d,lab))
        tree=None
        for trial in range(20):
            tree=find(c,t,500*i+trial,maxdepth=5+trial//7)
            if tree is not None:break
        if tree is None:print('UNRESOLVED',i,lab,len(c),len(t),flush=True)
        else:
            states[i]=dict(labels=lab,multiplicity=weight,cycles=len(c),thetas=len(t),proof=tree)
            if i%10==0:print('certified',i,flush=True)
        output.write_text(json.dumps(states,separators=(',',':'))+'\n')

if __name__=='__main__':census(int(sys.argv[1]))
