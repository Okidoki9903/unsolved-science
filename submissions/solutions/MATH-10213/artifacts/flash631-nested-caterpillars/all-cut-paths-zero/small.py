'''Small ordinary cases for the unrestricted cut-path construction.'''
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from runpy import run_path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
F=run_path(str(HERE/"finite.py"))
I=F["I"]
L=F["L"]
FLIP=F["FLIP"]

ORDER_FOUR={
    "LLL": [(0,5,6),(0,9,11),(0,7,10),(0,8,12)],
    "LLR": [(1,6,7),(0,7,10),(0,9,11),(0,8,12)],
    "LRL": [(0,12,3),(0,11,4),(1,11,9),(1,7,2)],
}


def critical_halves(m):
    c,i=2*m-1,(2*m-1)//3
    # The turned-middle proof handles an L at c-2 separately.
    fixed={i-1:"L",i:"R",m-2:"L",m-1:"L",c-2:"R",c-1:"L"}
    free=[r for r in range(i,c) if r not in fixed]
    need=2*m-2-2*i-sum(a=="R" and j>=i for j,a in fixed.items())
    for coords in combinations(free,need):
        half_tail=["L"]*c
        for j,a in fixed.items():
            half_tail[j]=a
        for j in coords:
            half_tail[j]="R"
        for before in product("LR",repeat=i-1):
            yield "".join(before)+"".join(half_tail[i-1:])


def tiny(m):
    stats=Counter()
    for suffix in product("LR",repeat=4*m-2):
        word="L"+"".join(suffix)
        twin=word[::-1]
        twin=twin if twin[0]=="L" else twin.translate(FLIP)
        if word>twin:
            continue
        if m==1:
            graph=ORDER_FOUR[word]
            I["AUDIT"](graph,word)
            stats["literal labels"]+=1
            continue
        graph=I["BASE"]["matching"](m,word)
        if graph is None:
            raise ValueError("tiny general frame failure",m,word)
        stats["full matching"]+=1
    return dict(stats)


def isolated_direct(m):
    c=2*m-1
    stats=Counter()
    for bits in product("LR",repeat=4*m-4):
        word="".join(bits[:c-1])+"LRL"+"".join(bits[c-1:])
        if word>word[::-1]:
            continue
        mode=I["solve"](m,word)
        if mode is None:
            raise ValueError("tiny isolated profile",m,word)
        stats[mode]+=1
    return dict(stats)


def isolated_critical(m):
    halves=sorted(critical_halves(m))
    stats=Counter()
    failures=[]
    for j,x in enumerate(halves):
        for y in halves[j:]:
            word=x+"R"+y[::-1]
            if not I["critical"](m,word):
                raise ValueError("bad critical half enumeration",m,word)
            found=False
            angles=(word,word[::-1])
            if m==9:
                angles=sorted(angles,key=lambda w:(w[m-3]!="L",w[m]!="L"))
            for oriented in angles:
                preferred=m-2 if oriented[m-3]=="L" else m-1
                for donor in dict.fromkeys((preferred,m-2,m-1,m,m+1,*range(1,2*m-1))):
                    graph,flips=L["isolated_repair"](m,oriented,donor)
                    if I["accepts"](graph,word):
                        found=True
                        stats[f"literal donor with {flips} switches"]+=1
                        break
                if found:
                    break
            if found:
                continue
            graph=I["BASE"]["matching"](m,word)
            if graph is not None:
                stats["full matching"]+=1
                continue
            failures.append(word)
    return len(halves),dict(stats),failures


if __name__=="__main__":
    for m in (1,2,3):
        print("tiny",m,tiny(m),flush=True)
    for m in (4,5):
        print("isolated full",m,isolated_direct(m),flush=True)
    for m in (6,9):
        start=perf_counter()
        halves,stats,fail=isolated_critical(m)
        print(json.dumps({"m":m,"halves":halves,"counts":stats,"failed":len(fail),
                          "sample":fail[:6],"seconds":round(perf_counter()-start,3)}),flush=True)
