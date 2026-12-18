"""Literal checks for the bounded startup of the two-end theorem."""

from pathlib import Path
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
P=run_path(str(HERE/"portfolio.py"))


def tiny_pairings(n):
    near=n%4>=2
    slots=set(range(1,2*n+1))
    if near:
        slots.remove(2*n)
        slots.add(2*n+1)

    def choose(free,g,whole):
        if g==0:
            yield sorted(whole,reverse=True)
            return
        for p in sorted(free):
            q=p+g
            if q in free:
                yield from choose(free-{p,q},g-1,whole+[(n+q,g,"unused")])
    yield from choose(slots,n,[])


def tiny(n,a,b):
    w=P["word"](n,a,b)
    for table in tiny_pairings(n):
        for oriented,tail in ((w,b),(w[::-1],a)):
            for turn,cap in P["schedules"](n,table,tail):
                found=P["construct"](n,oriented,table,turn,cap)
                if found is not None:
                    return oriented,found
    return None


def main():
    saved={}
    counts={}
    for n in range(5,33):
        c=0
        for a in range(2,(n-1)//2+1):
            for b in range(a,n-a):
                w=P["word"](n,a,b)
                if n<8:
                    record=tiny(n,a,b)
                    if record is None:
                        raise ValueError("missing small pairing",n,a,b)
                    moves,graph=record
                    saved[f"{n},{a},{b}"]=[moves,graph]
                else:
                    recipe,graph=P["solve"](n,a,b)
                    if graph is None:
                        raise ValueError("missing finite fallback",n,a,b)
                    moves=w[::-1] if recipe[1] else w
                P["audit"](graph,moves)
                c+=1
        counts[n]=c
    print(json.dumps({"smallLiteral":len(saved),"finiteCases":sum(counts.values()),
                      "maximumOrder":32,"orders":counts}))
    literal = json.loads(json.dumps(saved))
    if literal != json.loads((HERE/"small.json").read_bytes()):
        raise ValueError("small-order witness bytes do not encode the regenerated labels")


if __name__=="__main__":
    main()
