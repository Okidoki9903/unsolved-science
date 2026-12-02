"""Words and test cases for arbitrary opposite-parity fan sites."""

from itertools import combinations
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
P=run_path(str(HERE/"portfolio.py"))


def as_word(cuts,i,j,a,b):
    return "".join(("R" if loc%2 else "L")*(a if loc==i else b if loc==j else 1)
                   for loc in range(cuts))


def solve(word):
    n=len(word)+1
    for name,table in P["pair_tables"](n).items():
        for oriented in (word,word[::-1]):
            for turn,_ in P["schedules"](n,table,0):
                graph=P["construct"](n,oriented,table,turn,())
                if graph:
                    return name
    return "unresolved"


def finite(n):
    for cuts in range(3,n-2):
        total=n+1-cuts
        for i,j in combinations(range(cuts),2):
            if (j-i)%2==0 or (i==0 and j==cuts-1):
                continue
            for a in range(2,total-1):
                b=total-a
                item=(i,j,a,b)
                reverse=(cuts-1-j,cuts-1-i,b,a)
                if item<=reverse:
                    yield cuts,*item


def sampled(n,rng,count):
    marked=set()
    while len(marked)<count:
        cuts=rng.randint(3,n-3)
        i,j=sorted(rng.sample(range(cuts),2))
        if (j-i)%2==0 or (i==0 and j==cuts-1):
            continue
        total=n+1-cuts
        a=rng.randint(2,total-2)
        b=total-a
        item=min((i,j,a,b),(cuts-1-j,cuts-1-i,b,a))
        marked.add((cuts,*item))
    yield from sorted(marked)
