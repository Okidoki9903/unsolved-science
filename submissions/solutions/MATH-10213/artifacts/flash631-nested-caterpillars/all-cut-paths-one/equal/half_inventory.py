'''Exhaust the equal-center small cases using exact half-word counts.'''
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path
from time import perf_counter
import json

HERE = Path(__file__).resolve().parent
A = run_path(str(HERE / "arbitrary.py"))


def half_bank(m):
    groups = defaultdict(list)
    n = 2*m
    for letters in product("LR",repeat=n-1):
        word = "".join(letters)+"L"
        prefix = [0]
        for char in word:
            prefix.append(prefix[-1]+(char=="L"))
        count = prefix[-1]
        last_run = len(word)-len(word.rstrip("L"))
        forms = [int(word[m-1]=="L"),int(word[m]=="L")]
        bound = min(max((prefix[i]+i+2-b for i in range(m)
                         if 2*i+count+b-prefix[i]<=n),default=-1) for b in forms)
        if bound>count:
            mask = sum(1<<i for i,a in enumerate(word) if a=="R")
            groups[count,last_run,bound].append((word,mask,tuple(prefix)))
    return groups


def exact_inventory(m):
    c = 2*m
    blocks = half_bank(m)
    total_raw = 0
    stat = Counter()
    shapes = set()
    examples = set()

    @lru_cache(None)
    def requirement(half,d,count):
        word, _, prefix = half
        a = c-len(word.rstrip("L"))
        beta = int(word[m]=="R")
        u = c-prefix[-1]+beta
        early = []
        for i in range(c-1):
            if i == m:
                continue
            L = i-prefix[i]+(beta if i>m else 0)
            early.append((L+4*m-1-2*i,L+8*m+4+i-(i>m)))
        if a>d:
            options = ((),)
            tail = tuple(range(c-d,c))
        else:
            options = ((z,) for z in range(m+1,c-d+1))
            tail = tuple(range(c-d+1,c))
        possible = 0
        for extra in options:
            donors = extra+tail
            if min(donors)<m+1:
                raise ValueError("small donor outside proved geometric bands",m,a,d,donors)
            lows = {u+4*m-2*z for z in donors}
            highs = {u+8*m+2-z for z in donors}
            needed_highs = [high for low,high in early if low>u+2*m-2 or low in lows]
            if any(high in highs for high in needed_highs):
                continue
            final_width_gain = len(tail)+(extra==(c-d,))
            final_R = 8*m+2+4*m-count+beta+final_width_gain
            high = max(needed_highs,default=0)
            if high<final_R:
                return -1
            if high==final_R and extra and extra!=(c-d,):
                possible |= 1 << (c-1-d-extra[0])
        return possible

    for (nL,a,t),first in blocks.items():
        for (nR,d,s),second in blocks.items():
            count = nL+nR
            if count>min(t,s):
                continue
            total_raw += len(first)*len(second)
            if a<d:
                continue
            if a+d>m+1:
                raise ValueError("central run outside proved bound",m,a,d)
            for left in first:
                mask = requirement(left,d,count)
                if mask==-1:
                    chosen=second[0]
                    stat["four-frame failures repaired"] += len(second)
                else:
                    chosen = None
                    for right in second:
                        if not mask & right[1]:
                            back = requirement(right,a,count) if a==d else 0
                            if back!=-1 and not back & left[1]:
                                raise ValueError(("no donor",m,left[0],right[0]))
                        chosen = right
                        stat["four-frame failures repaired"] += 1
                if (a,d) not in shapes:
                    word = left[0]+chosen[0][::-1]
                    if A["CORE"]["original"](m,word) is not None:
                        raise ValueError("half-word failure test disagrees",m,word)
                    graph,recipe=A["constructive"](m,word,True)
                    if graph is None:
                        raise ValueError("literal graft failed",m,word)
                    shapes.add((a,d))
                    examples.add((a,d,recipe))
    stat["ordered profiles in the four-frame residual"] = total_raw
    stat["paired half-words before base failures"] = 1<<(4*m-2)
    stat["central run types checked literally"] = len(examples)
    return dict(stat)


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("lo",type=int,nargs="?",default=2)
    cli.add_argument("hi",type=int,nargs="?",default=8)
    args=cli.parse_args()
    for m in range(args.lo,args.hi+1):
        start=perf_counter()
        print(json.dumps({"m":m,"result":exact_inventory(m),
                          "seconds":round(perf_counter()-start,3)}),flush=True)
