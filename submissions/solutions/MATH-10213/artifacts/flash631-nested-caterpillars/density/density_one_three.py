"""Verify the two traded hooked pairings and the complementary placement rule."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from random import Random
from runpy import run_path

HERE = Path(__file__).resolve().parent
support = run_path(str(HERE / "path_density.py"))
bang_parts = run_path(str(HERE.parent / "prescribed" / "prescribed_one.py"))["parts"]


def require(test, message):
    if not test:
        raise ValueError(message)


def okeefe(s):
    rows = [(12*s-2, 4*s-1, "A"), (12*s-4, 2*s-1, "K")]
    rows += [(12*s-3-i, 4*s-1-2*i, "regular") for i in range(2,s)]
    rows += [(11*s-3, 1, "unit")]
    rows += [(12*s-4-i, 4*s-1-2*i, "regular") for i in range(s+1,2*s-1)]
    rows += [(10*s-4, 4*s-3, "B"), (8*s-2, 4*s-2, "F")]
    return rows + [(8*s-2-j, 4*s-2-2*j, "late") for j in range(1,2*s-1)]


def bang(s):
    rows = [(12*s-2, 2, "A"), (12*s-5, 4*s-4, "B")]
    rows += [(12*s-4-i, 4*s-3-2*i, "regular") for i in range(2,s)]
    rows += [(11*s-4, 1, "unit")]
    rows += [(12*s-5-i, 4*s-3-2*i, "regular") for i in range(s+1,2*s-2)]
    rows += [(10*s-3, 4*s-3, "H"), (10*s-4, 4*s-5, "F"),
             (8*s, 4*s-1, "K"), (8*s-2, 4*s-2, "J")]
    rows += [(8*s-2-j, 4*s-4-2*j, "late") for j in range(1,2*s-3)]
    return rows + [(6*s-1, 2*s-3, "C")]


def inventories(s):
    n = 4*s-1
    m = s-1
    old = [(8*m+5,4*m+2), *((8*m+4-i,4*m+1-2*i) for i in range(1,m)),
           (7*m+4,1), *((7*m+3-i,2*m+1-2*i) for i in range(1,m)),
           (6*m+3,2*m+1), (6*m+2,4*m+1), *((4*m+2-i,4*m+2-2*i) for i in range(1,2*m+1))]
    old_o = {(q-g+1,q+1) for q,g in old}
    old_b = {(8*m+5-p-g,8*m+5-p) for p,g,_ in bang_parts(m)}
    trades = [
        (okeefe(s), old_o, {(4*s,8*s-2),(4*s-1,6*s-2)}, {(1,4*s-1),(6*s-2,8*s-3),(4*s,8*s-1)}),
        (bang(s), old_b, {(3,4*s-1),(2*s,2*s+2),(4*s,6*s-3),(4*s+1,8*s-4)},
         {(1,4*s-1),(2,4*s+1),(3,2*s),(2*s+2,6*s-3),(4*s,8*s-4),(8*s-3,8*s-1)})]
    for rows, original, removed, added in trades:
        pairs = [(width-n-gap,width-n) for width,gap,_ in rows]
        require(removed <= original and (original-removed)|added == set(pairs), "source pair trade")
        require(sorted(q-p for p,q in pairs) == list(range(1,n+1)), "short differences")
        require(sorted(v for pair in pairs for v in pair) == [*range(1,2*n),2*n+1], "position inventory")


def regular(s, word):
    x = lo = hi = 0
    for bit in word:
        x += 1 if bit == "L" else -1
        lo, hi = min(lo,x), max(hi,x)
    return 2*(hi-lo) <= s-16


def construct(s, word):
    """Return the prescribed graph, the successful rule to test, and its bound data."""
    w = support["orient"](word,2*s-1,"R")
    rows = support["frame"](okeefe(s),w)
    final_left = rows[-1][0]
    low_k = rows[1][0]+2*s-1
    if low_k > final_left:
        mode = "O'Keefe"
        tips = []
        for i,(left,right,gap,tag) in enumerate(rows):
            if tag == "unit":tip = left+1 if w[i]=="L" else right-1
            elif tag == "late":tip = right-gap
            elif tag == "regular" and (left+gap<=final_left or left+gap==low_k):tip = right-gap
            else:tip = left+gap
            tips.append(tip)
        distance = None
    else:
        w = support["orient"](word,2*s-1,"L")
        rows = support["frame"](bang(s),w)
        v = rows[2*s-1][0]
        terminal = rows[-1][1] - (2*s-3)
        first_high = rows[1][1] - (4*s-4)
        distance = terminal - first_high
        d = w.count("L")-(2*s-1)
        f,a,nu,k,t = (int(w[j]=="L") for j in (0,s,2*s-2,2*s,-1))
        require(d<=1+f-a-nu, "complementary cutoff")
        require(distance==d-f-3+a+k+2*t and distance<=1, "terminal difference")
        turn = distance==0
        if turn:
            require(t and rows[1][0]+4*s-4 == rows[-1][0]-1, "terminal skipped label")
        mode = "Bang turn" if turn else "Bang"
        tips = []
        for i,(left,right,gap,tag) in enumerate(rows):
            if tag=="A":tip = 2 if w[0]=="L" else 12*s-4
            elif tag=="unit":tip = left+1 if w[i]=="L" else right-1
            elif tag=="B":tip = left+gap if turn else right-gap
            elif tag=="regular":tip = left+gap if left+gap<=v+2*s-5 else right-gap
            elif tag in ("H","F","C"):tip = right-gap
            else:tip = left+gap
            tips.append(tip)
    triangles = [(l,r,tip) for (l,r,_,_),tip in zip(rows,tips)]
    if w[0]=="L":triangles = [tuple(12*s-2-x for x in tri) for tri in triangles]
    return triangles,w,mode,distance


def main():
    for s in range(3,1025):inventories(s)
    counts = Counter()
    rng = Random(63103)
    # Floors and ceilings for the last-right-endpoint estimate at small parameters.
    for s in range(27,43):
        for i in range(2,s):
            d = (2*s-1-i)//3
            b = (4*s-2)//3
            if 2*i+d<=2*s+1:
                require(i-d+b<2*s-6, "degree-six endpoint separation")
    def check(s,w):
        triangles,normalized,mode,distance = construct(s,w)
        try:support["audit"](triangles,normalized)
        except ValueError:
            if s>=20 and regular(s,w):raise
            counts["outside theorem and unresolved"]+=1
        else:
            counts[mode]+=1
            if s>=20 and regular(s,w):counts["regular audited"]+=1
            if distance==1:counts["terminal one above B"]+=1
    for bits in product("LR",repeat=13):
        check(4,''.join(bits[:7])+'L'+''.join(bits[7:]))
    for s in (20,50,401,623):
        for _ in range(64):
            check(s,''.join(rng.choices("LR",k=4*s-2)))
            check(s,''.join(rng.choice(("LR","RL")) for _ in range(2*s-1)))
    deterministic = Counter()
    for s in (9,15,26,27,42,105):
        length = 4*s-2
        for trial in range(24):
            k = (4*s-35)//3 if trial%2==0 else 2*s-18
            eligible = [i for i in range(1,length) if trial%2==0 or i!=2*s-1]
            repeats = set(rng.sample(eligible,k))
            word = ["L"]
            for i in range(1,length):
                word.append(word[-1] if i in repeats else ("R" if word[-1]=="L" else "L"))
            w = ''.join(word)
            for test_word in (w,w[::-1]):
                tri,oriented,_,_ = construct(s,test_word)
                try:support["audit"](tri,oriented)
                except ValueError:continue
                deterministic["prescribed joint loads"]+=1
                break
            else:raise ValueError(("joint load",s,k,w))
            if s>=27:
                letters = []
                while len(letters)<length:
                    bit = "R" if letters and letters[-1]=="L" else "L"
                    letters.extend([bit]*rng.choice((1,2)))
                tri,oriented,_,_ = construct(s,''.join(letters[:length]))
                support["audit"](tri,oriented)
                deterministic["degree six"]+=1
    require(counts["Bang turn"]>0 and counts["terminal one above B"]>0 and counts["regular audited"]>=128,
            "missing boundary control")
    print(json.dumps({"pairingsChecked":2044,"smallNormalizedWords":8192,"additionalWords":512,
                      "placements":dict(counts),"deterministic":dict(deterministic)},sort_keys=True))


if __name__=="__main__":main()
