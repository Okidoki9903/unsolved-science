"""Check the two exceptional high labels in the order-4s-1 construction."""
from pathlib import Path
from random import Random
from runpy import run_path

support = run_path(str(Path(__file__).with_name("path_density.py")))


def construct(s, word):
    word = support["orient"](word,2*s-1,"L")
    rows = [(12*s-2,4*s-1,"A")] + [
        (12*s-3-i,4*s-2-2*i,"B") for i in range(1,2*s-1)]
    rows += [(10*s-2,4*s-2,"H"),(8*s-2,2*s-1,"F")]
    rows += [(8*s-2-j,4*s-1-2*j-2*(j>=s),"late") for j in range(1,2*s-2)]
    rows += [(5*s,1,"C")]
    visits = support["frame"](rows,word)
    u = visits[2*s-1][0]
    b = word[2*s:-1].count("R")
    final_right = word[-1] == "R"
    cap = visits[-1][1] if final_right else visits[-1][0]
    forced = (u+8*s-1,cap) if final_right else (u+8*s-1,)
    if final_right and forced[0] == cap:
        return None, "coincident exceptional labels"
    if (min(forced) <= 8*s-1 or max(forced) >= visits[-2][1]-1 or u >= 2*s-1
            or (not final_right and not u+2*s < cap < u+6*s)):
        return None, "rail deviation"
    triples = []
    for left,right,gap,part in visits:
        if part == "B" and left+gap > u+2*s-1:
            private = right-gap
            if private in forced:
                return None, "forced early collision"
            if private >= visits[-2][1]-int(not final_right):
                return None, "rail deviation"
        elif part in ("A","H","F") or (part=="C" and not final_right):
            private = right-gap
        else:
            private = left+gap
        if not final_right and part == "late" and private == cap:
            return None, "final left collision"
        triples.append((left,right,private))
    if word[0] == "L":
        triples = [tuple(12*s-2-v for v in row) for row in triples]
    return triples, "labeled"


def crossing_test(s,word):
    word = support["orient"](word,2*s-1,"L")
    b = word[2*s:-1].count("R")
    moves = word[:2*s-1][::-1]
    height = 0
    for k,letter in enumerate(moves[:-1],1):
        height += 1+(letter=="L")
        i = 2*s-1-k
        if ((height==2*s-1 and 3*i<=2*s-2)
                or (word[-1]=="R" and height==s+1+b and 3*i<=3*s-4-b)):
            return True
    return False


def late_hit(s,word):
    word = support["orient"](word,2*s-1,"L")
    if word[-1] != "L":
        return False
    value = 0
    for letter in reversed(word[2*s:-1]):
        value += 1+(letter=="R")
        if value == s-2:
            return True
        if value > s-2:
            break
    return False


if __name__=="__main__":
    from collections import Counter
    rng = Random(20261202)
    for s in (20,50,100,200):
        totals = Counter()
        for _ in range(500):
            word = "".join(rng.choices("LR",k=4*s-2))
            triples,reason = construct(s,word)
            totals[reason] += 1
            if triples is not None:
                support["audit"](triples,word)
            if reason in ("labeled","forced early collision"):
                if crossing_test(s,word) != (reason=="forced early collision"):
                    raise ValueError(("crossing",s,word))
            if reason in ("labeled","final left collision"):
                if late_hit(s,word) != (reason=="final left collision"):
                    raise ValueError(("late candidate",s,word))
        print(s,dict(totals))
