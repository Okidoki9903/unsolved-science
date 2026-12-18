"""Attach two triangles at any joints, allowing the same joint twice, at order 4m."""
from pathlib import Path
from runpy import run_path
import json

base = run_path(str(Path(__file__).resolve().parent.parent/"density"/"path_density.py"))
small_rows = json.loads(Path(__file__).with_name("two_joint_zero_small.json").read_bytes())


def word_for(m,a,b):
    word = ["L"]
    for i in range(1,4*m-1):
        word.append(word[-1] if i in (a,b) else ("R" if word[-1]=="L" else "L"))
    return "".join(word)


def placed(m,word,turn):
    c = 2*m-1
    word = base["orient"](word,c,"L")
    rows = base["ordinary_rows"](m,0)
    if turn:
        width,_,role = rows[m-1]
        rows[m-1] = (width-1,1,role)
    visits = base["frame"](rows,word)
    middle_left = word[c-1]=="L"
    limit = visits[c+1][0]-1-int(middle_left)
    triangles = []
    for i,(left,right,gap,part) in enumerate(visits):
        if part=="early":
            p = left+gap if left+gap<=limit else right-gap
        elif part=="unit":
            if turn:
                p = left-1 if word[i-1]=="L" else right+1
            else:
                p = left+1 if word[i]=="L" else right-1
        elif part=="large" or (part=="middle" and not middle_left):
            p = right-gap
        else:
            p = left+gap
        if part=="middle" and not middle_left and any(p==q for _,_,q in triangles):
            return None
        triangles.append((left,right,p))
    return triangles


def exceptional(m,word):
    rows = [(12*m-i,4*m-2*i,"early") for i in range(2*m)]
    rows += [(10*m,4*m-1,"large"),(8*m-1,2*m-1,"middle")]
    rows += [(8*m-1-j,4*m-1-2*j-2*(j>=m),"late") for j in range(1,2*m-2)]
    visits = base["frame"](rows,base["orient"](word,2*m,"L")[:-1])
    cut = visits[2*m+1][0]
    core = [(l,r,r-g if part in ("large","middle") or (part=="early" and l+g>=cut) else l+g)
            for l,r,g,part in visits]
    p = core[-1][-1]
    return core+[(p,p-1,p+5*m)]


def solve(m,a,b):
    word = word_for(m,a,b)
    if m==1:
        return small_rows[f"{m},{a},{b}"]
    for oriented in (word,word[::-1]):
        for turn in (False,True):
            graph = placed(m,oriented,turn)
            if graph is None:
                continue
            if m<30:
                try:
                    base["audit"](graph,oriented)
                except ValueError:
                    continue
            return graph
    if m%2 and m%3 and (a,b)==(m-1,3*m):
        return exceptional(m,word)
    return small_rows.get(f"{m},{a},{b}")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    from random import Random
    rng = Random(317)
    small = 0
    pending = []
    for m in range(1,30):
        for a in range(1,2*m):
            for b in range(a+1,4*m-a):
                graph=solve(m,a,b)
                if graph is None:
                    pending.append((m,a,b))
                else:
                    base["audit"](graph,word_for(m,a,b))
                    small += 1
    print("small exact",small,"outstanding",pending,flush=True)
    if pending or small!=32509:
        raise ValueError("incomplete small-order census")
    repeats = 0
    for m in range(1,7):
        for j in range(1,2*m):
            runs=[1]*(4*m-2)
            runs[j-1]=3
            word="".join("LR"[i%2]*r for i,r in enumerate(runs))
            if m==1:
                base["audit"]([(0,15,1),(2,15,5),(3,15,7),(4,15,9),(4,13,6)],word)
            else:
                for v in (word,word[::-1]):
                    graph=base["ordinary"](m,1,v)
                    if graph is not None:
                        try:
                            base["audit"](graph,word)
                        except ValueError:
                            continue
                        break
                else:
                    raise ValueError(("repeated joint at odd order",m,j))
            repeats += 1
    print("small repeated joints in residue one",repeats)
    for m in (31,37,95,160,257):
        for _ in range(60):
            a=rng.randint(1,2*m-2)
            b=rng.randint(a+1,4*m-1-a)
            base["audit"](solve(m,a,b),word_for(m,a,b))
        if m%2 and m%3:
            base["audit"](exceptional(m,word_for(m,m-1,3*m)),word_for(m,m-1,3*m))
    print("large literal controls passed")
