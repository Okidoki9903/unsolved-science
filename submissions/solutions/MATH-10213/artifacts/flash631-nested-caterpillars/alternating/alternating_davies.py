"""Two choices at the exceptional row of Davies's ordinary Skolem sequence."""
from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name("alternating_zero.py")))
audit = base["support"]["audit"]


def raw(m):
    rows = [(12*m, 1, "unit")]
    rows.extend((12*m-1-i, 4*m-1-2*i, "early") for i in range(1,m))
    rows.append((11*m-1, 4*m-1, "H"))
    rows.extend((12*m-1-i, 4*m-2*i, "early") for i in range(m+1,2*m))
    rows.extend(((10*m-1,4*m,"J"), (8*m,2*m,"F")))
    rows.extend((8*m-j-int(j>=m), 4*m-2*j-int(j>=m), "late") for j in range(1,2*m-1))
    return rows


def solve(m,w):
    if m<3 or len(w)!=4*m-1 or "RR" in w or w[2*m-1]!="R" or w[:2]!="LL" or w[-2:]!="LL":
        raise ValueError("outside repeated-end hypotheses")
    visits = base["support"]["frame"](raw(m),w)
    u = visits[2*m][0]
    triangles = []
    for l,r,g,kind in visits:
        if kind == "unit":
            p = 1
        elif kind == "early":
            p = l+g if l+g<=u+2*m-2 else r-g
        elif kind in ("H","J","F"):
            p = r-g
        else:
            p = l+g
        triangles.append((l,r,p))
    idx = 2*m+1
    f = triangles[idx][2]
    if all(p!=f for _,_,p in triangles[:idx]):
        return triangles,0
    l,r,g,_ = visits[idx]
    low = l+g
    triangles[idx] = (l,r,low)
    for h in range(idx+1,len(triangles)):
        if triangles[h][2] != low:
            continue
        l,r,g,_ = visits[h]
        high = r-g
        if any(p==high for _,_,p in triangles[:idx]):
            return None, "two collisions"
        triangles[h] = (l,r,high)
        return triangles,2
    return triangles,1


def repeats(w):
    return sum(a==b=="L" for a,b in zip(w,w[1:]))


def check(m,w):
    graph,status = solve(m,w)
    if graph:
        audit(graph,w)
    elif repeats(w[2*m+1:2*m+1+4*m//3-1])>=5:
        raise ValueError("inner-window guarantee failed")
    return status


if __name__=="__main__":
    small={}
    for m in (3,4,5,6):
        for w in base["short"]["words"](4*m-1):
            if w[:2]=="LL" and w[-2:]=="LL" and w[2*m-1]=="R":
                key=check(m,w)
                small[key]=small.get(key,0)+1
    print("exhaustive",small)
    rng=Random(771)
    large={}
    for m in (8,12,25,49,77,160,241):
        for rate in (0,0.25,0.5,0.8,0.95,1):
            for _ in range(12):
                w=[]
                for i in range(4*m-1):
                    if i==2*m-1:
                        letter="R"
                    elif i in (0,1,2*m-2,2*m,4*m-3,4*m-2):
                        letter="L"
                    else:
                        letter="R" if w[-1]=="L" and rng.random()<rate else "L"
                    w.append(letter)
                key=check(m,"".join(w))
                large[key]=large.get(key,0)+1
    print("large",large)
