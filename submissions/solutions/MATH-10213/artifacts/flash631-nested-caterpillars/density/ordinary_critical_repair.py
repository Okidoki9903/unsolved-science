"""Check the two-orientation repair of the critical ordinary Davies row."""
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path


root = Path(__file__).resolve().parent
old = run_path(str(root/"ordinary_density_one.py"))
audit, davies = old["audit"], old["davies"]



def repair(m, w):
    graph = old["davies_high"](m,w)
    idx = 2*m+1
    tip = graph[idx][2]
    if all(t != tip for _,_,t in graph[:idx]):
        return graph, "original"
    rows = old["frame"](davies["raw"](m),w)
    l,r,g,_ = rows[idx]
    low = l+g
    graph[idx] = (l,r,low)
    for j in range(idx+1,len(rows)):
        if graph[j][2] == low:
            l,r,g,_ = rows[j]
            graph[j] = (l,r,r-g)
            return graph, "late switch"
    return graph, "middle switch"


def critical(i, m, w):
    c = 2*m-1
    return w[i:c].count("R") == 2*m-2-2*i


def residual(m, w):
    c,i = 2*m-1,(2*m-1)//3
    return (m%3 == 0 and w[c-2:c+3] == "RLRLR"
            and all(critical(i,m,v) and v[i-1:i+1] == "LR" and
                    v[m-2:m] == "LL" for v in (w,w[::-1])))


def half_word_count(l):
    m = 3*l
    c,i = 2*m-1,(2*m-1)//3
    fixed = {i:"R",m-2:"L",m-1:"L",c-2:"R",c-1:"L"}
    free = [j for j in range(i,c) if j not in fixed]
    passed = 0
    for letters in product("LR",repeat=len(free)):
        half = ["L"]*c
        for j,b in fixed.items():half[j] = b
        for j,b in zip(free,letters):half[j] = b
        passed += critical(i,m,"".join(half))
    if len(free)!=4*l-5 or passed!=comb(4*l-5,2*l-2):
        raise ValueError("conditional suffix mass")
    return passed


def reverse_steps(m,w):
    c,i = 2*m-1,(2*m-1)//3
    start,jstar = c+2,2*m-2-i
    rev = w[::-1]
    if w[start:start+jstar].count("R")!=rev[i:c].count("R"):
        raise ValueError("reversed suffix count")
    if w[3*m]!=rev[m-2] or w[start+jstar]!=rev[i-1]:
        raise ValueError("reversed bonus or following move")
    rows = old["frame"](davies["raw"](m),w)
    u = rows[2*m][0]
    for j in range(jstar,jstar+4):
        left,right,gap,_ = rows[2*m+1+j]
        b = w[start:start+j].count("R")
        delta = int(j>=m and w[3*m]=="R")
        if left+gap-(u+4*m-1)!=2*m-j-b-delta:
            raise ValueError("literal late low")
        if left+gap==u+4*m-1 and right-gap!=u+4*m+3*j:
            raise ValueError("literal replacement high")


def sample_half(m, rng, hard):
    c,i = 2*m-1,(2*m-1)//3
    bits = rng.choices("LR",k=c)
    fixed = {c-1:"L",c-2:"R"}
    if m%3==0:
        fixed.update({m-2:"L",m-1:"L"})
        if hard:
            fixed.update({i-1:"L",i:"R"})
    elif m%3==1:
        fixed.update({i-1:"L",m-2:"L",m-1:"L"})
    elif bits[i-1]=="R":
        fixed.update({m-2:"L",m-1:"L"})
    elif bits[i-2]=="R":
        fixed.update({m-2:"R",m-1:"R"})
    else:
        fixed.update({m-2:bits[m-2],m-1:bits[m-1]})
    for h,v in fixed.items():
        bits[h]=v
    free = [h for h in range(i,c) if h not in fixed]
    nright=2*m-2-2*i-sum(v=="R" for h,v in fixed.items() if h>=i)
    rng.shuffle(free)
    for j,h in enumerate(free):
        bits[h]="R" if j<nright else "L"
    return "".join(bits)


def checked(m,w):
    for v in (w,w[::-1]):
        graph,kind = repair(m,v)
        try:
            audit(graph,v)
        except ValueError:
            continue
        return kind
    if m%3 or (old["typical"](m,w) and not residual(m,w)):
        raise ValueError(("unpredicted balanced-control miss",m))
    return "both failed"


if __name__ == "__main__":
    print("exact suffix counts", [half_word_count(l) for l in (3,4,5)])
    rng=Random(631316)
    for m in (54,55,56,501,502,503,1200,1201,1202):
        counts={}
        for j in range(60):
            w=sample_half(m,rng,j%2==0)+"R"+sample_half(m,rng,j%2==0)[::-1]
            i=(2*m-1)//3
            if not all(critical(i,m,v) for v in (w,w[::-1])):
                raise ValueError("conditional count")
            for v in (w,w[::-1]):reverse_steps(m,v)
            key=checked(m,w)
            counts[key]=counts.get(key,0)+1
        print(m,counts)
