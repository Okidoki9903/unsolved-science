"""Replay the ordinary construction for three jointly prescribed attachments."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from random import Random
import json


root=Path(__file__).resolve().parent
two=run_path(str(root/"two_joint_zero.py"))
support=two["base"]


def word_for(n,repeats):
    w=["L"]
    for i in range(1,n-1):
        w.append(w[-1] if i in repeats else ("R" if w[-1]=="L" else "L"))
    return "".join(w)


def small_candidate(m,residue,repeats):
    n=4*m+residue
    w=word_for(n,repeats)
    if m>=2:
        for trial in (w,w[::-1]):
            for turn in ((False,True) if residue==0 else (False,)):
                graph=(two["placed"](m,trial,turn) if residue==0 else support["ordinary"](m,1,trial))
                if graph:
                    try:
                        support["audit"](graph,w)
                    except ValueError:
                        continue
                    return graph
        if residue==0 and m%2 and m%3 and repeats[1:]==(m-1,3*m):
            graph=two["exceptional"](m,w)
            support["audit"](graph,w)
            return graph
    return None


def small():
    cert_path=root/"three_joint_zero_small.json"
    saved=json.loads(cert_path.read_bytes()) if cert_path.exists() else {}
    missing=[]
    totals=[0,0]
    used=set()
    for m in range(1,8):
        for residue in (0,1):
            n=4*m+residue
            for repeats in combinations(range(1,n-1),3):
                if repeats>tuple(n-1-t for t in reversed(repeats)):
                    continue
                key=",".join(map(str,(n,*repeats)))
                graph=small_candidate(m,residue,repeats)
                if graph is None:
                    if key not in saved:
                        missing.append(key)
                        continue
                    graph=saved[key]
                    used.add(key)
                support["audit"](graph,word_for(n,repeats))
                totals[residue]+=1
    if used!=set(saved):raise ValueError("unused small witnesses")
    return totals,missing


def safe(s):
    for i in range(2*s-2):
        if i==s-1:continue
        d=i+int(i>=s)
        a=max(0,(2*s-1-i-4+1)//2)
        b=s+1
        g=4*s-3-2*i
        if g>=a+2*s-2 and g<=2*s-d-a+b:return False
    return True


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    totals,missing=small()
    print("small literal counts",totals,"unresolved",missing,flush=True)
    if missing:raise SystemExit(1)
    if not all(safe(m) for m in range(8,31)):raise ValueError("small separation bound")
    rng=Random(3317)
    large=0
    for m in (8,11,19,44,83,202):
        n=4*m
        inputs=[tuple(sorted(rng.sample(range(1,n-1),3))) for _ in range(50)]
        if m%2 and m%3:
            inputs += [(a,m-1,3*m) for a in range(1,m-1)]
        for repeats in inputs:
            canonical=min(repeats,tuple(n-1-t for t in reversed(repeats)))
            graph=small_candidate(m,0,canonical)
            if not graph:raise ValueError((m,canonical))
            large+=1
    print("large literal cases",large)
