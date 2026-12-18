"""Small-order closure for arbitrary decorations on one parity of the cut path."""
from pathlib import Path
from runpy import run_path
import json

root=Path(__file__).resolve().parent
lib=run_path(str(root.parent/"density"/"path_density.py"))


def words(n):
    if n==0:
        yield ""
        return
    for word in words(n-1):
        yield word+"L"
        if not word.endswith("R"):
            yield word+"R"


def canonical(m,word):
    reverse=word[::-1]
    if reverse[2*m]!="L":
        return True
    return word<=reverse


def check_small():
    certfile=root/"alternating_joints_small.json"
    saved=json.loads(certfile.read_bytes()) if certfile.exists() else {}
    missing=[]
    used=set()
    for m in range(1,6):
        count=0
        for word in words(4*m):
            if word[2*m]!="L" or not canonical(m,word):
                continue
            for trial in (word,word[::-1]):
                graph=lib["ordinary"](m,1,trial) if m>=2 else None
                if graph:
                    try:lib["audit"](graph,word)
                    except ValueError:continue
                    break
            else:
                if word not in saved:
                    missing.append(word)
                    continue
                lib["audit"](saved[word],word)
                used.add(word)
            count+=1
        print(m,count,flush=True)
    if set(saved)!=used:raise ValueError("unused small certificate")
    return missing


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    missing=check_small()
    print("unresolved",missing)
    if missing:raise SystemExit(1)
    from random import Random
    rng=Random(4102)
    count=0
    for m in (6,7,12,60,101,256):
        for rate in (0.0,0.05,0.2,0.5,0.85):
            for _ in range(12):
                word=""
                while len(word)<4*m:
                    choose_r=len(word)!=2*m and not word.endswith("R") and rng.random()<rate
                    word+="R" if choose_r else "L"
                graph=lib["ordinary"](m,1,word)
                if graph is None:raise ValueError((m,word))
                lib["audit"](graph,word)
                count+=1
    print(count,"large examples with unrestricted left runs")
