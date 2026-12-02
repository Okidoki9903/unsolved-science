"""Enumerate only the short words excluded by the last-right-endpoint inequality."""
from functools import lru_cache
from itertools import groupby
from pathlib import Path
import runpy

core=runpy.run_path(str(Path(__file__).with_name("prescribed_one.py")))
parts=core["parts"]


@lru_cache(None)
def words(size, left_count):
    if size==0:
        return ("",) if left_count==0 else ()
    if left_count<size//3 or left_count>size-size//3:
        return ()
    return tuple(s+w for s in "LR" for w in words(size-1,left_count-(s=="L"))
                 if not w.startswith(s+s))


def bad_words(m):
    for i,(p,g,role) in enumerate(parts(m)):
        if role!="early":continue
        drop_extra=(m>=i)
        for left_count in range((2*m-i)//3,2*m-i+1):
            if g<left_count+2*m-1:break
            b0=g-(2*m+2-p)+left_count
            bmax=(2*(2*m-1)+2)//3
            if b0>bmax:continue
            for mid in words(2*m-i,left_count):
                a=left_count+int(drop_extra and mid[m-i]=="L")
                if g<a+2*m-1:continue
                for b in range(max(0,g-(2*m+2-p)+a),bmax+1):
                    for tail in words(2*m-1,2*m-1-b):
                        suffix=mid+"L"+tail
                        if "LLL" in suffix or "RRR" in suffix:continue
                        for cnt in range(i+1):
                            for prefix in words(i,cnt):
                                w=prefix+suffix
                                if "LLL" not in w and "RRR" not in w:
                                    yield w


def match(m,w):
    if w[2*m]=="R":
        w=w.translate(str.maketrans("LR","RL"))
    L,R=0,12*m+3
    blocked=set()
    opts=[]
    intervals=[]
    for i,(p,g,_) in enumerate(parts(m)):
        width=12*m+4-p
        if i and w[i-1]=="L":L=R-width
        else:R=L+width
        blocked.update((L,R))
        opts.append((L+g,R-g))
        intervals.append((L,R))
    occupied={}
    def put(i,seen):
        for x in opts[i]:
            if x in blocked or x in seen:continue
            seen.add(x)
            if x not in occupied or put(occupied[x],seen):
                occupied[x]=i
                return True
        return False
    if all(put(i,set()) for i in range(4*m+1)):
        private={i:x for x,i in occupied.items()}
        return [(L,R,private[i]) for i,(L,R) in enumerate(intervals)]
    return None


if __name__=="__main__":
    import json
    certificates=json.loads(Path(__file__).with_name("prescribed_small.json").read_text(encoding="utf8"))
    core["audit"]([(0,1,3)],"")
    small={w for i in range(5) for w in words(4,i) if w.startswith("L")}
    assert small==set(certificates["1"])
    for w in small:core["audit"](certificates["1"][w],w)
    for m in range(2,13):
        exclusions=set(bad_words(m))
        fallback=certificates.get(str(m),{})
        unresolved=set()
        for w in exclusions:
            rows=match(m,w) or match(m,w[::-1])
            if rows is None:
                unresolved.add(w)
                rows=fallback[w]
            core["audit"](rows,w)
        if unresolved!=set(fallback):raise ValueError(("stale fallback",m))
        print(m,len(exclusions),len(unresolved),flush=True)
