"""Check that the positive-surplus Hilton wrapper preserves the original cactus."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
group = run_path(str(HERE/"group_audit.py"))
wrapper = run_path(str(HERE/"endpoint_absorption.py"))["build_with_absorption"]
wrapper.__globals__["build"] = group["build"]
require,threshold,arrange = (group[k] for k in ("require","threshold","arrange"))
score,captures,rejects = (group[k] for k in ("score_groups","captures","rejects"))


def two_deep_ends(s):
    hosts = 2+s
    parents = [0,1,*range(2,hosts)]
    left,right = hosts+1,hosts+2
    for j in range(6):
        next_child = hosts+2*len(parents)
        parents.extend((left,right))
        left,right = next_child+j%2,next_child+3-j%2
    parents.extend((left,0,0))
    return tuple(parents)


def main():
    counts = Counter()
    profiles = (((True,1),),((True,2),),((True,2),(False,1)),
                ((False,1),(True,3)),((True,31),))
    for i,profile in enumerate(profiles):
        q = sum(r for _,r in profile)
        deep = i in (2,3)
        s = 4 if deep else 0
        parents = two_deep_ends(s) if deep else (1,)
        for shift in range(2):
            m = threshold(q,len(parents)+1,s)+shift
            groups,t_sites = arrange(m,profile,deep,at_upper=bool(shift))
            if groups[0][0]==(m+3)//4:
                groups = tuple((a+2,r) for a,r in groups)
            sites = tuple(sorted((*t_sites,groups[-1][0]))) if deep else ()
            calls = []

            def choose(step, menu):
                calls.append(step)
                return menu[-1] if shift else menu[0]

            _,n = wrapper(m,2,parents,choose,sites=sites,groups=groups)
            rows = captures.pop().rows
            score([row[::-1] for row in rows[::-1]],2,parents,sites,groups,absorbed=True)
            require(calls==list(range(len(parents)+1)),"unexpected donor callback order")
            counts["graphs"] += 1
            counts["triangles"] += n
            counts["even group phase" if q%2==0 else "odd group phase"] += 1
            counts["two deep original ends"] += deep
            counts["mixed sides" if len(profile)>1 else "all left"] += 1
            counts["maximum group size"] = max(counts["maximum group size"],max(r for _,r in profile))
            if deep and shift==0:
                rejects(lambda: score(rows,2,(1,*parents[1:]),sites,groups,absorbed=True),
                        "wrong end continuation")
                rejects(lambda: score(rows,2,parents,sites,groups))
                counts["rejected physical graph controls"] += 2

    for e,profile in ((2,((False,1),)),(2,((False,2),)),(0,((True,1),))):
        q = sum(r for _,r in profile)
        m = threshold(q,1,0)
        groups,_ = arrange(m,profile,False,at_upper=True)
        direct = group["build"](m,e,(1,),groups=groups)
        expected = captures.pop().rows
        require(wrapper(m,e,(1,),groups=groups)==direct and captures.pop().rows==expected,
                "wrapper changed a direct case")
        counts["direct cases unchanged"] += 1

    m = threshold(1,2,0)
    m_lower = next(m+i for i in range(8) if ((m+i+3)//4)%2)
    for bad_size,parents,groups,message in (
        (m_lower,(0,),(((m_lower+3)//4,1),),"input outside endpoint absorption window"),
        (m,(0,),((m//2+1+(m//2)%2,1),),"input outside endpoint absorption window"),
        (m,(),((m//3|1,1),),"input outside endpoint absorption window"),
        (m-1,(0,),((m//3|1,1),),"input outside high-degree junction family"),
    ):
        rejects(lambda: wrapper(bad_size,2,parents,groups=groups),message)
        counts["rejected input controls"] += 1
    return {"source_sha256":{p:sha256((HERE/p).read_bytes()).hexdigest()
                             for p in ("endpoint_absorption.py","absorption_audit.py",
                                       "bridge.py","audit.py","group_audit.py","../terminal/check.py")},
            "counts":dict(counts)}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
