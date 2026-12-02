"""Deterministic controls for relocation and the two-shift dispatch."""
from collections import Counter

from pathlib import Path
from random import Random
from runpy import run_path
import json
import sys

R = run_path(str(Path(__file__).with_name("relocated_two.py")))


def compressed(word,start,d):
    return word[:start]+word[start+d:]


def dispatch(m,word,*,hall=False):
    c = 2*m
    d = 12 if word[c+12]==word[c+13] else 13
    starts = {}
    for first in range(m-m//100,m+m//100-d):
        if word[first:first+d+1] == word[first]*(d+1):
            starts.setdefault(word[first],first)
    if len(starts)!=2:
        return None,d,"missing prescribed run",[]
    logs = []
    for start in starts.values():
        short = compressed(word,start,d)
        agreed = short[c]==short[c+1]
        for f in ("O",) if agreed else ("O","H"):
            graph, result = R["splice"](m,word,start,d,f,run_hall=hall)
            logs.append(result)
            if graph is not None:
                return graph,d,"pass",logs
    return None,d,"both runs failed",logs


def balanced(m,rng):
    return "".join("LR" if rng.getrandbits(1) else "RL" for _ in range(2*m))+"L"


def plant(m,word,d,mode):
    c = 2*m
    startL, startR = m-2*d-5, m+d+3
    planted = list(word)
    planted[startL:startL+d+1] = "L"*(d+1)
    planted[startR:startR+d+1] = "R"*(d+1)
    if mode == "agree12":
        planted[c+12:c+14] = "RR"
    elif mode == "agree13":
        planted[c+12:c+15] = "LRR"
    elif d == 12:
        # H can only be tested at d=12 independently of dispatch.
        planted[c+11:c+14] = "LRL"
    else:
        planted[c+12:c+15] = "LRL"
    return "".join(planted),(startL,startR)


def cases(full):
    rng = Random(10213)
    counts = Counter()
    representative = {}
    profiles = ((384,2),(1600,4),(4096,10),(6144,8)) if full else ((384,2),(4096,1))
    for m,repeats in profiles:
        for sequence in ("balanced","iid"):
            for _ in range(repeats):
                base = balanced(m,rng) if sequence=="balanced" else "".join(rng.choices("LR",k=4*m+1))
                for d,mode in ((12,"agree12"),(12,"isolated"),(13,"agree13"),(13,"isolated")):
                    word, starts = plant(m,base,d,mode)
                    regular = R["TABLE"]["regular"](m,word)
                    for family in ("O","H") if mode=="isolated" else ("O",):
                        R["inventory"](m,R["source_rows"](m,family))
                        for start in starts:
                            short = compressed(word,start,d)
                            if start+d>=2*m or start<=(2*m-1)//3:
                                raise ValueError("control deletions outside the comparison interval")
                            graph,result = R["splice"](m,word,start,d,family,run_hall=(m<=1600 or regular))
                            branch,status = result["branch"],result["status"]
                            counts[(branch,str(d),mode,status)] += 1
                            if result.get("hall") is not None:
                                counts[("Hall",branch,status,"deficient" if result["hall"] else "feasible")] += 1
                            if result.get("early_switches"):
                                counts[("switched early",branch)] += 1
                            if result.get("late_switches"):
                                counts[("switched late",branch)] += 1
                            if result.get("early_switches") and result.get("late_switches"):
                                counts[("two-stage switches",branch)] += 1
                            if "first_reflected" in result and graph:
                                counts[("reflection",branch,str(result["first_reflected"]))] += 1
                            if graph:
                                key = (str(d),branch)
                                representative.setdefault(key,(m,start))
                            if regular and status not in ("pass","core rejection"):
                                raise ValueError(("unexpected regular scope failure",m,d,mode,sequence,start,result))
                            if regular and mode!="isolated" and status!="pass":
                                raise ValueError(("agreed center failed",m,d,start,result))
                            if regular and mode=="isolated":
                                normalized=R["TABLE"]["base"]["orient"](short,2*m,"R")
                                if family=="O":
                                    predicted=R["TABLE"]["old_hit"](m,normalized) is not None
                                    if predicted != (status=="core rejection"):
                                        raise ValueError(("O obstruction does not match prefix",m,d,start,status))
                    if m>=4096 and (mode!="isolated" or d==13):
                        graph, selected, status, logs = dispatch(m,word)
                        counts[("dispatch",str(selected),mode,status)] += 1
                        if regular and status!="pass":
                            raise ValueError(("regular paired dispatch failure",m,mode,status,logs))
    return counts,representative


def both_rejected_control():
    m,d = 4095,13
    c,k = 2*m,(2*m-1)//3
    L,Rstart = m-30,m+8
    short = list(("LR"*(2*m+1))[:4*m+1-d])
    short[L:L+d+1] = "L"*(d+1)
    short[Rstart:Rstart+d+1] = "R"*(d+1)
    short[k-1],short[m-2],short[m] = "R","L","L"
    short[c-1:c+2] = "LRL"
    delta = k+3-short[k:c].count("R")
    for i in range(c-2,c-55,-1):
        if delta>0 and short[i]=="L":
            short[i] = "R"
            delta -= 1
        elif delta<0 and short[i]=="R":
            short[i] = "L"
            delta += 1
        if not delta:
            break
    short = "".join(short)
    original = short[:L] + "L"*d + short[L:]
    if delta or not R["TABLE"]["regular"](m,original):
        raise ValueError("both-rejected control is not regular")
    direct = []
    for f in ("O","H"):
        graph,evidence = R["splice"](m,original,L,d,f,run_hall=True)
        if graph is not None or evidence["status"]!="core rejection":
            raise ValueError("failed to plant both intended rule rejections")
        direct.append(evidence)
    rescue,actual,status,logs = dispatch(m,original, hall=True)
    if rescue is None or actual!=d or status!="pass" or len(logs)!=3:
        raise ValueError(("opposite run did not rescue both failures",actual,status,logs))
    no_run = "LR"*(2*m)+"L"
    if dispatch(m,no_run)[2]!="missing prescribed run":
        raise ValueError("alternating negative control has no prescribed run")
    broken = list(rescue)
    a,b,_ = broken[0]
    broken[0] = a,b,a
    try:
        R["graph_check"](m,original,broken)
    except ValueError:
        pass
    else:
        raise ValueError("corrupt block was accepted")
    return {"m":m,"d":d,"direct":[{**row,"hall": None if row["hall"] is None else len(row["hall"])}
                                  for row in direct],
            "dispatch_branches":[(row["branch"],row["status"]) for row in logs],
            "negative_controls":2}

if __name__=="__main__":
    if sys.argv[1:] not in ([],["--full"]):raise SystemExit("Use --full for the stress replay")
    counts, samples = cases(bool(sys.argv[1:]))
    if len(samples)!=8:raise ValueError("missing layout, graft side or deletion size")
    print(json.dumps({"counts":{" / ".join(k):v for k,v in sorted(counts.items())},
                      "representatives":{" / ".join(k):v for k,v in sorted(samples.items())},
                      "both_rejected_control":both_rejected_control()},indent=2))
