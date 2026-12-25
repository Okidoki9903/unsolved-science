"""Audit the complete design and compute paired full-block statistics (stdlib)."""
import argparse
import itertools
import json
import math
from pathlib import Path
from statistics import NormalDist

METHODS=["terminal","terminal_flags","physical_bp","physical_lsd"]


def wilson(failures, shots):
    z=NormalDist().inv_cdf(.975)
    p=failures/shots
    scale=1+z*z/shots
    mid=(p+z*z/(2*shots))/scale
    half=z/scale*math.sqrt(p*(1-p)/shots+z*z/(4*shots*shots))
    return [max(0.,mid-half),min(1.,mid+half)]


def paired(actual, candidate):
    table=[[0,0],[0,0]]
    for old,new in zip(actual,candidate,strict=True):
        table[int(old>0)][int(new>0)]+=1
    saved,lost=table[1][0],table[0][1]
    discordant=saved+lost
    two_sided=min(1.,sum(math.comb(discordant,i) for i in range(min(lost,saved)+1))*2/(2**discordant))
    return dict(table=table,saved=saved,harmed=lost,two_sided_exact_p=two_sided)


def summarize(cells,design):
    expected=set(itertools.product(design["periods"],design["bases"],design["probabilities"]))
    seen=set()
    result=[]
    for cell in sorted(cells,key=lambda c:(c["p"],c["period"],c["basis"])):
        t,b,p=key=cell["period"],cell["basis"],cell["p"]
        if key in seen or key not in expected: raise ValueError("repeated or unexpected cell")
        seen.add(key)
        pi=design["probabilities"].index(p)
        assert cell["rounds"]==design["rounds"] and cell["algorithms"]==METHODS
        assert len(cell["banks"])==len(design["bank_offsets"])
        total=[]; prefixes=[]; fallbacks=0
        per_bank=[]
        for bank,offset in zip(cell["banks"],design["bank_offsets"],strict=True):
            assert bank["seed"]==offset+1000*t+100*int(b=="Z")+pi
            assert bank["shots"]==design["shots_per_bank"][pi]
            assert bank["lsd_prefix"]==design["lsd_prefix_per_bank"][pi]
            scores=bank["wrong_bits"]
            assert len(bank["fallback"])==len(scores)==bank["shots"]
            for i,s in enumerate(scores):
                assert len(s)==3+int(i<bank["lsd_prefix"]) and all(isinstance(x,int) and 0<=x<=cell["k"] for x in s)
            total+=scores
            prefixes+=scores[:bank["lsd_prefix"]]
            fallbacks+=sum(bank["fallback"])
            per_bank.append([sum(s[j]>0 for s in scores if len(s)>j) for j in range(4)])
        methods={}
        for i,name in enumerate(METHODS):
            trials=total if i<3 else prefixes
            failures=sum(s[i]>0 for s in trials)
            methods[name]=dict(failures=failures,shots=len(trials),wilson_95=wilson(failures,len(trials)),
                               wrong_logical_bits=sum(s[i] for s in trials),logical_bits_evaluated=cell["k"]*len(trials))
        result.append(dict(period=t,n=cell["n"],k=cell["k"],basis=b,p=p,per_bank=per_bank,
                           methods=methods,physical_bp_residual_fallbacks=fallbacks,
                           flag_vs_physical_bp=paired([s[1] for s in total],[s[2] for s in total]),
                           flag_vs_lsd_prefix=paired([s[1] for s in prefixes],[s[3] for s in prefixes]),
                           physical_bp_vs_lsd_prefix=paired([s[2] for s in prefixes],[s[3] for s in prefixes])))
    assert seen==expected
    # Apply Holm only to the fixed family of primary comparisons.
    ranked=sorted(result,key=lambda r:r["flag_vs_physical_bp"]["two_sided_exact_p"])
    last=0.
    for i,r in enumerate(ranked):
        detail=r["flag_vs_physical_bp"]
        last=min(1.,max(last,(len(ranked)-i)*detail["two_sided_exact_p"]))
        detail["holm_p"]=last
    return result


def compact(cell):
    return {k:v for k,v in cell.items() if k!="elapsed_seconds"}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--results",type=Path,required=True)
    ap.add_argument("--design",type=Path,default=Path(__file__).with_name("design.json"))
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args()
    data=([json.loads(f.read_text()) for f in sorted(a.results.glob("T*.json"))] if a.results.is_dir()
          else json.loads(a.results.read_text()))
    a.out.write_text(json.dumps(summarize(data,json.loads(a.design.read_text())),indent=2)+"\n")
