"""Check prespecified cells and report paired full-block endpoints."""
import json
from pathlib import Path
from statistics import mean
from scipy.stats import binomtest

HERE=Path(__file__).resolve().parent


def paired(wrong, arm):
    base=[int(w[0]>0) for w in wrong]
    compare=[int(w[arm]>0) for w in wrong]
    improved=sum(a and not b for a,b in zip(base,compare))
    worsened=sum(b and not a for a,b in zip(base,compare))
    p=binomtest(improved,improved+worsened,.5).pvalue if improved+worsened else 1.0
    rates={}
    for name,counts in zip(("baseline","candidate"),(base,compare)):
        ci=binomtest(sum(counts),len(counts)).proportion_ci(confidence_level=.95,method="exact")
        rates[name]=[float(ci.low),float(ci.high)]
    return dict(shots=len(base),baseline=sum(base),candidate=sum(compare),
                improved=improved,worsened=worsened,
                absolute_rate_reduction=mean(base)-mean(compare),paired_exact_two_sided_p=p,
                individual_binomial_95_intervals=rates)


def adjust(rows):
    ordered=sorted(rows,key=lambda r:r["matched"]["paired_exact_two_sided_p"])
    last=0.
    for i,r in enumerate(ordered):
        last=max(last,min(1.,(len(ordered)-i)*r["matched"]["paired_exact_two_sided_p"]))
        r["matched"]["holm_adjusted_primary_p"]=last


def summary(root, *, three=False):
    rows=[]
    seeds=set()
    hashes=set()
    for t in (5,6):
        for basis in ("X","Z"):
            for p in (.0015,.008):
                data=json.loads((root/f"T{t}-{basis}-{p:g}.json").read_bytes())
                assert (data["period"],data["basis"],data["p"],data["rounds"])==(t,basis,p,4)
                columns=["marginal","one_herald","three_heralds","permuted_three_heralds"] if three else ["marginal","one_herald","permuted_herald"]
                assert data["columns"]==columns
                assert len(data["banks"])==2 and data["model"]["max_marginal_error"]<1e-12
                assert (data["n"],data["k"])==({5:(1375,279),6:(1650,334)}[t])
                wrong=[]
                banks=[]
                offsets=[711000000,809000000] if three else [501000000,603000000]
                for bank,offset in zip(data["banks"],offsets):
                    tag=1000*t+100*int(basis=="Z")+(1 if p==.0015 else 2)
                    assert offset+tag==bank["seed"] and bank["seed"] not in seeds
                    seeds.add(bank["seed"])
                    for name in ("detector_sha256","terminal_sha256","selected_sha256"):
                        assert len(bank[name])==64 and bank[name] not in hashes
                        hashes.add(bank[name])
                    vals=bank["wrong_logicals"]
                    assert len(vals)==bank["shots"]==((160 if three else 64) if p==.0015 else 16)
                    assert all(len(w)==len(columns) and all(type(v) is int and 0<=v<=data["k"] for v in w) for w in vals)
                    wrong.extend(vals)
                    banks.append(dict(seed=bank["seed"],failures=[sum(w[j]>0 for w in vals) for j in range(len(columns))]))
                result=dict(period=t,basis=basis,n=data["n"],k=data["k"],p=p,banks=banks,
                            matched=paired(wrong,2 if three else 1),permuted=paired(wrong,3 if three else 2),
                            mean_wrong_bits=[mean(w[j] for w in wrong) for j in range(len(columns))])
                if three:
                    assert data["model"]["joint_to_native_marginal_max_error"]<1e-12
                    assert data["model"]["recovered_one_herald_max_error"]<1e-10
                    result["single"]=paired(wrong,1)
                rows.append(result)
    adjust([r for r in rows if r["p"]==.0015])
    return dict(prespecified_primary_cells=4,physical_shots=sum(r["matched"]["shots"] for r in rows),cells=rows)


def replicate_summary(root):
    rows=[]
    for basis in ("X","Z"):
        data=json.loads((root/f"{basis}.json").read_bytes())
        assert (data["period"],data["n"],data["k"],data["p"],data["rounds"],data["basis"])==(5,1375,279,.0015,4,basis)
        assert data["columns"]==["marginal","one_herald","three_heralds","permuted_three_heralds"]
        assert len(data["banks"])==2
        rowscore=[]
        banks=[]
        for b,offs in zip(data["banks"],(901000000,971000000)):
            assert b["seed"]==offs+5001+100*int(basis=="Z")
            assert b["shots"]==len(b["wrong_logicals"])==128
            assert all(len(w)==4 and all(type(v) is int and 0<=v<=279 for v in w) for w in b["wrong_logicals"])
            rowscore.extend(b["wrong_logicals"])
            banks.append(dict(seed=b["seed"],failures=[sum(w[j]>0 for w in b["wrong_logicals"]) for j in range(4)]))
        rows.append(dict(period=5,basis=basis,n=1375,k=279,p=.0015,banks=banks,matched=paired(rowscore,2),
                         single=paired(rowscore,1),permuted=paired(rowscore,3),
                         mean_wrong_bits=[mean(w[j] for w in rowscore) for j in range(4)]))
    adjust(rows)
    return dict(prespecified_primary_cells=2,physical_shots=512,cells=rows)


if __name__=="__main__":
    for three in (False, True):
        result=summary(HERE/("three-cells" if three else "cells"),three=three)
        (HERE/("three-results.json" if three else "results.json")).write_text(json.dumps(result,indent=2)+"\n")
        for r in result["cells"]:
            m=r["matched"]
            print("three" if three else "one",r["period"],r["basis"],r["p"],m["shots"],m["baseline"],
                  m["candidate"],r["permuted"]["candidate"],m["improved"],m["worsened"],
                  m.get("holm_adjusted_primary_p","control"))
    rep=replicate_summary(HERE/"replication")
    (HERE/"replication-results.json").write_text(json.dumps(rep,indent=2)+"\n")
    for r in rep["cells"]:
        m=r["matched"]
        print("replication",r["basis"],m["baseline"],m["candidate"],m["improved"],m["worsened"],m["holm_adjusted_primary_p"])
