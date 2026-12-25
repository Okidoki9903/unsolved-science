"""Full positive and negative ten-layer CNOT checks. Python 3.10+, standard library only."""
import argparse
import json
from pathlib import Path
from itertools import combinations
import re
import subprocess
import tempfile

# Row order is X0,X1,Z0,Z1. Positions are (V pair, Q pair for other-type 0,
# Q pair for other-type 1, flag word); one-based pair entries are (identity,shift).
FIXED=(
    ((1,8),(6,3),(5,9),"DADBDDADDB"),
    ((3,9),(8,1),(5,6),"DADBDDADDB"),
    ((2,10),(8,5),(3,6),"ADDBDDADBD"),
    ((5,6),(10,1),(8,3),"DADBDDADBD"),
)
MINIMUM_OPEN=(
    ((1,9),(3,5),(6,8),"DADBDDADDB"),
    ((2,10),(6,8),(3,5),"ADDBDDADBD"),
    ((3,6),(8,1),(10,5),"DADBDDADBD"),
    ((5,8),(10,3),(6,1),"DADBDDADBD"),
)


def local_test(word):
    """Independent physical one-/two-location catalogue for the spreading sector.

    Use CSS frame bits D1..D6 at indices 0..5 and the two flag indications at
    6..7. Gates have species and an elementary location number, so the test
    excludes two incompatible outcomes at the same two-qubit gate.
    """
    targets=[];nd=0
    for c in word:
        if c=="D":
            targets.append(nd);nd+=1
        else:
            targets.append(6 if c=="A" else 7)
    assert nd==6 and targets.count(6)==targets.count(7)==2
    suffix=0
    sites=[]
    for q in reversed(targets):
        one=1<<q
        # Three nonzero projected Pauli choices after this CNOT: S only,
        # target only, both. The zero projection has no effect.
        sites.append({suffix,one,suffix^one})
        suffix^=one
    # An idle S fault between interactions gives one of the same suffixes.
    # Isolated data and flag faults have the indicated terminal signatures.
    # Separate endpoint locations also allow a physical flag readout bit flip.
    sites.extend([{1<<q} for q in range(8)])
    def bad(v,f):
        weight=(v&63).bit_count()
        return v>>6==0 and min(weight,6-weight)>f
    if any(bad(v,1) for site in sites for v in site):
        return 1
    if any(bad(x^y,2) for a,b in combinations(sites,2) for x in a for y in b):
        return 2
    return 0


def local_classification():
    counts={0:0,1:0,2:0};valid=[]
    for flags in combinations(range(10),4):
        for first in combinations(flags,2):
            if flags[0] not in first:continue
            order="".join("A" if i in first else "B" if i in flags else "D" for i in range(10))
            cost=local_test(order)
            counts[cost]+=1
            if not cost:valid.append(order)
    assert counts[0]==4 and sum(counts.values())==630
    return counts,valid


def group_data(name):
    if name=="C7": return 7,lambda x,y:(x+y)%7,(1,2),(3,5)
    if name=="D8":
        def mul(x,y):
            a,b=divmod(x,2);c,d=divmod(y,2)
            return 2*((a+(-1 if b else 1)*c)%4)+(b^d)
        return 8,mul,(2,1),(3,2)
    if name=="Cayley550":
        def mul(x,y):
            a,t=divmod(x,10); b,u=divmod(y,10);e,r=divmod(a,11);f,s=divmod(b,11)
            return 10*(11*((e+f)%5)+(r+pow(3,e,11)*s)%11)+(t+u)%10
        return 550,mul,(119,249),(115,247)
    if name in ("Cayley2756","Cayley4422"):
        p,h,a,b=(53,52,(1113,1167),(159,213)) if name=="Cayley2756" else (67,66,(1541,2078),(67,872))
        def mul(x,y):
            e,r=divmod(x,p);f,s=divmod(y,p)
            return p*((e+f)%h)+(r+pow(2,e,p)*s)%p
        return p*h,mul,a,b
    raise ValueError(name)


def corner_mismatches(schedule):
    mismatches=[]
    for j in range(2):
        x=schedule[j]
        for i in range(2):
            z=schedule[2+i]
            for s in range(2):
                for t in range(2):
                    qtimes=(x[1+i][s],z[1+j][t])
                    vtimes=(x[0][t],z[0][s])
                    assert qtimes[0]!=qtimes[1] and vtimes[0]!=vtimes[1]
                    if (qtimes[0]<qtimes[1])!=(vtimes[0]<vtimes[1]):
                        mismatches.append([j,i,s,t])
    return mismatches


def check_full(name,schedule):
    m,mul,a,b=group_data(name)
    inv={v:next(i for i in range(m) if mul(v,i)==mul(i,v)==0) for v in (*a,*b)}
    layers=[[] for _ in range(10)]
    n=5*m;w=17*m
    expected=[{q} for q in range(w)]
    for kind,row in enumerate(schedule):
        v,qa,qb,word=row
        assert sorted(v+qa+qb)==[i+1 for i,c in enumerate(word) if c=="D"]
        mode,isx=kind%2,kind<2
        for g in range(m):
            meter=(5+kind)*m+g
            f1=(9+2*kind)*m+g
            for t,key in enumerate(word):
                if key!="D":
                    flag=f1+(key=="B")*m
                    gate=(meter,flag) if isx else (flag,meter)
                    layers[t].append(gate)
            if isx:
                sites=[(v[0],4*m+g),(v[1],4*m+mul(g,inv[b[mode]]))]
                for i,times in enumerate((qa,qb)):
                    block=(2*i+mode)*m
                    sites.extend(((times[0],block+g),(times[1],block+mul(a[i],g))))
            else:
                sites=[(v[0],4*m+g),(v[1],4*m+mul(inv[a[mode]],g))]
                for j,times in enumerate((qa,qb)):
                    block=(2*mode+j)*m
                    sites.extend(((times[0],block+g),(times[1],block+mul(g,b[j]))))
            assert len(set(q for _,q in sites))==6
            for t,q in sites:
                gate=(meter,q) if isx else (q,meter)
                layers[t-1].append(gate)
                control,target=gate
                expected[target].symmetric_difference_update({control})
    actual=[{q} for q in range(w)]
    for layer in layers:
        assert len(layer)==4*m and len({q for pair in layer for q in pair})==8*m
        for x,y in layer:
            actual[y].symmetric_difference_update(actual[x])
    cross=0
    for q,(f,e) in enumerate(zip(actual,expected)):
        diff=f^e
        if diff:
            assert 7*m<=q<9*m and all(5*m<=j<7*m for j in diff)
            cross+=len(diff)
    return {"n":n,"all_wires":w,"entangling_layers":10,"CNOTs":40*m,
            "interactions_per_layer":4*m,"idle_wire_ticks":90*m,
            "unwanted_X_ancilla_to_Z_ancilla_terms":cross}


def run():
    counts,valid=local_classification()
    broken=list(FIXED);v,q0,q1,wd=broken[0];broken[0]=(v,q0[::-1],q1,wd)
    result={"local_words_checked":sum(counts.values()),"valid_flag_words":valid,
            "invalid_already_at_one_physical_fault":counts[1],"additional_invalid_at_two":counts[2],
            "calendars":{}}
    for name,pat in (("fixed",FIXED),("min_open",MINIMUM_OPEN),("negative_Q00_swap",broken)):
        assert all(r[3] in valid for r in pat)
        invalid=corner_mismatches(pat)
        assert len(invalid)==(2 if name.startswith("negative") else 0)
        entry={"rows":[[list(r[0]),list(r[1]),list(r[2]),r[3]] for r in pat],
               "corner_mismatches":invalid,"groups":{}}
        for key in ("C7","D8","Cayley550","Cayley2756","Cayley4422"):
            report=check_full(key,pat)
            assert report["unwanted_X_ancilla_to_Z_ancilla_terms"]==len(invalid)*(report["n"]//5)
            entry["groups"][key]=report
        result["calendars"][name]=entry
    return result


def interpret(text):
    header=re.search(r"V assignments (\d+); yielding a valid schedule (\d+)",text)
    total=re.search(r"total counted (\d+) labelled (\d+)",text)
    bins={int(cost):[int(raw),int(labelled)] for cost,raw,labelled in
          re.findall(r"flag-open idle count (\d+) counted (\d+) labelled (\d+)",text)}
    witness=[]
    for word,vs,q0,q1 in re.findall(r"^([ABD]{10}) V (\d+,\d+) Q (\d+,\d+) Q (\d+,\d+)$",text,re.M):
        witness.append(tuple(tuple(map(int,g.split(","))) for g in (vs,q0,q1))+(word,))
    assert tuple(witness)==MINIMUM_OPEN
    assert not corner_mismatches(witness)
    return {"V_assignments":int(header[1]),"feasible_V_assignments":int(header[2]),
            "counted_calendars":int(total[1]),"labelled_calendars":int(total[2]),
            "histogram_cost_to_counted_and_labelled":bins}


def reproduce():
    cases=run()
    directory=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="calendar-count-") as temp:
        binary=str(Path(temp)/"count_calendar")
        subprocess.run(["c++","-std=c++20","-O3",str(directory/"count_calendar.cpp"),
                        "-o",binary],check=True)
        orbit=interpret(subprocess.check_output([binary],text=True))
        direct=interpret(subprocess.check_output([binary,"--all-labels"],text=True))
    assert orbit["labelled_calendars"]==direct["labelled_calendars"]==1114624
    assert orbit["feasible_V_assignments"]*64==direct["feasible_V_assignments"]
    assert orbit["V_assignments"]*64==direct["V_assignments"]==40320
    histogram={}
    for cost,(reduced,labelled) in orbit["histogram_cost_to_counted_and_labelled"].items():
        assert direct["histogram_cost_to_counted_and_labelled"][cost]==[labelled,labelled]
        histogram[str(cost)]=[reduced,labelled]
    result={
        "local_flag_words":{"examined":cases["local_words_checked"],
            "one_fault_violations":cases["invalid_already_at_one_physical_fault"],
            "additional_two_fault_violations":cases["additional_invalid_at_two"],
            "passing":cases["valid_flag_words"]},
        "label_conventions":"Row order X0, X1, Z0, Z1. Each row is V, Q-other-index-0, Q-other-index-1, flag word. Paired ticks are [untranslated, translated]; A denotes the first flag.",
        "fixed_calendar":cases["calendars"]["fixed"]["rows"],
        "minimum_open_calendar":cases["calendars"]["min_open"]["rows"],
        "negative_control":"Reverse the Q00 pair in the fixed X0 row.",
        "negative_corner_indices_j_i_s_t":cases["calendars"]["negative_Q00_swap"]["corner_mismatches"],
        "V_assignments_reduced_full":[orbit["V_assignments"],direct["V_assignments"]],
        "feasible_V_assignments_reduced_full":[orbit["feasible_V_assignments"],direct["feasible_V_assignments"]],
        "calendars_reduced_full":[orbit["counted_calendars"],direct["counted_calendars"]],
        "flag_idle_histogram_reduced_full":histogram,
        "group_column_order":["data_qubits","physical_width","CNOTs_per_round","idle_wire_ticks_in_CNOT_layers",
              "unwanted_terms_fixed","unwanted_terms_minimum_open","unwanted_terms_negative"],
        "full_transfer":{}}
    names=("fixed","min_open","negative_Q00_swap")
    for group,ref in cases["calendars"]["fixed"]["groups"].items():
        result["full_transfer"][group]=[
            ref[k] for k in ("n","all_wires","CNOTs","idle_wire_ticks")]+[
            cases["calendars"][name]["groups"][group]["unwanted_X_ancilla_to_Z_ancilla_terms"] for name in names]
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path)
    ap.add_argument("--verify",action="store_true",
                    help="also compare with the calendar_results.json beside this script")
    args=ap.parse_args()
    computed=reproduce()
    if args.out:
        args.out.write_text(json.dumps(computed,indent=2)+"\n")
    if args.verify:
        reference=json.loads(Path(__file__).with_name("calendar_results.json").read_text())
        if reference!=computed:
            raise SystemExit("Recomputed calendar enumeration or transfer control differs.")
        print("Verified 630 local words, 40,320 V assignments, 1,114,624 labelled calendars and 15 full Clifford controls.")
    elif not args.out:
        print(json.dumps(computed,indent=2))
