"""Exact count controls and literal replays for prescribed cut degrees."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path
import json

C = run_path(str(Path(__file__).with_name("construct.py")))
FLIP = str.maketrans("LR","RL")


def require(truth, message):
    if not truth:
        raise ValueError(message)


def set_count(word, lo, hi, letter, target, first):
    pending = target-word[lo:hi].count(letter)
    other = "R" if letter=="L" else "L"
    for i in range(hi-1,first-1,-1):
        if pending > 0 and word[i]==other:
            word[i] = letter
            pending -= 1
        elif pending < 0 and word[i]==letter:
            word[i] = other
            pending += 1
        if not pending:
            return
    require(not pending,"could not plant the exact critical count")


def forced_layouts():
    stats = Counter()
    examples = {}
    for reverse in (False,True):
        m = 18000 if reverse else 17400
        c,k = 2*m,(2*m-1)//3
        C["SINGLE"]["inventory"](m,C["SINGLE"]["source_rows"](m,"O"))
        C["SINGLE"]["inventory"](m,C["SINGLE"]["source_rows"](m,"H"))
        for d in (12,13):
            for family in ("O","H"):
                seed = "LLRR"*m+"L"
                word = list(seed[::-1].translate(FLIP) if reverse else seed)
                word[c+d-1:c+d+2] = "RLR"
                # Physical L counts as R after the central normalization.
                target = k-30 if family=="O" else k+32
                set_count(word,k,c+d-1,"L",target,c+d-200)
                word = "".join(word)
                require(C["SINGLE"]["TABLE"]["regular"](m,word),"irregular forced control")
                for side,color in (("high","L"),("low","R")):
                    competing = C["select_sites"](m,word,color,d,True)
                    graph,evidence = C["construct"](m,word,competing,family)
                    name = family+"-"+side
                    require(graph is not None and evidence["branch"]==name,"missing forced branch")
                    require(len(set(evidence["anchors"]))==d,"constant graft anchors")
                    require(len(set(evidence["donor_rows"]))==d,"donor row reused")
                    if name=="H-high":
                        require(len({a%3 for a in evidence["anchors"]})==1,"mixed anchor residues")
                        j = {i-2*m-2 for i in evidence["donor_rows"]}
                        require(len({x%3 for x in j})==1 and (4*m+2+min(j))%3!=0,"invalid donor residue")
                    stats[(name,"cases")]+=1
                    for event in ("tip_rejections","late_switches","early_switches"):
                        stats[(name,event)]+=evidence[event]
                    stats[(name,"reflect "+str(evidence["reflected"]))]+=1
                    examples[f"{name} d={d} reverse={reverse}"] = evidence
    for name in ("O-high","O-low","H-high","H-low"):
        require(stats[(name,"reflect True")]==stats[(name,"reflect False")]==2,"incomplete hook-orientation coverage")
    return stats,examples


def multisets():
    definitions = [(17600,2,8),(26000,3,6),(40001,5,0)]
    stats = Counter()
    details = []
    for m,r,changes in definitions:
        p,remainder = divmod(4*m+1,r)
        lengths = [r]*p
        if remainder:
            lengths[-1] += remainder
        for j in range(changes):
            lengths[j] -= 1
            lengths[p//2+j] += 1
        E = sum(abs(v-r) for v in lengths)
        require(sum(lengths)==4*m+1 and E<=2*changes+r-1,"invalid near-uniform multiset")
        for rev in (False,True):
            word = C["word_from_runs"](lengths[::-1] if rev else lengths)
            require(all(sum(1 for _ in C["run_sites"](word,m,c))>=39 for c in "LR"),
                    "insufficient repeat runs in the control window")
            graph,logs = C["dispatch"](m,word)
            require(graph is not None,"near-uniform multiset rejected")
            require(max(lengths)<14,"control accidentally supports a single-joint relocation")
            stats[logs[-1]["branch"]]+=1
            details.append({"m":m,"r":r,"E":E,"runs":p,"reverse":rev,"branches":[l["branch"] for l in logs]})
    return stats,details


def second_run_and_adverse():
    m,d = 18000,13
    k,c=(2*m-1)//3,2*m
    word=list("LLRR"*m+"L")
    word[c+12:c+15]="LRL"
    word[k-1]="R"
    word[m-2+d]=word[m+d]="L"
    set_count(word,k,c+d-1,"R",k+3,c+d-150)
    word="".join(word)
    require(C["SINGLE"]["TABLE"]["regular"](m,word),"irregular second-choice control")
    graph,logs = C["dispatch"](m,word)
    require(graph is not None and len(logs)>=3,"the opposite color was not needed or did not rescue the word")
    require(logs[0]["blocked"]==[k] and logs[1]["blocked"]==[k-1],"wrong planted double rejection")
    sites = list(C["run_sites"](word,m,"R"))[:d]
    try:
        C["construct"](m,word,sites,"H")
    except ValueError as error:
        require(str(error)=="high Hilton rails require a common residue",str(error))
    else:
        raise ValueError("accepted incompatible Hilton rails")
    invalid = sites[:]
    invalid[1]=invalid[0]
    try:
        C["construct"](m,word,invalid,"O")
    except ValueError as error:
        require("distinct starts" in str(error),str(error))
    else:
        raise ValueError("accepted duplicate sites")
    no_repeat = "LR"*(2*m)+"L"
    require(C["dispatch"](m,no_repeat)==(None,[]),"accepted a word without relocation sites")
    corrupt = graph[:]
    x,y,_=corrupt[0]
    corrupt[0]=(x,y,x)
    try:
        C["SINGLE"]["graph_check"](m,word,corrupt)
    except ValueError:
        pass
    else:
        raise ValueError("accepted corrupt triangle")
    return {"m":m,"first_blocked":[logs[0]["blocked"],logs[1]["blocked"]],
            "attempted":[log["branch"] for log in logs],"negative_controls":4}


def ordered_count(lengths):
    counts = Counter(lengths)
    p = len(lengths)
    ordered = factorial(p)//prod(factorial(v) for v in counts.values())
    palindromes = (factorial(p//2)//prod(factorial(v//2) for v in counts.values())
                   if sum(v%2 for v in counts.values())<=1 else 0)
    return ordered,(ordered+palindromes)//2


def finite_counts():
    totals = Counter()
    for lengths in ((2,), (2,2), (1,1,2,2,4), (1,2,2,2,3,4), (1,1,2,3,3,4,4)):
        p,N = len(lengths),sum(lengths)
        r = 2
        E = sum(abs(x-r) for x in lengths)
        ordered = Counter()
        signs = defaultdict(Counter)
        for perm in permutations(range(p)):
            seq = tuple(lengths[i] for i in perm)
            ordered[seq]+=1
            pairs = list(zip(seq[::2],seq[1::2]))
            conditioning = tuple(tuple(sorted(pair)) for pair in pairs),seq[2*len(pairs):]
            signs[conditioning][tuple(a>b for a,b in pairs if a!=b)]+=1
            S,walk = 0,0
            for t,x in enumerate(seq,1):
                S+=x
                walk+=x if t%2 else -x
                require(abs(walk)<=r+E and abs(S*p-t*N)<=2*E*p,"near-uniform prefix estimate")
                totals["deterministic prefix checks"]+=1
            totals["indexed permutations"]+=1
        left,right = ordered_count(lengths)
        require(left==len(ordered) and len(set(ordered.values()))==1
                and right==len({min(s,s[::-1]) for s in ordered}),"reversal count or uniformity")
        for conditional in signs.values():
            require(len(conditional)==2**len(next(iter(conditional)))
                    and len(set(conditional.values()))==1,"dependent conditional signs")
            totals["conditional sign families"]+=1
        for a in (Fraction(1,2),Fraction(2)):
            values = [a**x for x in lengths]
            average = sum(values)/p
            for t in range(1,p+1):
                products = [prod(xs) for xs in combinations(values,t)]
                bound = average**t
                require(sum(products)/len(products)<=bound,"without-replacement moment control")
                totals["exact moment controls"]+=1
        totals["reversal census multisets"]+=1
    for p in (39,55,90,150,222):
        for k in (1,p//7,p//3,p//2,p-1):
            for t in sorted({38,39,min(p,52),min(p,80),p}):
                all_sets = comb(p,t)
                miss = sum(comb(k,i)*comb(p-k,t-i)
                           for i in range(max(0,t-(p-k)),min(k,t,38)+1))
                bound = comb(t,38)*Fraction(p-k,p)**(t-38)
                require(Fraction(miss,all_sets)<=bound,"parity occupancy tail bound")
                totals["parity hypergeometric controls"]+=1
    return totals


def main():
    layouts,examples = forced_layouts()
    ms,details = multisets()
    print(json.dumps({"layouts":{" / ".join(k):v for k,v in sorted(layouts.items())},
        "near_uniform":dict(ms),"near_uniform_profiles":details,"fallback":second_run_and_adverse(),
        "exact_counts":dict(finite_counts()),"branch_evidence":examples},indent=2))


if __name__=="__main__":
    main()
