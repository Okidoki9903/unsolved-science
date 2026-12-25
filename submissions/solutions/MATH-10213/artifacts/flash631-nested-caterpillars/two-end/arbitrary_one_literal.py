"""Independent literal validation of the order-4m+1 arbitrary-site theorem."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path
import json

import z3

HERE=Path(__file__).resolve().parent
A=run_path(str(HERE/"profiles.py"))
ONE=run_path(str(HERE/"arbitrary_one_symbolic.py"))
P=run_path(str(HERE/"first_two_proofs.py"))


def check_prefix(n,case):
    cuts,i,j,a,b=case
    word=A["as_word"](*case)
    if i%2:
        word=word.translate(str.maketrans("LR","RL"))
    p,q,r=i,j-i-1,cuts-1-j
    if len(word)!=n-1 or q%2:
        raise ValueError("case outside opposite-parity word",n,case)
    count=0
    for h in range(n):
        expected=z3.simplify(ONE["prefix"](z3.IntVal(p),a,q,b,r,z3.IntVal(h))).as_long()
        if expected!=count:
            raise ValueError("bad prefix formula",n,case,h,expected,count)
        if h<n-1:
            count+=word[h]=="L"
    reverse=word[::-1].translate(str.maketrans("LR","RL"))
    count=0
    for h in range(n):
        expected=z3.simplify(ONE["prefix"](z3.IntVal(r),b,q,a,p,z3.IntVal(h))).as_long()
        if expected!=count:
            raise ValueError("bad reversed prefix formula",n,case,h,expected,count)
        if h<n-1:
            count+=reverse[h]=="L"


def literal(m,word):
    for other in (word,word[::-1]):
        for turn in (0,1):
            rows=P["literal_bang"](m,other,turn)
            if rows:
                return turn
    raise ValueError("no proved literal recipe",m,word)


def main():
    rng=Random(10097)
    found=Counter()
    exact_prefix=0
    for m in (3,4,5,6,9,25,73,200):
        n=4*m+1
        cases=list(A["finite"](n)) if m<=6 else list(A["sampled"](n,rng,96))
        for case in rng.sample(cases, min(len(cases),8)):
            check_prefix(n,case)
            exact_prefix+=1
        for case in cases:
            found[literal(m,A["as_word"](*case))]+=1
    saved=json.loads((HERE/"arbitrary-nine.json").read_bytes())
    n=9
    for case in A["finite"](n):
        w=A["as_word"](*case)
        if A["solve"](w)!="unresolved":
            found["small named pairing"]+=1
            continue
        if saved["word"] not in (w,w[::-1]):
            raise ValueError("small witness has a different word",case)
        A["P"]["audit"](saved["triangles"],saved["word"])
        found["small extra pairing"]+=1
    print("prefix cases",exact_prefix,"literal graphs",sum(found.values()),dict(found),flush=True)


if __name__=="__main__":
    main()
