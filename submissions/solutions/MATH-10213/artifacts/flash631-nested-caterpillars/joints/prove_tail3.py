"""Check all unbounded affine terminal cases via quantifier-free integer arithmetic."""
from itertools import permutations
import json
from pathlib import Path
from z3 import And, Or, If, Ints, SolverFor, unsat

table=json.loads(Path(__file__).with_name("tail3.json").read_text())
s,b,i=Ints("s b i")


def drow(j):
    move=2*s+j-2
    shift=If(And(move>b,(move-b)%2==1),If(b%2==1,1,-1),0)
    l=3*s+(j-1)/2+shift
    g=4*s-1-2*j-If(j>=s,2,0)
    return [l,l+g,l+8*s-2-j]


def run(rem,key):
    ss=SolverFor("QF_LIA")
    distance=4*s-4-b
    cond=distance==key if key<3 else And(distance>=3,distance%2==key%2)
    ss.add(s>=20,s%3==rem,b>=2*s-1,b<=4*s-4,cond)
    tails=[[a*s+c for a,c in row] for row in table[f"{rem},{key}"]]
    d=len(tails)-2
    J=2*s-3-d
    prev=drow(J)
    last_move=2*s+J-2
    incoming=If((last_move-If(last_move>b,1,0))%2==0,prev[0],prev[2])
    fresh=[x for row in tails for x in row[1:]]
    # The triangular prefix is A, B_i, H, D_j, left/right/private as in the note.
    fixed=[0,8*s-1,12*s-2,s-1,7*s-1,11*s-3]
    lo=i/2;hi=12*s-3-i+lo;gap=4*s-2-2*i
    B=[lo,If(lo+gap<=3*s-1,lo+gap,hi-gap),hi]
    bad=[Or(x<0,x>12*s-2,x==12*s-3) for x in fresh]
    bad.extend(x==v for x in fresh for v in fixed)
    bad.append(And(i>=1,i<=2*s-2,Or([x==v for x in fresh for v in B])))
    bad.append(And(i>=1,i<=J,Or([x==v for x in fresh for v in drow(i)])))
    seen=[]
    for k,row in enumerate(tails):
        z,a,c=row
        bad.extend([And([z!=x for x in prev]),
                    (z==incoming)!=(2*s+J+k-1==b+1), a==c])
        bad.extend(v==x for v in (a,c) for x in seen)
        seen.extend(row)
        prev=row
        incoming=z
    # Every missing pair must occur in some terminal triangle. Number of rows agrees.
    pairtypes=[(5*s,1),(8*s-2,2*s-1)]
    for k in range(1,d+1):
        j=J+k
        pairtypes.append((8*s-2-j,4*s-3-2*j))
    for width,gap in pairtypes:
        matches=[And(y-x==gap,z-x==width) for row in tails for x,y,z in permutations(row)]
        # Reflecting the triangle interchanges gap and width minus gap.
        reflected=[And(y-x==width-gap,z-x==width) for row in tails for x,y,z in permutations(row)]
        bad.append(And([~m for m in matches+reflected]))
    ss.add(Or(bad))
    result=ss.check()
    if result!=unsat:
        raise AssertionError((rem,key,result,ss.model() if str(result)=="sat" else "unknown"))


if __name__=="__main__":
    for rem in range(3):
        for key in range(5):
            run(rem,key)
    print("All 15 unbounded terminal cases UNSAT for a bad label, edge triple or joint.")
