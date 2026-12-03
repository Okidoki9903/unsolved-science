"""Exact weighted tree cut budget for staged private splitting of canonical HGP rows."""
from functools import cache
from fractions import Fraction
from math import ceil
import json,sys

def optimum(A,B):
    # A is the CC side, B the VV side of the local complete bipartite
    # (opposite-check overlap) graph.
    def edge(a,b):return 4+a*(B-b)+b*(A-a)

    @cache
    def branches(a,b,m):
        if not m:return (0,()) if a==b==0 else (10**9,())
        if a+b<m:return 10**9,()
        if m==1:
            c,t=node(a,b,False)
            return c+edge(a,b),(t,)
        best=(10**9,())
        for x in range(a+1):
            for y in range(b+1):
                if not x+y or a+b-x-y<m-1:continue
                cost,t=node(x,y,False)
                c,ts=branches(a-x,b-y,m-1)
                obj=cost+edge(x,y)+c
                if obj<best[0]:best=(obj,(t,*ts))
        return best

    @cache
    def node(a,b,root):
        # Remove empty leaves and degree-two vertices with no old site:
        # contracting an edge strictly reduces the objective and preserves
        # degrees of its neighboring retained vertices.
        lim=6 if root else 5
        best=(0,(a,b,())) if a+b<=lim else (10**9,())
        for m in range(1,min(a+b,lim)+1):
            for x in range(min(a,lim-m)+1):
                for y in range(min(b,lim-m-x)+1):
                    if m==1 and x+y==0:continue
                    score,tt=branches(a-x,b-y,m)
                    if score<best[0]:best=(score,(x,y,tt))
        return best

    cost,t=node(A,B,True)
    def verify(node,root):
        x,y,ts=node
        assert x+y+len(ts)+(not root)<=6
        n,p,q,val=1,x,y,0
        for ch in ts:
            nn,pp,qq,cc=verify(ch,False)
            n+=nn;p+=pp;q+=qq;val+=cc+edge(pp,qq)
        return n,p,q,val
    size,a,b,again=verify(t,True)
    assert (a,b,again)==(A,B,cost)
    return cost,size-1,t

def screen(A,B):
    w=A+B
    opt,q,t=optimum(A,B)
    # Normalize by the square of the classical block length.
    new_anc=Fraction(A,B)*Fraction(w-6+opt,4) if w>6 else Fraction(0)
    ori=1+Fraction(A,B)**2; k=(1-Fraction(A,B))**2
    cap=k/(ori+new_anc)
    return dict(column_degree=A,row_degree=B,weight=w,optimal_cost=opt,example_tree=t,
       first_stage_extra_per_check=q,opposite_extensions_per_example_check=opt-4*q,
       start_rate=[(k/ori).numerator,(k/ori).denominator],
       final_rate_upper=[cap.numerator,cap.denominator],
       excluded=cap<Fraction(3,20),
       qubit_lower_per_squared_classical_n=[(ori+new_anc).numerator,(ori+new_anc).denominator])

def wide_bound(B):
    # For B>=65 the inequality is monotone after multiplying numerator
    # and denominator to clear B**2.
    assert B>=65
    denom=7*B*B-Fraction(243,4)*B+9
    assert denom>0
    return Fraction((B-3)**2,denom)

def run():
    rows=[screen(3,b) for b in range(4,65)]
    assert all(r['excluded'] for r in rows) and wide_bound(65)<Fraction(3,20)
    return dict(exact_rows=rows,wide_from=65,wide_at_65=[wide_bound(65).numerator,wide_bound(65).denominator])

if __name__=='__main__':
    print(json.dumps(run(),separators=(',',':'),sort_keys=True))
