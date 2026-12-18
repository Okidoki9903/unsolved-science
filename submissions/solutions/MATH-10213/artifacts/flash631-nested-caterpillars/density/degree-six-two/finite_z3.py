"""Fixed-order counterexample pursuit with exact, reusable positive constructions."""
from pathlib import Path
from runpy import run_path

import z3

R = run_path(str(Path(__file__).with_name("pairings.py")))


def old_failures(m,x):
    c,k,N = 2*m,(2*m-1)//3,4*m+1
    constraints = [x[c+1]==x[c]+1,x[c]==x[c-1],x[c+2]==x[c+1]]
    left = lambda i:x[i]
    right = lambda i:x[-1]-x[N-i]
    for reverse,(prefix,opposite) in enumerate(((left,right),(right,left))):
        crossing = z3.Int(f"opposite_crossing_{reverse}")
        constraints.append(z3.Or(*(z3.And(crossing==j,2*j+opposite(c)-opposite(j)==2*m-1)
                                   for j in range(k-6,k+1))))
        delta = 2*m-2-3*crossing
        for turn in (0,1):
            f0 = 1-prefix(1)
            h0 = 1-(prefix(m-turn)-prefix(m-1-turn))
            U = N-prefix(N)+f0+h0
            constraints.append(U>=2*m+3)
            constraints.append(z3.Or(*(z3.And(2*i-prefix(i)+f0+h0==2*m,
                                             6*m-3*i+1<=U)
                                       for i in range(m,2*m))))
            beta_o = prefix(m-turn+1)-prefix(m-turn)
            beta_h = prefix(m-2-turn+1)-prefix(m-2-turn)
            constraints.append(z3.Or(*(2*i+prefix(c)-prefix(i)+beta_o==2*m
                                       for i in range(k-5,k+1))))
            constraints.append(z3.Or(*(i+5-prefix(c)+prefix(i)-beta_h==0
                                       for i in range(k-5,k))))
            constraints.append(z3.Or(*(z3.And(i+5-prefix(c)+prefix(i)-beta_h==delta,
                                             2*i+prefix(c)-prefix(i)+beta_h<=2*m+1)
                                       for i in range(k-6,k+3))))
    return constraints


def covered(m,x,recipe,selectors):
    fam,reverse,turned,removed,donor,flip = recipe
    N = 4*m+1
    norm = (lambda i:x[-1]-x[N-i]) if reverse else (lambda i:x[i])
    orig = (lambda i:norm(i)) if flip else (lambda i:i-norm(i))
    bit = lambda i:orig(i+1)-orig(i)
    if removed is None:
        pref = orig
    else:
        pref = lambda i:orig(i) if i<=removed else orig(i+1)-bit(removed)
    rows,unit,cap = R["table"](m,fam,turned,donor)
    M = rows[0][0]
    skipped = [(i,a[0]-b[0]-1) for i,(a,b) in enumerate(zip(rows,rows[1:]))
               if a[0]-b[0]>1]
    left = [pref(i)+sum(weight*(pref(j+1)-pref(j)) for j,weight in skipped if j<i)
            for i in range(len(rows))]
    right = [l+w for l,(w,_) in zip(left,rows)]
    has_left = lambda i:pref(i+1)-pref(i)==1
    void = [(z3.If(has_left(i),left[i],right[i+1]),z3.If(has_left(i),left[i+1],right[i]))
            for i,_ in skipped]
    void.append((left[-1],right[-1]))
    marks = []
    for i,((W,gap),use_high) in enumerate(zip(rows,selectors,strict=True)):
        offset = W-gap if use_high else gap
        if turned and i==unit:
            marks.append(z3.If(has_left(i-1),left[i]-1,right[i]+1))
        else:
            marks.append(left[i]+offset)
    conditions = []
    if removed is not None:
        if cap is None:
            raise ValueError("omission without graft")
        W,g = cap
        conditions.append(bit(removed)==bit(removed+1))
        first = W-g if fam=="O" else g
        marks.extend((z3.If(has_left(removed),right[removed]-g,left[removed]+first),
                      z3.If(has_left(removed),right[removed]-W,left[removed]+W)))
    hole = z3.If(has_left(0),1,M-1)
    conditions += [z3.Distinct(hole,*marks),*(z3.Or(*(z3.And(a<v,v<b)
                                for a,b in void)) for v in marks)]
    return z3.And(*conditions)


def build_solver(m):
    N=4*m+1
    x=[z3.Int(f"x_{i}") for i in range(N+1)]
    solver=z3.SolverFor("QF_LIA")
    solver.set(threads=1)
    solver.add(x[0]==0)
    for a,b in zip(x,x[1:]):
        solver.add(a<=b,b<=a+1)
    for a,b in zip(x,x[3:]):
        solver.add(a+1<=b,b<=a+2)
    solver.add(*old_failures(m,x))
    return solver,x
