"""Replay isolated-center certificates at the seven remaining hooked orders."""
import argparse
import json
from pathlib import Path
from random import Random
from runpy import run_path
from z3 import And, If, Int, Not, Or, SolverFor, is_true, simplify, unsat

HERE = Path(__file__).resolve().parent
ORDERS = (13, 14, 15, 16, 17, 19, 20)

def old_solver(m):
    c, n, k = 2*m, 4*m+1, (2*m-1)//3
    x = [Int(f'old_{i}') for i in range(n+1)]
    solver = SolverFor('QF_LIA')
    solver.set(threads=1, timeout=90000)
    solver.add(x[0]==0, *(And(a<=b, b<=a+1) for a,b in zip(x,x[1:])))
    solver.add(x[c]==x[c-1], x[c+1]==x[c]+1, x[c+2]==x[c+1])
    reverse = [x[-1]-a for a in reversed(x)]
    for direction,(y,v) in enumerate(((x,reverse),(reverse,x))):
        delta = Int(f'crossing_{direction}')
        solver.add(Or(*(And(2*i+v[c]-v[i]==c-1,delta==c-2-3*i) for i in range(k-6,k+1))))
        for j in (m-3,m-2):
            b = y[j+1]-y[j]
            solver.add(Or(*(i+y[i]==y[c]+b-5 for i in range(k-5,k+1) if 3*i<=c-4)))
            solver.add(Or(*(And(2*i+y[c]-y[i]+int(i<=m-2)*b<=c+1,
                                i+y[i]-y[c]-int(i<=m-2)*b+5-int(i>m-2)==delta)
                            for i in range(k-6,k+3) if i>=1 and i!=m-2)))
        for j in (m-1,m):
            b = y[j+1]-y[j]
            solver.add(Or(*(2*i+y[c]-y[i]+b==c for i in range(k-5,k+1) if 3*i<=c-1)))

        # In original Hilton physical L means old L. Either A choice may succeed.
        for j in (m-1,m-2):
            f, b = 1-y[1], 1-y[j+1]+y[j]
            u = c-y[c]+f+b
            U = n-y[-1]+f+b
            J = u+8*m+5
            for A in (2*m+3,10*m+4):
                failures = [U>=A if A==2*m+3 else J>=A]
                for i in range(1,c):
                    if i==m-1:continue
                    e = int(i>m-1)
                    h = i-y[i]+f+e*b
                    low, high = h+4*m+1-2*i, h+8*m+5+i-e
                    failures.append(And(Or(low<=U,low==A),Or(high<=J,high==A)))
                solver.add(Or(*failures))
    return solver,x,reverse

def repaired(m, old, p, group, turn):
    c = 2*m
    # All certificates here graft at the held right endpoint of a physical L move.
    bit = 1-group
    X = []
    for i in range(len(old)-1):
        count = old[i+int(i>p)]-bit*int(i>p)
        X.append(i-count if group else count)
    f, b = X[1], X[m-turn+1]-X[m-turn]
    u = X[c+1]+f+b
    J = u+8*m+3
    highE = X[c+1]==X[c]
    E = If(highE,J+1,u+2*m)
    after = int(p>m-turn)
    H = X[p]+f+after*b+12*m+6-p-after
    early = []
    for i in range(1,c):
        if i==m:continue
        e = int(i>m)
        h = X[i]+f+e*b
        early.append((h+4*m+1-2*i, h+8*m+5+i-e))
    front = And(old[p+2]-old[p]==2*bit, X[c+2]==X[c+1],
                *(Or(highE,low!=u+2*m,high>J) for low,high in early))
    def donor(z,alternate):
        U = u+X[-1]-X[c+2]+X[c+2+z]-X[c+1+z]
        R = U+6*m+4
        W,g = 8*m+3-z,4*m-2*z
        a,B = H-W,H-(W-g if alternate else g)
        guards = [u>=2,u<2*m+2,U<4*m+2]
        for val in (a,B):
            guards.extend((val>U,val<u+10*m+4,val!=4*m+2,val!=E,val!=u+4*m+1,
                           Or(And(val<u+4*m+3,val<R),val>J)))
        for low,high in early:
            guards.append(Or(And(low>U,low!=E,low!=a,low!=B),
                             And(high>J,high!=E,high!=a,high!=B)))
        return And(*guards)
    return front,donor

def literal(m,w,p,turn,z,alternate,direct):
    work,rows,_,H,u,unit = direct['prepared'](m,w,p,1,'O',turn)
    if work[p]!='L':raise ValueError('expected right graft')
    c=2*m
    j=c+2+z
    W,g,_=rows[j]
    marks=(H-W,H-(W-g if alternate else g))
    frame=direct['FRAME'](rows[:j]+rows[j+1:],work)
    U=frame[-1][0]
    prefix=[0]
    for letter in work:prefix.append(prefix[-1]+int(letter=='L'))
    f=prefix[1]
    b=prefix[m-turn+1]-prefix[m-turn]
    e=int(p>m-turn)
    analytic=(prefix[c+1]+f+b,prefix[p]+f+e*b+12*m+6-p-e,
              u+prefix[-1]-prefix[c+2]+prefix[c+2+z]-prefix[c+1+z],
              U+6*m+4,u+8*m+3,8*m+3-z,4*m-2*z)
    observed=(u,H,U,frame[-1][1],frame[c+2][1],W,g)
    if observed!=analytic:raise ValueError('raw and analytic coordinates differ',m,p,z)
    E=u+(2*m if work[c]=='L' else 8*m+4)
    graph=[]
    for i,(left,right,gap,kind) in enumerate(frame):
        low,high=left+gap,right-gap
        if kind=='C':
            if turn: private=left-1 if work[i-1]=='L' else right+1
            else: private=left+1 if work[i]=='L' else right-1
        elif kind=='E': private=E
        elif kind=='G': private=high
        elif kind in ('A','F'): private=low
        elif kind in ('B','D','early'): private=low if low>U and low!=E and low not in marks else high
        else:raise ValueError('unknown row',kind)
        graph.append((left,right,private))
    graph.insert(p+1,(H,*marks))
    if work[0]=='L':graph=[tuple(12*m+7-a for a in tri) for tri in graph]
    direct['audit'](m,graph,w)
    return graph


def hilton_controls(m,direct):
    """Check each opening mark in each unit form against the unexchanged raw rows."""
    rng=Random(81617+m)
    seen=set()
    for _ in range(500):
        w=list(rng.choices('LR',k=4*m+1))
        w[2*m-1:2*m+2]='LRL'
        w=''.join(w)
        for turn in (0,1):
            rows,unit=direct['RAW'](m,'H0')
            if turn:rows[unit]=(rows[unit][0]-1,rows[unit][1])
            l,r=0,12*m+7
            frame=[]
            for i,(W,gap) in enumerate(rows):
                if i and w[i-1]=='L':l=r-W
                else:r=l+W
                frame.append((l,r,gap))
            U,J=frame[-1][0],frame[2*m+1][1]
            for a in (2*m+3,10*m+4):
                if (turn,a) in seen or (a<=U if a==2*m+3 else a<=J):continue
                graph=[]
                for i,(l,r,g) in enumerate(frame):
                    if i==0:q=a
                    elif i==unit:
                        if turn:q=l-1 if w[i-1]=='L' else r+1
                        else:q=l+1 if w[i]=='L' else r-1
                    elif i==2*m:q=l+g
                    elif i>2*m:q=r-g
                    elif l+g>U and l+g!=a:q=l+g
                    elif r-g>J and r-g!=a:q=r-g
                    else:break
                    graph.append((l,r,q))
                else:
                    if w[0]=='L':graph=[tuple(12*m+7-b for b in tri) for tri in graph]
                    direct['audit'](m,graph,w)
                    seen.add((turn,a))
        if len(seen)==4:return
    raise ValueError('missing Hilton control',m,seen)

def verify(m, rows, base):
    direct=run_path(str(base/'direct.py'))
    hilton_controls(m,direct)
    run_path(str(base/'direct'/'supplement.py'))['localize'](m)
    whole,x,reverse=old_solver(m)
    count=0
    for p,group,turn,candidates in rows:
        if not 1<=p<=2*m-2 or group not in (0,1) or turn not in (0,1):
            raise ValueError('invalid front',p,group,turn)
        branch,f,_=old_solver(m)
        front,donor=repaired(m,f,p,group,turn)
        branch.add(front)
        for z,alt,example in candidates:
            if not 1<=z<=2*m-2 or alt not in (0,1):raise ValueError('invalid donor')
            value=int(example,16)
            if not 0<=value<2**(4*m+1):raise ValueError('wrong word length')
            word=''.join('R' if (value>>i)&1 else 'L' for i in range(4*m+1))
            counts=[0]
            for bit in word:counts.append(counts[-1]+int(bit=='R'))
            sample_front,sample_donor=repaired(m,counts,p,group,turn)
            if not is_true(simplify(And(sample_front,sample_donor(z,alt)))):
                raise ValueError('sample failed its symbolic inequalities')
            graph=literal(m,word,p,turn,z,alt,direct)
            if count==0:
                corrupted=list(graph)
                a,b,_=corrupted[p+1]
                corrupted[p+1]=(a,b,b)
                try:direct['audit'](m,corrupted,word)
                except ValueError:pass
                else:raise ValueError('duplicate vertex escaped the audit')
                corrupted[p+1]=(a,b,3*(4*m+2))
                try:direct['audit'](m,corrupted,word)
                except ValueError as exc:
                    if exc.args[0]!='hook or gaps':raise
                else:raise ValueError('occupied hook escaped the audit')
                try:direct['audit'](m,graph,'L'*len(word))
                except ValueError as exc:
                    if exc.args[0]!='run pattern':raise
                else:raise ValueError('wrong run signature escaped the audit')
            count+=1
            branch.add(Not(donor(z,alt)))
        res=branch.check()
        if res!=unsat:raise ValueError('uncovered donor branch',m,p,group,turn,res)
        for read in (x,reverse):
            marker,_=repaired(m,read,p,group,turn)
            whole.add(Not(marker))
    res=whole.check()
    if res!=unsat:raise ValueError('uncovered words',m,res)
    print(f'm={m} n={4*m+2} verified {len(rows)} fronts, {count} literal grafts, four original Hilton controls, three rejected corruptions',flush=True)

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('orders',nargs='*',type=int)
    cli.add_argument('--base',type=Path,default=HERE.parent)
    args=cli.parse_args()
    db=json.loads((HERE/'seven.json').read_bytes())
    if set(db)!=set(map(str,ORDERS)):raise ValueError('incorrect order inventory')
    for m in args.orders or ORDERS:verify(m,db[str(m)],args.base)
if __name__=='__main__':main()
