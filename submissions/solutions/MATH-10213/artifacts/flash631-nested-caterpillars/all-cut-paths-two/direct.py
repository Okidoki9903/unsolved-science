"""Rebuild graft placements deterministically and score every literal edge and joint."""
from pathlib import Path
from collections import Counter
from itertools import groupby
from runpy import run_path
import gzip
import json

HERE=Path(__file__).resolve().parent
R=run_path(str(HERE/"repeated.py"))
RAW=run_path(str(HERE.parent/"density"/"degree-six-two"/"pairings.py"))["raw"]
FRAME,FLIP=R["FRAME"],R["FLIP"]
stats=Counter();switches=Counter();probes=Counter()

def prepared(m,word,p,d,family,turn):
    if len(set(word[p:p+d+1]))!=1 or p+d>=len(word):
        raise ValueError("grafts must restore one repeated run")
    work=word[:p]+word[p+d:]
    c=2*m
    pivot=c if family=="H" else c+1
    if work[pivot]!=("L" if family=="H" else "R"):
        work=work.translate(FLIP)
    rows=R["H"]["raw"](m) if family=="H" else R["okeefe_rows"](m)
    unit=m-2 if family=="H" else m
    if turn:
        W,g,kind=rows[unit]
        rows[unit]=(W-1,g,kind)
    # The full frame with a padded end is also the reference for donor conflicts.
    reference=FRAME(rows,work+"L"*d)
    anchor=reference[p][1 if work[p]=="L" else 0]
    u=reference[c if family=="H" else c+1][0]
    return work,rows,reference,anchor,u,unit


def audit(m,triangles,word):
    n=4*m+2
    top=3*n+1
    if len(triangles)!=n or len(word)!=n-1:raise ValueError("wrong order")
    marks=set();joints=[];lengths=[];short=[]
    for i,(a,b,c) in enumerate(triangles):
        row={a,b,c}
        old=row&marks
        if len(row)!=3 or len(old)!=int(i>0):raise ValueError("incidence",i,a,b,c,old)
        if i:
            j=old.pop()
            if j not in triangles[i-1]:raise ValueError("nonconsecutive joint")
            joints.append(j)
        marks.update(row)
        ds=[abs(a-b),abs(a-c),abs(b-c)]
        lengths.extend(ds);short.append(min(ds))
    want=[*range(1,3*n),top]
    if min(marks)!=0 or max(marks)!=top or top-1 in marks or sorted(lengths)!=want or sorted(short)!=list(range(1,n+1)):
        raise ValueError("hook or gaps")
    runs=lambda it:[len(list(g)) for _,g in groupby(it)]
    jr=runs(joints);wr=runs(word)
    if len(set(joints))!=len(jr) or jr not in (wr,wr[::-1]):raise ValueError("run pattern")

def place(m,w,p,d,family,turn,donors,alternate=(),expect_switched=None):
    work,rows,ref,H,u,unit=prepared(m,w,p,d,family,turn)
    right=work[p]=='L'; c=2*m
    skipped={2*m+2+z for z in donors}
    marks=[];protected=set()
    for i in sorted(skipped):
        W,g,_=rows[i];side=-1 if right else 1
        a,b=H+side*(W-g if i-2*m-2 in alternate else g),H+side*W
        marks.append((H,a,b));protected.update((a,b))
    if len(protected)!=2*d:raise ValueError("coincident donations")
    kept=[i for i in range(len(rows)) if i not in skipped]
    l,r=0,12*m+7;L=[];R=[]
    for i,j in enumerate(kept):
        W,_,_=rows[j]
        if i:
            if work[i-1]=='L':l=r-W
            else:r=l+W
        L.append(l);R.append(r)
        # Check both endpoints of every actual G against its full reference.
        if j>=2*m+2:
            probes["interior offset "+str(l-ref[j][0])]+=1
            if not -d<=ref[j][0]-l<=d or ref[j][0]-l!=ref[j][1]-r:
                raise ValueError("incorrect reference displacement")
    if not (ref[-1][1]-d<=R[-1] and L[-1]<=ref[-1][0]):raise ValueError("bounds on final endpoints")
    U=L[-1]; switched=set(); late_indices=set(); coords={}; early=[]
    for i,j in enumerate(kept):
        W,g,kind=rows[j];lo=L[i]+g;hi=R[i]-g
        if kind=="C":
            value=(L[i]-1 if work[i-1]=='L' else R[i]+1) if turn else (L[i]+1 if work[i]=='L' else R[i]-1)
        elif kind in ('early','B','D') and (kind=='early' or family=='O' and i<c):
            early.append((i,lo,hi))
            continue
        elif family=='H':
            if kind=='A':value=2 if work[0]=='L' else 12*m+5
            elif kind=='late':
                value=lo if lo not in protected else hi
                if value==hi:switched.add(value);late_indices.add(j-2*m-2);switches['H regular late']+=1
            else:value=hi
        else:
            if kind in ('A','F'):value=lo
            elif kind=='E': value=lo if work[c]=='L' else hi
            elif kind=='G':
                value=hi if hi not in protected else lo
                if value==lo:switched.add(value);late_indices.add(j-2*m-2);switches['O regular late']+=1
            else:raise ValueError(kind)
        coords[i]=value
    if expect_switched is not None and late_indices!=set(expect_switched):raise ValueError("literal late switches",late_indices,expect_switched)
    es=coords.get(c,None)
    for i,lo,hi in early:
        preferred=lo<=u+2*m-3 if family=='H' else lo>U and lo!=es
        bad=lo in protected or lo in switched
        coords[i]=lo if preferred and not bad else hi
        if preferred and bad:switches[family+' regular early']+=1
    graph=[(l,r,coords[i]) for i,(l,r) in enumerate(zip(L,R))]
    graph[p+1:p+1]=marks
    if work[0]=='L':
        M=12*m+7;graph=[tuple(M-v for v in row) for row in graph]
    try:audit(m,graph,w)
    except ValueError as err:
        raise ValueError('failed direct placement',m,p,d,family,turn,donors) from err
    stats[family,d,right]+=1


def original_hilton(m,w,family,turn):
    if family!='H0' or turn or w[2*m]!='R':
        raise ValueError('unrecognized original-row selection')
    raw,unit=RAW(m,family)
    framed=[]
    l,r=0,12*m+7
    for i,(width,gap) in enumerate(raw):
        if i and w[i-1]=='L':l=r-width
        else:r=l+width
        framed.append((l,r,gap))
    U=framed[-1][0]
    A=2*m+3 if U<2*m+3 else 10*m+4
    result=[]
    for i,(l,r,g) in enumerate(framed):
        if i==0:tip=A
        elif i==unit:tip=l+1 if w[i]=='L' else r-1
        elif i==2*m:tip=l+g
        elif i>2*m:tip=r-g
        else:tip=l+g if l+g>U and l+g!=A else r-g
        tri=l,r,tip
        if w[0]=='L':tri=tuple(12*m+7-x for x in tri)
        result.append(tri)
    audit(m,result,w)
    probes['deterministic original Hilton']+=1
    return result,None


def main():
    fixtures=json.loads(gzip.decompress((HERE/"direct-fixtures.json.gz").read_bytes()))
    words,checks=fixtures
    for m,index,*args in checks:
        w=words[index]
        if args==["H0"]:original_hilton(m,w,"H0",False)
        else:place(m,w,*args)
    if sum(stats.values())!=1280 or len(stats)!=7 or probes["deterministic original Hilton"]!=2:
        raise ValueError("incomplete branch inventory")
    print(json.dumps({"grafted graphs":sum(stats.values()),"fallback graphs":2,
        "actual switches":dict(switches),"other checks":dict(probes)},sort_keys=True))

if __name__=="__main__":main()
