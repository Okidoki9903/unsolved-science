"""An arbitrary load at any joint of a triangular snake of final order 4s−1."""
from pathlib import Path
from runpy import run_path
import json

root=Path(__file__).resolve().parent
old=run_path(str(root/"parity3.py"))
endpoint=run_path(str(root/"end_load3.py"))["make"]
recipes=(
    (("C",0,0),("F",1,1)),
    (("F",2,2),("C",1,5),("0",1,3)),
    (("0",0,0),("F",2,2),("1",1,5),("C",2,4)),
    (("1",0,5),("F",2,3),("0",2,5),("C",1,2)),
    (("0",2,3),("C",1,3),("F",1,3)),
    (("C",1,1),("F",2,3)),
)


def cap(s,last,recipe):
    tail=[]
    for role,idx,direction in recipe:
        if role=="C":width,g=5*s,1
        elif role=="F":width,g=8*s-2,2*s-1
        else:
            j=2*s-3-int(role)
            width,g=8*s-2-j,4*s-3-2*j
        hub=last[idx]
        x,y=((g,width),(-g,width-g),(-width,g-width),(-g,-width),(g,g-width),(width,width-g))[direction]
        last=(hub,hub+x,hub+y)
        tail.append(last)
    return tail


def try_cap(s,w,recipe):
    d=len(recipe)-2
    table=[(12*s-2,4*s-1,"A")]
    table.extend((12*s-3-i,4*s-2-2*i,"B") for i in range(1,2*s-1))
    table.append((10*s-2,4*s-2,"H"))
    table.extend((8*s-2-j,4*s-1-2*j-2*(j>=s),"D") for j in range(1,2*s-2-d))
    l=0;t=12*s-2;r=t;frame=[]
    for i,(width,g,role) in enumerate(table):
        if i and w[i-1]=="L":l=r-width
        else:r=l+width
        frame.append((l,r,g,role))
    used={1 if w[0]=="L" else t-1}|{v for l,r,_,_ in frame for v in (l,r)}
    for l,r,g,role in frame:
        if role=="B":continue
        v=l+g if role=="D" else r-g
        if v in used:return
        used.add(v)
    tail=cap(s,(l,l+g,r),recipe)
    for _,x,y in tail:
        if x==y or x in used or y in used or min(x,y)<0 or max(x,y)>t:return
        used.update((x,y))
    result=[]
    for l,r,g,role in frame:
        if role=="B":
            p=l+g if l+g not in used else r-g
            if p in used:return
            used.add(p)
        else:p=l+g if role=="D" else r-g
        result.append((l,p,r))
    result.extend(tail)
    return [tuple(t-x for x in row) for row in result] if w[0]=="L" else result


def word(a,r,n):
    return "".join("L" if (a-i)%2==0 else "R" for i in range(a))+"L"*r+("RL"*n)[:n-1-r-a]


def make(s,a,k):
    n=4*s-1;r=k+1
    if not (s>=1 and 0<=k<=n-2 and 0<=a<=n-1-r):raise ValueError("invalid snake parameters")
    a=min(a,n-1-r-a)
    if not a or not k:return endpoint(s,k)
    w=word(a,r,n)
    try:return old["build"](s,w)
    except ValueError:pass
    if s==4:
        small=json.loads((root/"single_joint3_small.json").read_text())
        return small[f"{a},{k}"]
    assert s>=7 and s%3==1 and a+r<=2*s-1
    if w[2*s-1]=="R":w=w.translate(str.maketrans("LR","RL"))
    for recipe in recipes:
        rows=try_cap(s,w,recipe)
        if rows:return rows
    raise AssertionError("no certified tail")


if __name__=="__main__":
    count=0
    for s in (*range(1,17),19,22,25,28):
        n=4*s-1
        for k in range(n-1):
            for a in range((n-2-k)//2+1):
                rows=make(s,a,k)
                old["audit"](rows,word(a,k+1,n));count+=1
    print(count,"single-joint order, position and load triples checked up to reversal")
