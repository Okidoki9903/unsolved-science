"""Translated pure-hooked construction for a long run at an end, n=4s-1."""
from pathlib import Path
import runpy

audit=runpy.run_path(str(Path(__file__).with_name("parity3.py")))["audit"]

SMALL={
    (1,0):[(1,4,8),(2,3,8),(2,0,10)],
    (1,1):[(7,4,0),(6,5,0),(0,10,8)],
    (2,0):[(22,7,0),(20,4,0),(20,18,1),(19,13,1),(19,14,6),(16,15,6),(16,2,5)],
    (2,1):[(0,7,22),(2,18,22),(3,5,22),(3,6,17),(4,9,17),(4,13,14),(13,19,1)],
    (2,2):[(22,7,0),(20,16,0),(19,17,0),(18,6,0),(18,13,5),(15,14,5),(15,12,1)],
    (2,3):[(0,7,22),(2,6,22),(4,10,22),(8,11,22),(9,14,22),(9,18,19),(18,20,1)],
    (2,4):[(0,15,22),(0,4,20),(2,8,20),(6,9,20),(7,12,20),(10,11,20),(20,1,3)],
    (2,5):[(20,16,0),(19,17,0),(18,12,0),(14,11,0),(13,8,0),(10,9,0),(0,22,15)],
    (3,2):[(0,11,34),(0,8,32),(1,26,32),(1,5,31),(2,4,31),(2,20,30),(9,18,30),(9,16,29),(10,13,29),(14,15,29),(29,7,12)],
    (3,4):[(0,23,34),(0,24,32),(1,7,32),(1,5,31),(2,4,31),(2,12,30),(9,18,30),(10,17,30),(11,14,30),(15,16,30),(30,8,13)],
}


def typical(s,r,shifted=False):
    n=4*s-1
    w="L"*r+("RL"*n)[:n-1-r]
    if shifted and r%2:
        w=w.translate(str.maketrans("LR","RL"))
    table=[(12*s-2,4*s-1,"A")]
    table.extend((12*s-3-i,4*s-2-2*i,"B") for i in range(1,2*s-1))
    table.append((10*s-2,4*s-2,"H"))
    if not shifted:table.append((8*s-2,2*s-1,"F"))
    table.extend((8*s-2-j,4*s-1-2*j-2*(j>=s),"D") for j in range(1,2*s-2))
    if shifted:table.append((5*s,1,"C"))
    l=0;R=12*s-2;frame=[]
    for i,(width,g,part) in enumerate(table):
        if i and w[i-1]=="L":l=R-width
        else:R=l+width
        frame.append((l,R,g,part))
    connector=r==2*s-2 and not shifted
    if connector:
        frame=frame[:2*s-1]+[(l-1,R-1,g,part) for l,R,g,part in frame[2*s-1:]]
    u=frame[2*s-1][0];delta=u-(s-1)
    rows=[]
    for l,R,g,part in frame:
        if part=="A":v=8*s-1
        elif part in ("H","F"):v=R-g
        elif part in ("D","C"):v=l+g
        elif shifted:v=l+g if l+g<=3*s-1+delta and l+g!=2*s+delta else R-g
        else:v=l+g if l+g<=u+2*s-1 else R-g
        rows.append((l,v,R))
    if connector:rows[2*s-3],rows[2*s-2]=rows[2*s-2],rows[2*s-3]
    p=rows[-1][1]
    rows.append((p-2*s+1,p,p+6*s-1) if shifted else (p-1,p,p+5*s-1))
    if w[0]=="L":rows=[tuple(12*s-2-x for x in row) for row in rows]
    return rows


def short_tail(s,p,depth):
    """Use O'Keefe's A,B,H,D prefix and attach the remaining rows at new joints."""
    u=s-p
    top=12*s-2
    fixed=[(0,8*s-1,top),(u,7*s-p,u+10*s-2)]
    for j in range(1,2*s-2-depth):
        l=3*s-p+(j+1)//2
        fixed.append((l,l+4*s-1-2*j-2*(j>=s),l+8*s-2-j))
    l,_,r=fixed[-1]
    if depth==1:
        cap=[(r,2*s-p+2,4*s-p+1),
             (2*s-p+2,7*s-p+2,7*s-p+1),
             (7*s-p+2,7*s-p-1,s-p+1)]
    else:
        cap=[(l,4*s-p+1,10*s-p-1),
             (10*s-p-1,2*s-p+1,4*s-p),
             (2*s-p+1,8*s-p+3,8*s-p-2),
             (8*s-p-2,8*s-p-1,3*s-p-1)]
    b_rows=[]
    for i in range(1,2*s-1):
        l=max(0,(i-2*p+2)//2)
        b_rows.append((l,4*s-2-2*i,l+12*s-3-i))
    used={top-1}|{v for row in fixed+cap for v in row}
    used.update(v for l,_,r in b_rows for v in (l,r))
    marked=[(l,l+g if l+g not in used else r-g,r) for l,g,r in b_rows]
    return fixed[:1]+marked+fixed[1:]+cap


def make(s,k):
    n=4*s-1;r=k+1
    if (s,k) in SMALL:return SMALL[s,k]
    if not s>=3 or not 0<=k<=n-2:raise ValueError("unsupported order or load")
    if r==n-1:
        # Apply the ordinary rooted realization to every pair of the hook.
        pairs=[(4*s,8*s-1)]
        pairs.extend((4*s+i,8*s-i-2) for i in range(1,2*s-1))
        pairs.extend([(2*s+1,6*s-1),(2*s,4*s-1),(s,s+1)])
        pairs.extend((i,4*s-i-1) for i in range(1,s-1))
        pairs.append((s-1,3*s))
        pairs.extend((s+i+1,3*s-i) for i in range(1,s-1))
        return [(0,n+p,n+q) for p,q in pairs]
    if r>=2*s or r==2*s-2:return typical(s,r)
    if r%2==0 or 3*((r+1)//2)<=s:return typical(s,r,True)
    p=(r+1)//2
    if s>=7 and (p%2 or p>=6):return short_tail(s,p,1 if p%2 else 2)
    if s>=4:
        for depth in (1,2):
            rows=short_tail(s,p,depth)
            try:audit(rows,"R"*r+("LR"*n)[:n-1-r])
            except AssertionError:continue
            return rows
    raise ValueError("small cap requires a separate certificate")


if __name__=="__main__":
    cases=0
    for s in range(1,64):
        n=4*s-1
        for k in range(n-1):
            rows=make(s,k)
            r=k+1;w="L"*r+("RL"*n)[:n-1-r]
            audit(rows,w);cases+=1
    print(cases,"distinct endpoint (order, load) pairs, all vertex and edge labels, complete hooked pairs, exact runs")
