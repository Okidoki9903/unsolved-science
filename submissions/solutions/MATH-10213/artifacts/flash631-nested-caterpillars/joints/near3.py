"""One bare triangle at every joint, n=4s-1, from O'Keefe's hooked pairs."""
from pathlib import Path
import json

TABLE=json.loads(Path(__file__).with_name("tail3.json").read_text())


def late(s,j,b):
    move=2*s+j-2
    delta=(1 if b%2 else -1) if move>b and (move-b)%2 else 0
    l=3*s+(j-1)//2+delta
    g=4*s-1-2*j-2*(j>=s)
    return (l,l+g,l+8*s-2-j)


def central(s):
    alt=s%3==2
    rows=[(0,4*s-1 if alt else 8*s-1,12*s-2)]
    for i in range(1,2*s-1):
        l=i//2; r=12*s-3-i+l; g=4*s-2-2*i
        take=(l+g>=2*s and l+g!=3*s-2) if alt else l+g<=3*s-1
        rows.append((l,l+g if take else r-g,r))
    z=s-1
    if alt:
        # H is the pendant. Reorder the three incident rows consecutively.
        rows.append((z,5*s-3,11*s-3))
        rows.append((z,3*s-2,9*s-3))
        for j in range(1,2*s-2):
            l=s-1+(j+1)//2; r=9*s-3-j//2
            g=4*s-1-2*j-2*(j>=s)
            rows.append((l, l+g if r-g==7*s-2 else r-g, r))
        rows.append((2*s-2,2*s-1,7*s-2))
    else:
        rows.append((z,7*s-2,9*s-3))
        rows.append((z,7*s-1,11*s-3))
        rows.extend(late(s,j,4*s) for j in range(1,2*s-2))
        rows.append((4*s-2,4*s-1,9*s-2))
    return rows


def formula(s, pos):
    n=4*s-1
    if not 0<=pos<=n-3:raise ValueError("joint location outside snake")
    b=max(pos,n-3-pos)
    if b==2*s-2:return central(s)
    rem=4*s-4-b
    key=rem if rem<=2 else 3+int(rem%2==0)
    cap=TABLE[f"{s%3},{key}"]
    d=len(cap)-2
    rows=[(0,8*s-1,12*s-2)]
    for i in range(1,2*s-1):
        l=i//2;r=12*s-3-i+l;g=4*s-2-2*i
        rows.append((l,l+g if l+g<=3*s-1 else r-g,r))
    rows.append((s-1,7*s-1,11*s-3))
    rows.extend(late(s,j,b) for j in range(1,2*s-2-d))
    rows.extend(tuple(a*s+c for a,c in row) for row in cap)
    return rows


def snake(s,pos):
    if s<20:
        data=json.loads(Path(__file__).with_name("small3.json").read_text())
        key=f"{s},{min(pos,4*s-4-pos)}"
        if key in data:return data[key]
    return formula(s,pos)


if __name__=="__main__":
    import runpy
    verify=runpy.run_path(str(Path(__file__).with_name("near2.py")))["verify"]
    total=0
    for s in range(1,65):
        for pos in range(2*s-1):
            verify(snake(s,pos),pos)
            total+=1
    print(f"{total} complete order/joint checks at orders 3 through 255.")
