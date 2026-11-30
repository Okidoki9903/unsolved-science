"""Finite-channel converse for block lengths two through four (integer arithmetic)."""
import csv
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
# Length, p endpoints, error intercept, error slope, achievability method.
PIECES=[
    (2,F(0),F(1,2),F(0),F(1,2),"separate coordinates"),
    (3,F(0),F(1,4),F(1,6),F(1,3),"separate coordinates"),
    (3,F(1,4),F(1,2),F(1,4),F(0),"own majority"),
    (4,F(0),F(1,3),F(3,16),F(5,16),"majority and last bit"),
    (4,F(1,3),F(1,2),F(1,4),F(1,8),"overlapping majorities"),
]


def control_weights(n,left,right):
    c=lcm(left.denominator,right.denominator)
    a,b=int(c*left),int(c*right)
    rows=[]
    for h in range(n+1):
        co=[1]
        for u,v in [(a,b)]*h+[(c-a,c-b)]*(n-h):
            new=[0]*(1+len(co))
            for j,t in enumerate(co):
                new[j]+=u*t
                new[j+1]+=v*t
            co=new
        rows.append(co)
    return [[v//gcd(*w) for v in w] for w in zip(*rows)]


def bits(x,n):
    return [(x>>j)&1 for j in range(n)]


def reconstruction(method,x,y,n):
    a,b=bits(x,n),bits(y,n)
    if method=="separate coordinates":
        # The joint decoder sees just a[0] and b[1]; send zeros on unused positions.
        v=[a[0],b[1]]+[0]*(n-2)
        return v+v
    if method=="own majority":
        return [int(sum(a)>=2)]*3+[int(sum(b)>=2)]*3
    m=int(sum(a[:3])>=2)
    if method=="majority and last bit":
        answer=[m,m,m,b[3]]
        return answer+answer
    if method=="overlapping majorities":
        other=int(sum(b[1:])>=2)
        return [m,m,m,other]+[m,other,other,other]
    raise ValueError(method)


def achievability(n,w,method):
    total=mis=0
    for x,y in product(range(1<<n),repeat=2):
        weight=w[(x^y).bit_count()]
        actual=bits(x,n)+bits(y,n)
        estimate=reconstruction(method,x,y,n)
        mis+=weight*sum(a!=b for a,b in zip(actual,estimate))
        total+=weight*2*n
    return F(mis,total)


def all_channels():
    for n,left,right,intercept,slope,method in PIECES:
        for j,w in enumerate(control_weights(n,left,right)):
            p=left+(right-left)*F(j,n)
            target=intercept+slope*p
            yield n,left,right,j,p,w,target,method


def run(out_dir):
    if not __debug__:
        raise RuntimeError("Verification requires Python with assertions enabled. Run without -O or -OO.")
    out_dir.mkdir(parents=True,exist_ok=True)
    channels=list(all_channels())
    answers={}
    with tempfile.TemporaryDirectory() as tmp:
        for implementation in ("channel_optimum","channel_direct"):
            exe=Path(tmp)/implementation
            subprocess.run(["c++","-std=c++20","-O3",str(HERE/(implementation+".cpp")),"-o",str(exe)],check=True)
            for n in (2,3,4):
                these=[item for item in channels if item[0]==n]
                inp="".join(" ".join(map(str,item[5]))+"\n" for item in these)
                result=subprocess.check_output([str(exe),str(n)],input=inp,text=True).splitlines()
                assert len(these)==len(result)
                for spec,line in zip(these,result):
                    n,left,right,j,p,w,target,method=spec
                    fields=list(map(int,line.split()))
                    value=F(fields[0],fields[1])
                    assert value==achievability(n,w,method)==target
                    key=(n,left,right,j)
                    assert key not in answers or answers[key]==(value,fields[-1])
                    answers[key]=(value,fields[-1])
    with (out_dir/"compression_channels.csv").open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["block_length","interval_start","interval_end","Bernstein_index",
                         "affine_parameter","weights_by_flip_count","optimum","first_encoder_orbits",
                         "second_encoders_tested_per_orbit","explicit_achiever"])
        for n,left,right,j,p,w,target,method in channels:
            optimal,orbits=answers[n,left,right,j]
            writer.writerow([n,left,right,j,p," ".join(map(str,w)),optimal,orbits,1<<((1<<n)-1),method])
    return len(channels)


if __name__=="__main__":
    import sys
    print("Certified control channels:",run(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"results"))
