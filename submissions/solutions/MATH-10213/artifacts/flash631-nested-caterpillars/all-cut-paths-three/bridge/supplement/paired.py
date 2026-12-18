from collections import defaultdict
from functools import lru_cache

@lru_cache(None)
def outer_record(A,a):
    first=A.index('LL');last=A.rindex('LL')+1
    b=A[:first].count('R');B=A[:last].count('R')
    p=0;targets=set()
    for i,letter in enumerate(A):
        if first<i<last:targets.add(i+p-a)
        p+=int(letter=='L')
    return b,B,frozenset(v for v in targets if 0<=v<=18)

@lru_cache(None)
def requirements(bank,s,l,r,limits,data):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;delta=k-(Y-h-X);b,lastB,hits=limits
    offers=[1000]*(y+1);prefix=data;pos=[idx for idx,t in enumerate(prefix) if t=='L']
    for q in range(max(1,-delta),min(17,len(pos))):
        m=pos[q];hR=m-q;rem=Y-hR;rr=m-1;pat=tuple(int(v=='R') for v in prefix[m+1:m+4]);v=k-1+q+f
        for sign,base in ((1,b),(-1,lastB)):
            level=q+sign
            if level in hits:continue
            if s<max(12,j+2*x+2,2*j+x+k+q+2,4*b+2-k-level,2*j+4*(x-lastB)+x+k+level+3):continue
            z=k+q+base+2
            for free in range(y+1):
                if offers[free]<=rr+1:continue
                got=bank(z,q+free,rr,rem,pat)
                if got is None:continue
                last,depth,upper,_=got
                if s>=max(v+upper+2,depth+1,rr+depth-h+3,(depth+last+4)//2,last+3,
                       rr+2,k+q-delta+3,(depth+delta+rr-k-q-2)//3+1):
                    offers[free]=rr+1
    return tuple(offers)

def classes(bank,s,l,r,entries):
    bucket=defaultdict(list);a=s+l[2]-l[0]-l[1]
    for entry in entries:
        A,C=entry.split()
        gaps=tuple(map(len,C.split('R')))
        offer=requirements(bank,s,l,r,outer_record(A,a),C)
        bucket[offer,gaps].append(entry)
    return bucket

def compare(A,B):
    return any(size>=need for size,need in zip(B[1],A[0],strict=True))
