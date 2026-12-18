"""Arbitrary loads on internal joints of one parity at hooked orders 7,11 mod 12."""
from itertools import groupby,combinations
from random import Random

SMALL={
    "LRLLLR":[(22,20,0),(19,1,0),(19,14,2),(18,8,2),(17,10,2),(16,13,2),(16,12,3)],
    "LRLLRL":[(22,20,0),(19,1,0),(19,7,2),(18,8,2),(17,10,2),(17,14,3),(16,12,3)],
    "LRLRLR":[(22,20,0),(19,1,0),(19,7,2),(18,12,2),(18,11,3),(17,14,3),(17,13,4)],
    "RLLLLR":[(0,19,22),(0,2,20),(3,16,20),(4,10,20),(5,12,20),(6,11,20),(6,7,18)],
    "RLLRLR":[(0,20,22),(0,1,19),(2,14,19),(3,9,19),(3,10,18),(4,7,18),(4,8,17)],
}

def exceptional(s):
    m=s-1
    top=12*m+10
    rows=[(top,2*m+1)]
    rows.extend((12*m+8-j,4*m+1-2*j-2*(j>=m)) for j in range(2*m-1))
    rows.extend([(10*m+8,4*m+3),(9*m+8,1)])
    rows.extend((8*m+6-j,4*m+2-2*j) for j in range(2*m+1))
    answer=[]
    for i,(width,gap) in enumerate(rows):
        r=top-int(i>=2)-int(i>=len(rows)-2)
        l=r-width
        v=r-gap if i in (0,1,2*m) else l+gap
        answer.append(tuple(top-x for x in (l,v,r)))
    return answer


def build(s,word):
    n=4*s-1
    assert s>=2 and len(word)==n-1 and 'RR' not in word and word[0]!=word[1] and word[-1]!=word[-2]
    if s==2:return SMALL[min(word,word[::-1])]
    for w in (word,word[::-1]):
        if w[2*s-1]!='L':continue
        u=w[:2*s-1].count('L')+(w[0]=='L')
        if u>=2*s-1:continue
        intervals=[(12*s-2,4*s-1,'A')]
        intervals.extend((12*s-3-i,4*s-2-2*i,'B') for i in range(1,2*s-1))
        intervals.extend([(10*s-2,4*s-2,'H'),(8*s-2,2*s-1,'F')])
        intervals.extend((8*s-2-j,4*s-1-2*j-2*(j>=s),'D') for j in range(1,2*s-2))
        l=0;r=12*s-2;rows=[]
        for i,(width,g,role) in enumerate(intervals):
            if i and w[i-1]=='L':l=r-width
            else:r=l+width
            v=l+g if role=='D' or (role=='B' and l+g<=u+2*s-1) else r-g
            rows.append((l,v,r))
        F=u+8*s-1
        if sum(v==F for _,v,_ in rows)>1:continue
        P=rows[-1][1]
        rows.append((P-1,P,P+5*s-1))
        if w[0]=='L':rows=[tuple(12*s-2-x for x in row) for row in rows]
        return rows
    if word=='LR'+'L'*(n-5)+'RL':return exceptional(s)
    raise ValueError("outside the proved sufficient classes")


def audit(rows,w):
    n=len(rows);lengths=[];joints=[];short=[];positions=[]
    vertices=set()
    for i,row in enumerate(rows):
        shared=set(row)&vertices
        assert len(shared)==(i>0)
        if i:
            assert shared<=set(rows[i-1])
            joints.append(shared.pop())
        vertices.update(row)
        gap,a,b=sorted(abs(x-y) for x,y in combinations(row,2))
        short.append(gap);positions.extend((a-n,b-n));lengths.extend((gap,a,b))
    assert len(vertices)==2*n+1 and vertices<=set(range(3*n))|{3*n+1}
    assert sorted(lengths)==[*range(1,3*n),3*n+1]
    assert sorted(short)==list(range(1,n+1)) and sorted(positions)==[*range(1,2*n),2*n+1]
    expected=[len(list(g)) for _,g in groupby(w)]
    runs=[len(list(g)) for _,g in groupby(joints)]
    assert runs in (expected,expected[::-1]) and len(runs)==len(set(joints))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    rng=Random(1634);cnt=0
    from itertools import product
    for letters in product("LR",repeat=6):
        w="".join(letters)
        if "RR" not in w and w[0]!=w[1] and w[-1]!=w[-2]:audit(build(2,w),w);cnt+=1
    for s in (3,5,6,8,12,23,60,101):
        n=4*s-1
        for p in (0.02,0.12,0.35,0.7,1.0):
            for _ in range(40):
                w='LR' if rng.randrange(2) else 'RL'
                while len(w)<n-2:
                    w+='R' if w[-1]=='L' and rng.random()<p else 'L'
                w+=('L' if w[-1]=='R' else 'R')
                audit(build(s,w),w);cnt+=1
        w='LR'+'L'*(n-5)+'RL';audit(build(s,w),w);cnt+=1
    print(cnt,"literal degree sequences, hook ranges and full spectra")
