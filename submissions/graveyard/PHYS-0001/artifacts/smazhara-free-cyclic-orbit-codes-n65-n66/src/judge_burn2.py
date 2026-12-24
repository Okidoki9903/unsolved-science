# judge: independent counts for Z13 x 5 low words (weight 1..6)
import itertools, math
from math import comb
N,M,W=13,5,6
# shift classes of subsets of Z13 by weight
def canon(s): return min(tuple(sorted((x+t)%N for x in s)) for t in range(N))
cls={w:set(canon(c) for c in itertools.combinations(range(N),w)) for w in range(W+1)}
ncls=[len(cls[w]) for w in range(W+1)]; print("necklace classes",ncls)
full=[comb(N,w) for w in range(W+1)]
# shift orbits of words
def polymul(a,b): 
    r=[0]*(W+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=W: r[i+j]+=x*y
    return r
p=[1]+[0]*W
for _ in range(M): p=polymul(p,ncls)
print("shift orbits weight1..6:",sum(p[1:]))
# ordered pairs (a1,a2) mod diagonal Z13^5: sum over a1 orbit of a2 mod stabiliser (shifts of blocks a1 misses)
tot=0
for touched in itertools.product([0,1],repeat=M):
    # a1 orbits with exactly this touched set
    q=[1]+[0]*W
    for t in touched:
        q=polymul(q,[0]+ncls[1:] if t else [1]+[0]*W)
    n1=sum(q[1:])
    r=[1]+[0]*W
    for t in touched: r=polymul(r, full if t else ncls)
    tot+=n1*sum(r[1:])
print("ordered pairs mod shifts:",tot, "incl a2=0:",)
# classes under Z13^5 x| (Z12 x S5): Burnside
def fixed_cls(u,w): return sum(1 for c in cls[w] if canon([(u*x)%N for x in c])==c)
tot=0; cnt=0
perms=list(itertools.permutations(range(M)))
for u in range(1,N):
    for pi in perms:
        # cycles
        seen=[0]*M; q=[1]+[0]*W
        for i in range(M):
            if seen[i]: continue
            L=0;j=i
            while not seen[j]: seen[j]=1;j=pi[j];L+=1
            uL=pow(u,L,N)
            f=[0]*(W+1)
            for w in range(W+1):
                if L*w<=W: f[L*w]=fixed_cls(uL,w)
            q=polymul(q,f)
        tot+=sum(q[1:]); cnt+=1
print("classes under full group:",tot/cnt)
