"""Rook model: Wilf partition = frozenset of (row, col) = (part, multiplicity), distinct rows & cols; weight sum r*c.
Candidate +1 moves and an injectivity tester."""
import sys
from collections import defaultdict
sys.setrecursionlimit(10000)
def gen_all(N):
    out=[]
    def rec(n,minr,usedc,cur):
        out.append(frozenset(cur))
        r=minr
        while r<=n:
            c=1
            while r*c<=n:
                if c not in usedc:
                    cur.append((r,c)); usedc.add(c); rec(n-r*c,r+1,usedc,cur); usedc.discard(c); cur.pop()
                c+=1
            r+=1
    rec(N,1,set(),[]); return out
def w(S): return sum(r*c for r,c in S)
def valid(S):
    rs=[r for r,_ in S]; cs=[c for _,c in S]
    return all(r>=1 and c>=1 for r,c in S) and len(set(rs))==len(rs) and len(set(cs))==len(cs)
def rows(S): return {r for r,_ in S}
def cols(S): return {c for _,c in S}
def maxcol(S): return max(S,key=lambda rc:rc[1]) if S else None
def sub(S,rem,add): return frozenset((set(S)-set(rem))|set(add))
# --- moves -----------------------------------------------------------------
def R1(S):   # top-column rook in row 1 moves right
    t=maxcol(S)
    if t is None or t[0]!=1: return None
    return sub(S,[t],[(1,t[1]+1)])
def R2(S):   # top-column rook (v,C), v>=2: split into (v-1,C),(1,C+1)
    t=maxcol(S)
    if t is None or t[0]<2: return None
    v,C=t
    return sub(S,[t],[(v-1,C),(1,C+1)])
def alpha(S):  # column-1 rook up one row, else add (1,1)
    c1=[r for r,c in S if c==1]
    if c1: return sub(S,[(c1[0],1)],[(c1[0]+1,1)])
    return sub(S,[],[(1,1)])
def beta(S):   # row-1 rook right one column, else add (1,1)
    r1=[c for r,c in S if r==1]
    if r1: return sub(S,[(1,r1[0])],[(1,r1[0]+1)])
    return sub(S,[],[(1,1)])
def splits(S):  # all (x,c)->(x-1,c)+(1,c+1)
    for (x,c) in sorted(S,key=lambda rc:-rc[1]):
        if x>=2: yield sub(S,[(x,c)],[(x-1,c),(1,c+1)])
def dsplits(S): # all (x,c)->(x,c-1)+(x+1,1)
    for (x,c) in sorted(S,key=lambda rc:-rc[0]):
        if c>=2: yield sub(S,[(x,c)],[(x,c-1),(x+1,1)])
fmt=lambda S:' '.join('%d^%d'%(r,c) for r,c in sorted(S))
def choose(rules,S,n):
    for name,r in rules:
        res=r(S)
        cands=[res] if (res is None or isinstance(res,frozenset)) else list(res)
        for T in cands:
            if T is not None and valid(T) and w(T)==n+1: return T,name
    return None,None
def test(rules,N,show=4,quiet=False):
    allS=gen_all(N); byn=defaultdict(list)
    for S in allS: byn[w(S)].append(S)
    summary=[]
    for n in range(1,N):
        img={}; stuck=[]; coll=[]
        for S in byn[n]:
            T,name=choose(rules,S,n)
            if T is None: stuck.append(S); continue
            if T in img: coll.append((fmt(S),name,fmt(img[T][0]),img[T][1],fmt(T)))
            else: img[T]=(S,name)
        summary.append((n,len(stuck),len(coll)))
        if (stuck or coll) and not quiet:
            print('n=%d f=%d stuck=%d coll=%d | %s | %s'%(n,len(byn[n]),len(stuck),len(coll),[fmt(S) for S in stuck[:show]],coll[:2]))
    return summary
BASE=[('R1',R1),('R2',R2),('alpha',alpha)]
if __name__=='__main__':
    N=int(sys.argv[1])
    for name,rules in [('base',BASE),('base+beta',BASE+[('beta',beta)]),('base+splits',BASE+[('split',splits)]),
                       ('base+dsplits',BASE+[('dsplit',dsplits)]),('base+beta+splits+dsplits',BASE+[('beta',beta),('split',splits),('dsplit',dsplits)])]:
        s=test(rules,N,quiet=True)
        bad=[(n,a,b) for n,a,b in s if a or b]
        print('%-28s first problems: %s'%(name,bad[:6]))
def merge(S):   # (b,1) + (b+1,m) -> (b+1,m+1)
    c1=[r for r,c in S if c==1]
    if not c1: return None
    b=c1[0]; m=[c for r,c in S if r==b+1]
    if not m: return None
    return sub(S,[(b,1),(b+1,m[0])],[(b+1,m[0]+1)])
def dmerge(S):  # (1,a) + (m,a+1) -> (m+1,a+1)
    r1=[c for r,c in S if r==1]
    if not r1: return None
    a=r1[0]; m=[r for r,c in S if c==a+1]
    if not m: return None
    return sub(S,[(1,a),(m[0],a+1)],[(m[0]+1,a+1)])
def sig(S): return frozenset((c,r) for r,c in S)
def sigma_rule(rule):
    def g(S):
        res=rule(sig(S))
        if res is None: return None
        if isinstance(res,frozenset): return sig(res)
        return (sig(T) for T in res)
    g.__name__='s'+rule.__name__
    return g
