"""Reduction (*): |Blk_alpha(n)| <= |Unr_beta(n+1)| suffices (sigma-symmetry). Search for an injection
Blk_alpha(n) -> Unr_beta(n+1) built from simple moves."""
import sys
from collections import defaultdict
from rooks import gen_all, w, valid, fmt, sub
def single(S):
    s=[r for r,c in S if c==1]; return s[0] if s else 0
def P(S): return {r:c for r,c in S}
def Mset(S): return {c for _,c in S}
def blk_alpha(S):
    b=single(S); return (b+1) in P(S)
def unr_beta(T):
    p=P(T)
    if 1 not in p: return True
    a=p[1]
    return a>=2 and (a-1) in {c for r,c in T if r!=1}
def merge(S):      # single b + (b+1)^m -> (b+1)^(m+1)
    b=single(S)
    if b==0: return None
    m=P(S)[b+1]; return sub(S,[(b,1),(b+1,m)],[(b+1,m+1)])
def collapse(S):   # no single, 1^m -> single (m+1)
    if single(S)!=0: return None
    m=P(S)[1]; return sub(S,[(1,m)],[(m+1,1)])
def onesbump(S):   # 1^a -> 1^(a+1)
    p=P(S)
    if 1 not in p: return None
    return sub(S,[(1,p[1])],[(1,p[1]+1)])
RULES=[('merge',merge),('collapse',collapse),('onesbump',onesbump)]
def test(rules,N,show=6):
    allS=gen_all(N); byn=defaultdict(list)
    for S in allS: byn[w(S)].append(S)
    for n in range(1,N):
        blk=[S for S in byn[n] if blk_alpha(S)]
        unr=[T for T in byn[n+1] if unr_beta(T)]
        img={}; stuck=[]; coll=[]
        for S in blk:
            T=None
            for name,r in rules:
                U=r(S)
                if U is not None and valid(U) and w(U)==n+1 and unr_beta(U): T=(U,name); break
            if T is None: stuck.append(fmt(S)); continue
            if T[0] in img: coll.append((fmt(S),T[1],fmt(img[T[0]][0]),img[T[0]][1]))
            else: img[T[0]]=(S,T[1])
        print('n=%d |Blk|=%d |Unr|=%d stuck=%d %s coll=%d %s'%(n,len(blk),len(unr),len(stuck),stuck[:show],len(coll),coll[:2]))
if __name__=='__main__':
    test(RULES,int(sys.argv[1]))
