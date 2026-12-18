"""Recursive injection Phi: T(n) -> T(n+1) peeling the largest-part block. Rook model (part, mult)."""
import sys
from functools import lru_cache
from collections import defaultdict
from rooks import gen_all, w, valid, fmt
sys.setrecursionlimit(100000)
STATS=defaultdict(int)
def blocks(S): return sorted(S, key=lambda b: -b[0])
def make(Sset): return frozenset(Sset)
@lru_cache(maxsize=None)
def Phi(S):
    if not S: return frozenset({(1,1)}), 'base'
    bl=blocks(S); p,m=bl[0]
    if m==1:
        return make((set(S)-{(p,1)})|{(p+1,1)}), 'L'
    rest=make(set(S)-{(p,m)})
    Tr,_=Phi(rest)
    if Tr is not None and all(q<p for q,_ in Tr) and all(mm!=m for _,mm in Tr):
        return make(set(Tr)|{(p,m)}), 'rec'
    for name,cand in FALLBACKS(S,p,m,rest):
        if cand is not None and valid(cand) and w(cand)==w(S)+1:
            return cand, name
    return None, 'stuck'
def FALLBACKS(S,p,m,rest):
    yield 'M1', make((set(S)-{(p,m)})|{(p,m-1),(p+1,1)}) if m>=2 else None
def test(N,show=6):
    allS=gen_all(N); byn=defaultdict(list)
    for S in allS: byn[w(S)].append(S)
    for n in range(0,N):
        img={}; stuck=[]; coll=[]
        for S in byn[n]:
            T,how=Phi(S)
            if T is None: stuck.append(fmt(S)); continue
            if T in img: coll.append((fmt(S),how,fmt(img[T][0]),img[T][1]))
            else: img[T]=(S,how)
        if stuck or coll: print('n=%d f=%d stuck=%d %s coll=%d %s'%(n,len(byn[n]),len(stuck),stuck[:show],len(coll),coll[:2]))
if __name__=='__main__':
    test(int(sys.argv[1]))
