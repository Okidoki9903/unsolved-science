"""Test whether the clearing front can avoid a chosen transport branch."""
from itertools import accumulate
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
E=run_path(str(HERE/"overlap.py"))


def available(m,p,A,bit):
    def count(j):
        return (2*m-j-A(j)-(1-bit(p))) if j<=p else (2*m-j-1-A(j+1))
    k=(2*m-1)//3
    o={2*m-2*j-count(j) for j in range(k-5,k+1)}
    bonus=lambda j:1-bit(j+(j>=p))
    return not {bonus(m),bonus(m-1)}<=o


def actual(m):
    for kind,_,ways,lo,w,tail in E["half_states"](m,True):
        k=(2*m-1)//3
        partial=[0,*accumulate(w)]
        bits=lambda i:w[i-lo]
        A=lambda i:tail+partial[-1]-partial[i-lo]
        locations={*range(k-7,k+6),*range(m-5,m+2)}
        out=any(available(m,p,A,bits) for p in locations if bits(p)==bits(p+1))
        yield kind,out,ways


def universal(m):
    k=(2*m-1)//3
    lo,hi=k-7,k+7
    extras=list(E["words"](4))
    windows={x:[a for a in E["words"](8) if a[2:6]==x] for x in extras}
    for near in E["words"](hi-lo):
        head=[0,*accumulate(near)]
        seeds={j+head[j-lo]+5-b for j in range(k-5,k) for b in (0,1)}
        for start in seeds:
            A={j:start-head[j-lo] for j in range(lo,hi+1)}
            for extra in extras:
                if not E["failures"](m,A.__getitem__,extra[2:],extra[:2]):
                    continue
                kind=E["cross_type"](m,A.__getitem__,extra[:2])
                if kind is None:
                    continue
                for middle in windows[extra]:
                    bits=lambda i:near[i-lo] if lo<=i<hi else middle[i-(m-5)]
                    positions={*range(k-7,k+6),*range(m-5,m+2)}
                    out=any(available(m,p,A.__getitem__,bits) for p in positions if bits(p)==bits(p+1))
                    yield kind,out,1


def check():
    cases=[]
    split=[(m,actual) for m in range(22,36)]+[(m,universal) for m in (120,121,122)]
    for m,func in split:
        bad=set()
        for kind,clear,_ in func(m):
            if not clear:
                bad.add(kind)
        if any(E["compatible"](a,b) for a in bad for b in bad):
            raise ValueError("a compatible half pair lacks an O'Keefe deletion",m,bad)
        cases.append(m)
    return cases
