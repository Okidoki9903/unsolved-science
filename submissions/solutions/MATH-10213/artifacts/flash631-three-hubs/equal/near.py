"""All-order arithmetic for the three-hub near-graceful construction."""
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from proof import Linear,m,i,Z,states,verify


def langford(odd):
    if odd:
        regular=[(4*m+i+2,8*m-i+2,m-1),(5*m+i+3,7*m-i+1,m-3),
                 (i+2,4*m-i-1,m-3),(m+i+4,3*m-i-1,m-5)]
        special=[(m,m+3),(2*m+3,4*m),(m+2,3*m+1),(Z+1,2*m+1),(4*m+1,6*m+2),
                 (2*m+2,6*m+1),(m+1,5*m+2),(3*m,7*m+2),(2*m,6*m+3)]
    else:
        regular=[(4*m+i+1,8*m-i-1,m-2),(5*m+i+1,7*m-i-1,m-3),
                 (i+1,4*m-i-2,m-3),(m+i+3,3*m-i-2,m-5)]
        special=[(m-1,m+2),(2*m+2,4*m-1),(2*m+1,4*m),(m,3*m),(6*m-1,8*m),
                 (m+1,5*m),(2*m,6*m),(3*m-1,7*m),(2*m-1,6*m+1)]
    return regular+[(a,b,Z) for a,b in special]


def vertices(k,p,q,s,centers):
    a,b,h=states[s]
    for j,(hub,sgn) in enumerate(zip(centers,(1,1,-1))):
        x=3*(k+2+p)+a[j]
        y=3*(k+2+q)+b[j]
        yield hub+sgn*y
        yield hub+sgn*(y-x if h[j] else x)


SEEDS=[
    [(0,1,-5),(0,-7,-10),(0,-11,-15),(1,6,-14),(1,7,-13),(-5,2,-3),(-5,3,-12)],
    [(0,1,-6),(0,4,-12),(0,-9,-15),(1,6,-8),(1,-11,-14),(-6,2,-13),(-6,3,5)]]
RULES=[[45,42,27,86,86,86,24,54,36,50,55,54,90],[90,92,19,38,38,6,38,34,93,0,0,0,0]]


def check_seed(seed):
    symbols={a for tri in seed for a in tri}
    if len(symbols)!=15:raise ArithmeticError('seed vertex count')
    if sorted(tri[0] for tri in seed[1:])!=sorted(list(seed[0])*2):
        raise ArithmeticError('seed incidence')
    d=[]
    for tri in seed:
        for a,b in combinations(tri,2):
            if (a>=0)==(b>=0):d.append((0,abs(a-b)))
            else:d.append((1,-min(a,b)-max(a,b)))
    if sorted(d)!=[(0,z) for z in range(1,8)]+[(1,z) for z in [*range(1,14),15]]:
        raise ArithmeticError('seed edge weights')
    return symbols


def check_small(t,tris):
    bound=9*t+4
    hubs=tris[0]
    if len(hubs)!=3 or len(set(hubs))!=3 or len(tris)!=3*t+1:
        raise ArithmeticError('small graph size')
    if sorted(a[0] for a in tris[1:])!=sorted(hubs*t):
        raise ArithmeticError('small hub incidences')
    private=[v for _,a,b in tris[1:] for v in (a,b)]
    if len(set(private))!=6*t or set(private)&set(hubs):
        raise ArithmeticError('small private vertices')
    if any(type(v)!=int or not 0<=v<=bound for v in hubs+private):
        raise ArithmeticError('small vertex label range')
    diffs=sorted(abs(a-b) for tri in tris for a,b in combinations(tri,2))
    if diffs!=[*range(1,bound-1),bound]:
        raise ArithmeticError('small signed differences')


def main():
    small=json.loads(Path(__file__).with_name('near_small.json').read_bytes())
    if sorted(map(int,small))!=[2,3,6,7,10,11,14,15]:raise ArithmeticError('small order coverage')
    for t,tris in small.items():check_small(int(t),tris)
    lean=['import Std','set_option linter.unusedVariables false','namespace NearArithmetic'] if len(sys.argv)>1 else None
    for odd,(seed,rules) in enumerate(zip(SEEDS,RULES)):
        k=4*m+odd
        N=9*k+7
        def decode(a):return N-a if a<0 else Z+a
        hubs=list(map(decode,seed[0]))
        marks=[(decode(a),Z) for a in sorted(check_seed(seed))]
        pos=[];gaps=[]
        for (p,q,n),s in zip(langford(odd),rules,strict=True):
            pos.extend(((p,n),(q,n)))
            gaps.append((q-p,n))
            marks.extend((v,n) for v in vertices(k,p,q,s,hubs))
        if sum((n+1 for _,n in gaps),Z)!=k:raise ArithmeticError('bulk count')
        verify(f'positions{odd}',pos,Z+1,2*k,lean,4)
        verify(f'gaps{odd}',gaps,Z+3,k+2,lean,4)
        verify(f'labels{odd}',marks,Z,N+15,lean,4)
    if lean is not None:
        lean.append('end NearArithmetic')
        Path(sys.argv[1]).write_text('\n'.join(lean)+'\n',encoding='utf8',newline='\n')
    print(json.dumps({'allNearGracefulClasses':['t=4m+2','t=4m+3'],
                      'universalFromM':4,'checkedSmallLoads':sorted(map(int,small)),
                      'generatedLeanTheorems':sum(line.startswith('private theorem') for line in lean) if lean else 0}))


if __name__=='__main__':main()
