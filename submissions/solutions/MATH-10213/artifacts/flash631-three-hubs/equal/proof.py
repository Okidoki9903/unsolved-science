"""All-parameter verification by one-variable integer intervals; optional Lean replay."""
from dataclasses import dataclass
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from math import gcd
import json
import sys


@dataclass(frozen=True)
class Linear:
    m:int=0
    i:int=0
    c:int=0
    def __add__(self,y):
        if isinstance(y,int): y=Linear(c=y)
        return Linear(self.m+y.m,self.i+y.i,self.c+y.c)
    __radd__=__add__
    def __mul__(self,y):return Linear(self.m*y,self.i*y,self.c*y)
    __rmul__=__mul__
    def __sub__(self,y):return self+(-1*y)
    def __rsub__(self,y):return -1*self+y
    def value(self,m,i=0):return self.m*m+self.i*i+self.c
    def lean(self,name='i'):
        terms=[]
        for coeff,var in ((self.m,'m'),(self.i,name),(self.c,'')):
            if not coeff:continue
            size=abs(coeff)
            term=str(size) if not var else var if size==1 else f'{size}*{var}'
            sign=('-' if coeff<0 else '') if not terms else ('-' if coeff<0 else '+')
            terms.append(sign+term)
        return ''.join(terms) or '0'


m=Linear(m=1)
i=Linear(i=1)
Z=Linear()
states=[(a,b,h) for a,b in permutations(permutations((-1,0,1)),2)
        if sorted(y-x for x,y in zip(a,b))==[-1,0,1] for h in product(range(2),repeat=3)]


def table(odd):
    if odd:
        return [(4*m+i+2,8*m-i+2,2*m-1,44),(2*m+1,6*m+2,Z,50),
                (2*m+2,4*m+1,Z,49),(i+1,4*m-i,m-2,93),
                (m,3*m+1,Z,27),(m+1,m+2,Z,86),(m+i+3,3*m-i,m-3,86)]
    return [(4*m+i,8*m-i,2*m-1,44),(2*m+1,6*m,Z,5),
            (2*m,4*m-1,Z,28),(i+1,4*m-2-i,m-2,29),(m,m+1,Z,86),
            (m+i+2,3*m-1-i,m-3,86)]


def fan(t,p,q,state):
    a,b,h=states[state]
    M=9*t+3
    for j,(c,sign) in enumerate(((0,1),(1,1),(M,-1))):
        x,y=3*(t+p)+a[j],3*(t+q)+b[j]
        yield c,c+sign*y,c+sign*(y-x if h[j] else x)


def feasible(*lines):
    """Existence of integer k>=0 with b+a*k>=0 for every line (b,a)."""
    lo,hi=0,None
    for b,a in lines:
        if a>0:lo=max(lo,-(b//a))
        elif a<0:hi=b//(-a) if hi is None else min(hi,b//(-a))
        elif b<0:return False
    return hi is None or lo<=hi


def endpoints(value,upper,base,indexmod,step):
    lo=indexmod
    hi=upper.value(base)-(upper.value(base)-indexmod)%step
    low=value.value(base,lo),12*value.m
    high=value.value(base,hi),12*(value.m+value.i*upper.m)
    width=(hi-lo,12*upper.m)
    return (low,high,width) if value.i>=0 else (high,low,width)


def sub(a,b):return (a[0]-b[0],a[1]-b[1])


def classes(value,upper,base):
    if value.i and 12%abs(value.i):
        raise ArithmeticError('step does not divide the modulus')
    if value.i==0 and upper!=Z:
        raise ArithmeticError('unexpected multiple identical labels in a row')
    step=12//gcd(12,abs(value.i))
    for rem in range(step):
        yield endpoints(value,upper,base,rem,step)


def verify(name,rows,bottom,top,lean,minimum=2):
    for base in range(minimum,minimum+12):
        pieces=[(tag,e) for tag,(v,n) in enumerate(rows) for e in classes(v,n,base)]
        low=(bottom.value(base),12*bottom.m)
        high=(top.value(base),12*top.m)
        for j,(tag,(a,b,w)) in enumerate(pieces):
            if feasible(w,sub((low[0]-1,low[1]),a)) or feasible(w,sub(b,(high[0]+1,high[1]))):
                raise ArithmeticError((name,tag,'out of range',base))
            for tag2,(c,d,v) in pieces[:j]:
                if a[0]%12==c[0]%12 and feasible(w,v,sub(b,c),sub(d,a)):
                    raise ArithmeticError((name,tag,tag2,'collision',base))
    if lean is None:return
    def hypotheses(uses):
        active=[(index,n) for index,n in uses if n!=Z]
        args=' '.join(['m']+[index for index,n in active])
        return f'({args}:Int)(h:{minimum}≤m)'+''.join(f'({index}0:0≤{index})({index}1:{index}≤{n.lean()})' for index,n in active)
    for j,(v,n) in enumerate(rows):
        hyp=hypotheses([('i',n)])
        lean.append(f'private theorem {name}B{j}{hyp}:{bottom.lean()}≤{v.lean()} ∧ {v.lean()}≤{top.lean()} := by constructor <;> omega')
    for j,k in combinations_with_replacement(range(len(rows)),2):
        v,n=rows[j]; u,l=rows[k]
        if j==k and n==Z:continue
        hyp=hypotheses([('i',n),('j',l)])
        if j==k:hyp+='(hd:i≠j)'
        lean.append(f'private theorem {name}D{j}_{k}{hyp}:{v.lean()}≠{u.lean("j")} := by omega')


def small():
    for t,pairs,which in [
        (1,[(1,2)],[1]),
        (4,[(1,2),(4,6),(5,8),(3,7)],[0,5,26,84]),
        (5,[(8,9),(1,3),(4,7),(2,6),(5,10)],[0,0,42,50,43])]:
        M=9*t+3
        vertices=[0,1,M]
        edges=[1,M-1,M]
        for (p,q),k in zip(pairs,which):
            for h,a,b in fan(t,p,q,k):
                vertices.extend((a,b))
                edges.extend((abs(h-a),abs(h-b),abs(a-b)))
        if len(set(vertices))!=6*t+3 or min(vertices)!=0 or max(vertices)!=M or sorted(edges)!=list(range(1,M+1)):
            raise ArithmeticError(('bad small case',t))


def main():
    small()
    lean=['import Std','set_option linter.unusedVariables false','set_option maxHeartbeats 1500000','namespace EqualThree'] if len(sys.argv)>1 else None
    for odd in (0,1):
        t=4*m+odd
        M=9*t+3
        slots=[]; gaps=[]; marks=[(Z,Z),(Z+1,Z),(M,Z)]
        for p,q,n,k in table(odd):
            slots.extend(((p,n),(q,n)))
            gaps.append((q-p,n))
            for _,a,b in fan(t,p,q,k):marks.extend(((a,n),(b,n)))
        # Number of pairs is t for every m>=2; a row with upper -1 is empty.
        if sum((n+1 for _,n in gaps),Z)!=t:raise ArithmeticError('pair count')
        verify(f'slots{odd}',slots,Z+1,2*t,lean)
        verify(f'gaps{odd}',gaps,Z+1,t,lean)
        verify(f'vertices{odd}',marks,Z,M,lean)
    out={'universalClasses':['t=4m, m>=2','t=4m+1, m>=2'],'smallGracefulCases':[1,4,5],
         'residuesForM':12,'allPairSlotsGapsAndVertexLabels':'bounded and distinct'}
    if lean is not None:
        lean.append('end EqualThree')
        Path(sys.argv[1]).write_text('\n'.join(lean)+'\n',encoding='utf8',newline='\n')
        out['generatedLeanTheorems']=sum(x.startswith('private theorem') for x in lean)
    print(json.dumps(out))


if __name__=='__main__':main()
