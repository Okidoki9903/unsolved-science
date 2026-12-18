"""Exact extremal shapes and an outward-rounded certificate for their rate."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
import heapq
import json

PREFIX = 64
N = 6000
GRID = 10**16
LO = Fraction(48584,100000)
HI = Fraction(48610,100000)


def ceiling(a,b):
    return -(-a//b)


def ranked_prefix(maximum):
    """Keep floor(log2(maximum/n))+1 distinct witnesses at size n when available."""
    tables = [[], [(Fraction(1), 'x')]]
    harmonic = Fraction()
    for n in range(2,maximum+1):
        harmonic += Fraction(1,n-1)
        candidates = []
        for i in range(1,n//2+1):
            j = n-i
            scale = Fraction(n,i*j)/harmonic
            for a,(pa,left) in enumerate(tables[i]):
                for b,(pb,right) in enumerate(tables[j]):
                    if i==j and a>b:
                        continue
                    same = i==j and a==b
                    probability = scale*pa*pb/(2 if same else 1)
                    candidates.append((probability, '('+left+','+right+')'))
        keep=(maximum//n).bit_length()
        tables.append(heapq.nlargest(keep,candidates,key=lambda x:x[0]))
    return tables


@cache
def full_law(n):
    """Independent ordered growth, summing both orientations into unordered keys."""
    if n==1:
        return {():Fraction(1)}
    h=sum((Fraction(1,t) for t in range(1,n)),Fraction())
    out={}
    for i in range(1,n):
        split=Fraction(n,2*i*(n-i))/h
        for a,pa in full_law(i).items():
            for b,pb in full_law(n-i).items():
                key=tuple(sorted((a,b)))
                out[key]=out.get(key,0)+split*pa*pb
    return out


def parse(s):
    """Read an unlabelled binary witness in (left,right) notation."""
    def walk(i):
        if s[i]=='x':
            return (),i+1
        assert s[i]=='('
        left,i=walk(i+1)
        assert s[i]==','
        right,i=walk(i+1)
        assert s[i]==')'
        return tuple(sorted((left,right))),i+1
    t,last=walk(0)
    assert last==len(s)
    return t


@cache
def evaluate(t):
    if not t:
        return 1,Fraction(1)
    a,b=t
    i,pa=evaluate(a)
    j,pb=evaluate(b)
    h=sum((Fraction(1,k) for k in range(1,i+j)),Fraction())
    return i+j,Fraction(i+j,i*j)*pa*pb/h/(2 if a==b else 1)


def enclose(tables,rate,upper):
    # units represent b_n = maximum shape probability/(n * rate^n).
    values=[0]
    for n in range(1,PREFIX+1):
        z=GRID*tables[n][0][0]/(n*rate**n)
        values.append(ceiling(z.numerator,z.denominator) if upper else z.numerator//z.denominator)
    h=0
    for n in range(2,N+1):
        h += GRID//(n-1) if upper else ceiling(GRID,n-1)
        if n<=PREFIX:
            continue
        # Lower bound uses only unequal sizes. Upper bound permits the full factor
        # two at every root even when the two maximizing child shapes coincide.
        end=n//2 if upper else (n-1)//2
        largest=max(values[i]*values[n-i] for i in range(1,end+1))
        values.append(ceiling(largest,h) if upper else largest//h)
    return values,h


def main():
    tables=ranked_prefix(PREFIX)
    for n in range(1,PREFIX+1):
        trees=[parse(s) for _,s in tables[n]]
        assert len(trees)==len(set(trees))
        for tree,(value,_) in zip(trees,tables[n]):
            assert evaluate(tree)==(n,value)
        if n<=14:
            law=full_law(n)
            assert sum(law.values())==1
            expected=sorted(law.values(),reverse=True)[:len(trees)]
            assert expected==[p for p,_ in tables[n]]
            assert all(law[t]==p for t,(p,_) in zip(trees,tables[n]))
    up,hlo=enclose(tables,HI,True)
    lo,hhi=enclose(tables,LO,False)
    cap=max(up)
    # At n=N+1 the full denominator is H_N >= H_(N-1).
    upper_margin=Fraction(hlo-cap,GRID)
    lower_margin=Fraction(lo[N]-4*(hhi+GRID),GRID)
    assert upper_margin>0 and lower_margin>0
    return {'prefix':PREFIX, 'rate_cutoff':N, 'grid_denominator':GRID,
            'lower_rate':str(LO),'upper_rate':str(HI),
            'upper_cap':str(Fraction(cap,GRID)), 'upper_margin':str(upper_margin),
            'lower_doubling_margin':str(lower_margin),
            'witnesses':[{'leaves':n,'maximum_probability':str(tables[n][0][0]),
                          'unordered_shape':tables[n][0][1]} for n in range(1,PREFIX+1)]}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to execute every certificate check.')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--leaves',type=int,help='Return a single exact maximizing shape at the requested size')
    options=parser.parse_args()
    if options.leaves is None:
        result=main()
    else:
        if options.leaves<1:
            parser.error('--leaves must be positive')
        mass,tree=ranked_prefix(options.leaves)[options.leaves][0]
        assert evaluate(parse(tree))==(options.leaves,mass)
        result={'leaves':options.leaves,'maximum_probability':str(mass),'unordered_shape':tree}
    print(json.dumps(result,indent=2))
