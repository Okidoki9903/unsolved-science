"""Independent run-count replay of the 32-step cap-set matrix. Run with python -B."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from certify import ROWS, ROUNDS, prices

if not __debug__:
    raise RuntimeError("Run without optimization")

# Bit order is S, complemented destination, seven, seven, scalar, seven, seven, seven.
def data(r):
    i, k, a, b, c, d, e, f = map(int, f"{r:08b}"[::-1])
    j = 1 - k
    h = int(r.bit_count() != 4)
    return (i, j, h, a+b+d+e+f, 1-c, d, (i-j if i!=j else h))

def triples():
    assert len(set(r>>2 for r in ROWS)) == len(ROWS) == 27
    live = {1:set(), 2:set()}
    hist = Counter()
    for x,y,z in product(ROWS, repeat=3):
        if x == y == z:
            continue
        witnesses = ((x&y)|(y&z)|(z&x)) & ~(x&y&z)
        assert witnesses and witnesses<256
        if witnesses>=4:
            continue
        s = (x&1)+(y&1)+(z&1)
        t = 3-((x&2)+(y&2)+(z&2))//2
        assert s==2 or t==1
        if s!=t:
            continue
        triple = x,y,z
        live[s].update(triple)
        gain = 3-s-sum(data(r)[2] for r in triple)
        need = sum(data(r)[6] for r in triple)
        if s==2:
            assert gain<=0 and gain<need
        hist[s,gain,gain-need]+=1
    print("ordered state,gain,adjusted gain", sorted(hist.items()))
    for rows in live.values():
        assert set(ROWS)-rows=={236}
    assert Counter(data(r)[:5] for r in ROWS) == {
        (0,0,0,3,1):5,(0,0,1,0,0):1,(0,1,0,3,0):5,(0,1,1,5,1):1,
        (1,0,0,2,1):5,(1,1,0,2,0):5,(1,1,1,4,1):5}

def paths(i,j):
    # Number of visits to 0 and 1, viewed as alternating runs of identical ports.
    def distribute(loops,runs):
        return comb(loops+runs-1,loops) if runs else int(loops==0)
    counts = {}
    for switches in range(i^j,16,2):
        up = (switches+j-i)//2
        dn = switches-up
        for zero in range(16-switches):
            one = 15-switches-zero
            n = distribute(zero,dn+1-i)*distribute(one,up+i)
            if n:
                counts[zero,up,dn,one] = n
    assert sum(counts.values())==2**14
    return counts

def coefficients():
    # Cut at times 0 and 16. The remaining two 15-edge paths are independent.
    halves = {(i,j):paths(i,j) for i,j in product(range(2), repeat=2)}
    heads = Counter()
    for x,y in product(ROWS,repeat=2):
        i,j,h,m,out,_,theta=data(x)
        k,l,w,n,scalar,emb,_=data(y)
        heads[j,k,l,i,2*out+emb,m+n-emb,scalar,2-i-k,h+w+theta,236 in (x,y)] += 1
    port_counts = {}
    for ports in product(range(2),repeat=4):
        left,right = halves[ports[:2]], halves[ports[2:]]
        ways = Counter()
        for (a,b,c,d),u in left.items():
            for (e,f,g,h),v in right.items():
                ways[a+e,b+f,c+g,d+h] += u*v
        assert sum(ways.values())==2**28
        port_counts[ports]=ways
    polys=[Counter() for _ in range(4)]
    unrestricted=0
    for ports,ways in port_counts.items():
        special=[(key[4:],val) for key,val in heads.items() if key[:4]==ports]
        for (a,b,c,d),walks in ways.items():
            # a,b,c,d count 00,01,10,11. Exceptional rows on 00,01,11
            # occur r,u,v times respectively. On 01 the exception is 236.
            for r,u,v in product(range(a+1),range(b+1),range(d+1)):
                n=walks*comb(a,r)*comb(b,u)*comb(d,v)*5**(30-r-u)
                M=3*(a-r+b)+2*(u+c+d+v)
                S=a-r+u+c+v
                for (idx,marked,scalar,zeros,cost,blocked),w in special:
                    unrestricted += n*w
                    if blocked or u or (zeros+a+b<=21 and zeros+a+b>=cost+r+u+v):
                        polys[idx][M+marked,S+scalar]+=n*w
    # Total before restrictions equals tr([[6,6],[5,10]]^32), via Cayley-Hamilton.
    x,y=2,16
    for _ in range(31):
        x,y=y,16*y-30*x
    assert unrestricted==y
    print("unrestricted",unrestricted)
    print("admitted by color", [sum(c.values()) for c in polys])
    output=[]
    for c in polys:
        assert all(0<=m<=159 and 0<=s<=31 for m,s in c)
        arr=[0]*160
        for (m,s),n in c.items():
            arr[m]+=n<<s
        output.append(arr)
    print("terms per color",list(map(len,polys)))
    print("scalar-weighted counts",list(map(sum,output)))
    return output


def certify_crosscheck(C):
    import certify
    old = certify.S,certify.AUX
    try:
        # One exact polynomial identity check by Kronecker substitution.
        # Every coefficient is below 27**32*2**31 < 2**192.
        certify.S,certify.AUX = 1,F(1)
        actual=certify.matrix(1<<192,-63,False)
        expected=[sum(c<<(192*m) for m,c in enumerate(arr)) for arr in C]
        assert expected==actual and 27**32*2**31 < 2**192
        print("all scalar-weighted polynomial coefficients match certify.matrix")
    finally:
        certify.S,certify.AUX=old

def spectral(C):
    scale=10**25
    def bound(x,y,up):
        # First round both alphabet weights outward on a rational grid.
        direction=-1 if up else 1
        def round_out(u):
            return direction*((direction*u*scale)//1)
        a,b=round_out(x),round_out(64+y)
        monomials=[a**m*b**(159-m) for m in range(160)]
        entries=[sum(c*p for c,p in zip(arr,monomials)) for arr in C]
        assert min(entries)>0
        # Bound unnormalized spectral radius, using integer square roots.
        a,b,c,d=entries
        numerator=a+d+isqrt((a-d)**2+4*b*c)+int(up)
        return F(numerator,2*scale**159)
    t=F(1000001,10**6)
    seed=F(2)
    for next_z,witness in ROUNDS:
        x,y=prices(seed,witness)
        low=bound(x,y,False)
        upper=[bound(x*t**i,y*t**j,True) for i,j in ((-718,9),(6,-137))]
        target=F(next_z)
        assert low>max(*upper,target**1144)
        lo,hi=10**16,3*10**16
        while hi-lo>1:
            mid=(lo+hi)//2
            if F(mid,10**16)**1144<low:
                lo=mid
            else:
                hi=mid
        print("seed",seed,"lower root in 1e-16",lo,"tilt upper / main lower, ceiling in 1e-12",[-(-a*10**12//low) for a in upper])
        seed=target

if __name__=="__main__":
    triples()
    C=coefficients()
    spectral(C)
    certify_crosscheck(C)
