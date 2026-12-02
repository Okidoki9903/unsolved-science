"""Check the quadratic constants and exact allocation at the mass threshold."""

import json
from pathlib import Path
import runpy


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parameters(e, k, n):
    g = 3060*k+1
    ell = (g-1)//2
    D = max(3*e,12)
    q = 4*((ell-n)*pow(8,-1,g)%g)
    p = 3*g*(D+1)+3*q+4
    p += (-p)%4
    p += 4*(-(5*(3*(p+3*q)+1)+4)*pow(60,-1,g)%g)
    r = 3*(p+3*q)+1
    A = 3*r+1
    h = 4*g*((2*A+4*g)//(4*g))
    T = A+h
    final = 3*T+1
    final += (n-final)%4
    final += 4*((ell-final)*pow(4,-1,g)%g)
    R = final-2*q
    M, remainder = divmod(n-R,g)
    d = (final-ell)//g+1

    require(g%60==1 and 3032*k<g<=3061*k, "modulus")
    require(0<=q<=4*g-4 and A%4==0 and (5*r+4)%g==0, "seed congruences")
    require(2*A+1<=h<=2*A+4*g and h%(4*g)==0, "front size")
    require(final%4==n%4 and final%g==ell and 3*T+1<=final<=3*T+4*g, "tail")
    require(final-(4*r+2+2*g*D+2*h)>=g, "vacant-strip high margin")
    require(R<=final<=5722*g*e and A<=634*g*e, "seed upper bound")
    require(remainder==M%4==0 and M>=2*d-1, "bulk pairing")
    require(n>=max(e+2*k*R,17167*g*e,379*(378*e+94)), "order threshold")

    least_missed = (n-(378*e+94))//378+1
    require(378*(e+least_missed-1)+94<=n<378*(e+least_missed)+94,
            "one-hub cutoff")
    require(379*least_missed>n, "fallback color mass")
    smallest_heavy = (n-e+k-1)//k
    require(2*(R-e)<=smallest_heavy, "seed cost at largest fan")
    require(n>1516*2*k*M, "residual side can pay the allocation threshold")


def main():
    cases = 0
    for e in (*range(1,21),51,256,1024):
        for k in sorted({2,3,min(7,2*e+1),e+1,2*e+1}):
            for phase in range(16):
                n = 36_000_000*e*k*k+phase
                parameters(e,k,n)
                cases += 1

    tree = runpy.run_path(str(Path(__file__).with_name("check_tree.py")))
    exact_boundary = 0
    for k in range(2,31):
        for p in range(1,k):
            for M in (1,4,53):
                low, high = 2*k*M, (2*k+1)*M
                left = [low//p+int(i<low%p) for i in range(p)]
                right = [high//(k-p)+int(i<high%(k-p)) for i in range(k-p)]
                weights = left+right
                witness = tree["solve"](weights,p,M)
                require(witness is not None, "mass threshold allocation")
                tree["replay"](weights,p,M,witness)
                exact_boundary += 1

    too_small = (2,2,2,2,1)
    require(sum(too_small)==9 and max(too_small)<3 and tree["solve"](too_small,2,3) is None,
            "impossible singleton control")
    return dict(thresholdCases=cases, exactSideMassCases=exact_boundary,
                noSingletonCasesRejected=1)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
