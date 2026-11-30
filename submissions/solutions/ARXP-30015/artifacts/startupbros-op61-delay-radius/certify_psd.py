"""Exact certificate: M = lam*(I - u u^T), u rational unit vector (stereographic), lam rational, so M is symmetric PSD with
eigenvalues lam, lam, 0 and rho(M) = lam exactly. Delay operator of size l*(k+1); exact charpoly p (monic, integer-scaled via Fractions);
The reduced characteristic polynomial of the delay operator has fewer roots in |z|<1 than its degree and none on |z|=1
(exact Schur-Cohn count), so some root has |z|>1 and rho(M^delta) > 1 > lam^(1/(k+1)).
Standard library only (Fractions). Usage: python3 certify_psd.py  (default witness a=1434/1000, b=-1307/1000; optional args a b).
Exit 0 iff every exact check passes and, for the default witness, the recomputed certificate equals the stored psd_certificate.json."""
import json, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from schur_cohn import count_inside
from fractions import Fraction as F
here = pathlib.Path(__file__).parent
lam = F(99, 100); k = 5; l = 3
delta = [[0, 5, 5], [3, 0, 4], [3, 5, 0]]
def stereo(a, b):
    d = 1 + a*a + b*b
    return [2*a/d, 2*b/d, (a*a + b*b - 1)/d]
def build(a, b):
    u = stereo(a, b)
    assert sum(x*x for x in u) == 1
    M = [[(lam if i == j else 0) - lam*u[i]*u[j] for j in range(l)] for i in range(l)]
    return u, M
def companion(M):
    N = l*(k+1)
    C = [[F(0)]*N for _ in range(N)]
    n = l
    for i in range(l):
        for j in range(l):
            C[i][delta[j][i]*n + j] += M[i][j]
    for t in range(k):
        for q in range(n):
            C[(t+1)*n+q][t*n+q] = F(1)
    return C
def lmul(a,b):
    r={}
    for e1,c1 in a.items():
        for e2,c2 in b.items(): r[e1+e2]=r.get(e1+e2,F(0))+c1*c2
    return {e:c for e,c in r.items() if c!=0}
def ladd(a,b,sg=1):
    r=dict(a)
    for e,c in b.items(): r[e]=r.get(e,F(0))+sg*c
    return {e:c for e,c in r.items() if c!=0}
def reduced_charpoly(M):
    """det(zI - A(z)), A_ij = M_ij z^{-delta_ji}; returns highest-first monic-normalised coefficient list (zero roots stripped)."""
    A=[[({1:F(1)} if i==j else {}) for j in range(l)] for i in range(l)]
    A=[[ladd(A[i][j],({-delta[j][i]:M[i][j]} if M[i][j]!=0 else {}),-1) for j in range(l)] for i in range(l)]
    import itertools
    tot={}
    for perm in itertools.permutations(range(l)):
        sg=1
        for x in range(l):
            for y in range(x+1,l):
                if perm[x]>perm[y]: sg=-sg
        t={0:F(sg)}
        for i in range(l): t=lmul(t,A[i][perm[i]])
        tot=ladd(tot,t)
    lo=min(tot); hi=max(tot)
    co=[tot.get(e,F(0)) for e in range(hi,lo-1,-1)]   # highest first, shifted so lowest exponent -> z^0 (strips zero roots)
    return [c/co[0] for c in co]
def det(A):
    A=[r[:] for r in A]; n=len(A); d=F(1)
    for c in range(n):
        piv=next((r for r in range(c,n) if A[r][c]!=0),None)
        if piv is None: return F(0)
        if piv!=c: A[c],A[piv]=A[piv],A[c]; d=-d
        d*=A[c][c]
        for r in range(c+1,n):
            f=A[r][c]/A[c][c]
            if f:
                for q in range(c,n): A[r][q]-=f*A[c][q]
    return d
def matmul(A,B): return [[sum(A[i][t]*B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
if __name__ == "__main__":
    a = F(sys.argv[1]) if len(sys.argv) > 2 else F(1434, 1000)
    b = F(sys.argv[2]) if len(sys.argv) > 2 else F(-1307, 1000)
    u, M = build(a, b)
    assert sum(x*x for x in u) == 1
    M2 = matmul(M, M)
    assert all(M2[i][j] == lam*M[i][j] for i in range(l) for j in range(l)), "M^2 != lam M"   # eigenvalues in {0,lam}
    assert all(M[i][j] == M[j][i] for i in range(l) for j in range(l))
    tr = sum(M[i][i] for i in range(l)); assert tr == 2*lam                                  # so eigenvalues lam,lam,0: PSD, rho = lam
    C = companion(M); N = len(C)
    p1 = det([[ (F(1) if i==j else F(0)) - C[i][j] for j in range(N)] for i in range(N)])   # p(1)=det(I-C), p monic
    co = reduced_charpoly(M); inside, ok = count_inside(co); nroots=len(co)-1
    assert ok and inside < nroots, (inside, ok)
    out = dict(lam="99/100", k=k, l=l, delta=delta, u=[str(x) for x in u], M=[[str(x) for x in r] for r in M],
               checks="u.u=1, M symmetric, M^2=lam*M, trace=2*lam => eigenvalues lam,lam,0 (PSD, rho(M)=99/100)",
               p_delta_at_1=str(p1), degree=N, reduced_degree=nroots, roots_in_open_unit_disk=inside, schur_cohn_clean=ok, reduced_charpoly_highest_first=[str(c) for c in co],
               claim="exact Schur-Cohn: only roots_in_open_unit_disk of the 18 roots of the monic charpoly lie in |z|<1 and no root is on |z|=1, so rho(M^delta)>1>lam^(1/(k+1))")
    stored = here / "psd_certificate.json"
    if len(sys.argv) <= 2:
        assert json.loads(stored.read_text()) == json.loads(json.dumps(out)), "stored psd_certificate.json differs from recomputation"
    print(json.dumps(out, indent=1))
    print("OK: M symmetric PSD, rho(M)=99/100, %d of %d roots in |z|<1, none on |z|=1 => rho(M^delta)>1" % (inside, nroots))
