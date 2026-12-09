"""Explicit sector / rectangular bone patch / two stone arrays construction.

Candidate for all d,J, discovered from SAT and then generalized algebraically.
The verifier is separate; no SAT or backtracking is used by gen().
"""
from collections import defaultdict,Counter
from construction import cells,sector_bones,tri,triangular_ceiling,check

def patch_tiles(m):
    """Two stone arrays and a rectangle of diagonal bones."""
    r=triangular_ceiling(m);s=tri(r)-m
    result=[]
    for u in range(s):
        for v in range(r-s):
            p=1-r+u+2*v;q=r-2*u-v
            result.append(('B0',tuple((p+h,q-h) for h in range(3))))
    # Trapezoidal array with T_r-T_s stones.
    for v in range(r-s):
        for u in range(v,r):
            p=s-r+1+u+v;q=r-2*s-1-2*u+v
            result.append(('R',((p,q),(p+1,q),(p,q+1))))
    # Triangular array with T_{s-1} stones.
    for u in range(s-1):
        for v in range(u+1):
            p=r-2*s+2+u+v;q=s-2-2*u+v
            result.append(('R',((p,q),(p+1,q),(p,q+1))))
    return result

def gen_by_columns(d,J):
    """Uniform candidate, using only explicit arrays and column runs.

    Failure of a construction invariant raises an exception. Computational
    verification is evidence; see FINDINGS.md for proof status.
    """
    if d<2 or not 0<=J<=tri(d-1):raise ValueError('require d >= 2 and 0 <= J <= d(d-1)/2')
    m=tri(d-1)-J
    S=cells(d+3*J,2*d+3*J)
    T=[(nm,t) for nm,t in sector_bones(d,J) if nm!='B2']+patch_tiles(m)
    used=Counter(c for _,t in T for c in t)
    assert set(used)<=S,('patch outside',d,J,sorted(set(used)-S)[:5])
    assert all(n==1 for n in used.values()),('patch overlaps',d,J)
    cols=defaultdict(list)
    for i,j in S-set(used):cols[i].append(j)
    for i,js in sorted(cols.items()):
        js.sort();start=0
        while start<len(js):
            end=start+1
            while end<len(js) and js[end]==js[end-1]+1:end+=1
            assert (end-start)%3==0,('column not divisible',d,J,i,js[start],js[end-1])
            for h in range(start,end,3):T.append(('B2',tuple((i,j) for j in js[h:h+3])))
            start=end
    return T

def gen(d,J):
    """Closed-form arrays: no searching, greedy choice, or column filling."""
    if d<2 or not 0<=J<=tri(d-1):raise ValueError('require d >= 2 and 0 <= J <= d(d-1)/2')
    m=tri(d-1)-J;r=triangular_ceiling(m);s=tri(r)-m
    T=[(nm,t) for nm,t in sector_bones(d,J) if nm!='B2' or t[0][0]>r]
    T.extend(patch_tiles(m))
    if d>=r+2:
        for x in range(s+1,r+1):
            for h in range(x-s):
                y=-r-2*x+3*h
                T.append(('B2',tuple((x,y+t) for t in range(3))))
    for x in range(r-s+1,r+1):
        for h in range(x-r+s):
            y=2*r-3*s+1-2*x+3*h
            T.append(('B2',tuple((x,y+t) for t in range(3))))
    return T

if __name__=='__main__':
    import sys,json,time
    from pathlib import Path
    maxd=int(sys.argv[1]) if len(sys.argv)>1 else 14
    results=[];start=time.time()
    for d in range(2,maxd+1):
        for J in range(tri(d-1)+1):
            T=gen(d,J);n,nt=check(d,J,T)
            results.append(dict(d=d,J=J,m=tri(d-1)-J,cells=n,tiles=nt))
        Path('verified_explicit.json').write_text(json.dumps(results,indent=2))
        print('EXPLICIT VERIFIED',d,'pairs',len(results),'seconds',round(time.time()-start,2),flush=True)
