"""Per-support paired surplus: for support (R,M) (sets of ints >= 2, |R|=|M|) and level d,
 s(R,M,d) = u_alpha(R,M,d+1) + u_beta(R,M,d+1) - b_alpha(R,M,d) - b_beta(R,M,d)
where states are hook additions (x = single part or 0, y = multiplicity of part 1 or 0, or the rook (1,1)) to a
fixed core with rows R, columns M. Prints the (R,M,d) with s < 0."""
import sys, itertools
from rooks import valid
def hook_states(R,M,d):
    # all hook additions of weight d compatible with a core with rows R (>=2) and cols M (>=2)
    out=[]
    if d==0: out.append(())
    if d==1: out.append(((1,1),))
    for x in [0]+list(range(2,d+1)):
        y=d-x
        if y==1: continue
        if x and x in R: continue
        if y and (y in M): continue
        if y and y<2: continue
        st=[]
        if x: st.append((x,1))
        if y: st.append((1,y))
        out.append(tuple(st))
    return out
def core(R,M): return tuple(zip(sorted(R),sorted(M)))
def predicates(R,M,st):
    S=set(core(R,M))|set(st)
    rows={r:c for r,c in S}; cols={c for _,c in S}
    single=[r for r,c in S if c==1]; b=single[0] if single else 0
    part1=rows.get(1)
    blk_a = (b+1) in rows
    blk_b = ((part1 or 0)+1) in cols   # beta: part-1 multiplicity a (0 if none) -> a+1 blocked if a+1 is a used multiplicity
    # unreachable: alpha^{-1}: no single, or single c with c-1 a part ; beta^{-1}: no part 1, or part1 mult a' with a'-1 used
    unr_a = (not single) or ((b-1) in rows and b>=2)
    unr_b = (part1 is None) or (part1>=2 and (part1-1) in {c for r,c in S if r!=1})
    return blk_a,blk_b,unr_a,unr_b
def s(R,M,d):
    bl=sum(predicates(R,M,st)[0]+predicates(R,M,st)[1] for st in hook_states(R,M,d))
    un=sum(predicates(R,M,st)[2]+predicates(R,M,st)[3] for st in hook_states(R,M,d+1))
    return un-bl
if __name__=='__main__':
    V=int(sys.argv[1]); D=int(sys.argv[2])
    neg=[]
    for k in range(0,4):
        for R in itertools.combinations(range(2,V+1),k):
            for M in itertools.combinations(range(2,V+1),k):
                for d in range(0,D+1):
                    val=s(R,M,d)
                    if val<0: neg.append((R,M,d,val))
    print('negative paired-surplus cases (R,M,d,s):',len(neg))
    for x in neg[:40]: print('  ',x)
