"""Look for a mixed code attaining the ceiling in groups of orders 24, 36, 48."""
from itertools import combinations
from pathlib import Path
import json, sys
from commuting_support import reduce_vector
from extensions import add
from check_critical import transpose
from double_cosets import cyclic


def low_logical(check,stab,n):
    columns=transpose(check,n)
    span={}
    for row in stab:
        add(row,span)
    syndrome_word={0:0}
    for i in range(n):
        for j in range(i+1):
            syndrome=columns[i]^(columns[j] if i!=j else 0)
            w=(1<<i)|(1<<j)
            if syndrome in syndrome_word and reduce_vector(w^syndrome_word[syndrome],span):
                return True
            syndrome_word[syndrome]=w
    return False


def scan(g):
    T=g['table']
    n=len(T)
    inv=[r.index(0) for r in T]
    l=[[1<<T[u][j] for j in range(n)] for u in range(n)]
    r=[[1<<T[j][u] for j in range(n)] for u in range(n)]
    powers=[cyclic(T,v) for v in range(n)]
    counts=[0,0,0]
    done=set()
    for u in range(1,n):
        if len(powers[u])!=6:continue
        for v in range(1,n):
            if (u,v) in done or T[u][v]!=T[v][u] or v in powers[u] or T[v][v]!=powers[u][-2]:continue
            done.update((T[T[z][u]][inv[z]],T[T[z][v]][inv[z]]) for z in range(n))
            A=[a^b^c for a,b,c in zip(l[0],l[u],l[v])]
            At=transpose(A,n)
            for x,y in combinations(range(1,n),2):
                if T[x][y]==T[y][x]:continue
                counts[0]+=1
                B=[a^b^c for a,b,c in zip(r[0],r[x],r[y])]
                Bt=transpose(B,n)
                X=[a|(b<<n) for a,b in zip(At,Bt)]
                Z=[b|(a<<n) for b,a in zip(B,A)]
                sx,sz={},{}
                for w in X:add(w,sx)
                for w in Z:add(w,sz)
                k=2*n-len(sx)-len(sz)
                if 20*k<6*n:continue
                counts[1]+=1
                if low_logical(X,Z,2*n) or low_logical(Z,X,2*n):continue
                counts[2]+=1
                def mat(rows):return [[(w>>i)&1 for i in range(2*n)] for w in rows]
                name=f'mixed-{n}-{g["id"]}-{u}-{v}-{x}-{y}'
                archive=Path(__file__).with_name('attainment');archive.mkdir(exist_ok=True)
                (archive/(name+'.json')).write_text(json.dumps(dict(name=name,H_X=mat(X),H_Z=mat(Z),max_weight_limit=6)))
                return counts
    return counts


if __name__=='__main__':
    groups=json.loads(Path(sys.argv[1]).read_text())
    out=[]
    for g in groups:
        if not g['abelian']:
            result=scan(g)
            out.append([g['order'],g['id'],result])
            if result[2]:break
    Path(__file__).with_name('attainment-log.json').write_text(json.dumps(out)+'\n')
    print('checks / rate-qualified / distance at least 5', [sum(r[2][i] for r in out) for i in range(3)])
