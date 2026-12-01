"""Independent full CSS rank calculations for all six critical index-three presentations."""
import json
from itertools import combinations
from pathlib import Path


def rank(matrix):
    pivots = {}
    for row in matrix:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def group(r, twist):
    elements = [(i,j) for j in range(3) for i in range(21)]
    def multiply(x,y):
        i,j=x
        k,l=y
        return ((i + pow(r,j,21)*k + ((j+l)//3)*twist)%21,(j+l)%3)
    return [[elements.index(multiply(x,y)) for y in elements] for x in elements]


def transpose(rows,n):
    return [sum(1<<i for i,v in enumerate(rows) if v>>j & 1) for j in range(n)]


def main():
    results=[]
    for r in (4,16):
        for twist in (0,7,14):
            table=group(r,twist)
            n=len(table)
            a=[sum(1<<table[i][g] for i in (0,1,5)) for g in range(n)]
            at=transpose(a,n)
            bperm=[[1<<table[g][v] for g in range(n)] for v in range(n)]
            btperm=[transpose(p,n) for p in bperm]
            freq={}
            for x,y in combinations(range(1,n),2):
                if table[x][y]==table[y][x] or x<21 and y<21:
                    continue
                b=[e^p^q for e,p,q in zip(bperm[0],bperm[x],bperm[y])]
                bt=[e^p^q for e,p,q in zip(btperm[0],btperm[x],btperm[y])]
                # A and B in these arrays are both transposed relative to their
                # column-action matrices; both CSS ranks still enter k.
                k=2*n-rank([u | (v<<n) for u,v in zip(a,b)])-rank([v | (u<<n) for v,u in zip(bt,at)])
                freq[k]=freq.get(k,0)+1
            results.append(dict(action=r,twist=twist,n=2*n,histogram=freq))
    Path(__file__).with_name('critical-ranks.json').write_text(json.dumps(results,indent=2)+'\n')
    print([(r['action'],r['twist'],max(r['histogram']),sum(r['histogram'].values())) for r in results])


if __name__=='__main__':
    main()
