"""Check a literal lifted cactus, including its branches at the unique centroid."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json


def inspect(graph):
    rows=graph["triangles"]
    labels=graph["marks"]
    n=len(rows)
    q=3*n
    v=2*n+1
    h=int(n%4>=2)
    if len(labels)!=v or any(type(x)!=int or not 0<=x<=q+h or (h and x==q) for x in labels):
        raise ValueError("vertex label range")
    if len(set(labels))!=v:
        raise ValueError("duplicate label")
    seen=set()
    adj=[[] for _ in range(v+n)]
    for i,row in enumerate(rows,v):
        if len(row)!=3 or len(set(row))!=3 or any(type(x)!=int or not 0<=x<v for x in row):
            raise ValueError("triangle ids")
        for x in row:
            adj[x].append(i)
            adj[i].append(x)
        for a,b in combinations(row,2):
            diff=abs(labels[a]-labels[b])
            if diff in seen:
                raise ValueError("repeated edge length")
            seen.add(diff)
    if seen!=set(range(1,q))|{q+h}:
        raise ValueError("edge lengths")
    def tree(root):
        parent=[-2]*len(adj)
        parent[root]=-1
        order=[root]
        for x in order:
            for y in adj[x]:
                if y==parent[x]:
                    continue
                if parent[y]!=-2:
                    raise ValueError("incidence cycle")
                parent[y]=x
                order.append(y)
        if len(order)!=len(adj):
            raise ValueError("disconnected incidence tree")
        return parent,order
    parent,order=tree(0)
    size=[1]*len(adj)
    for x in reversed(order[1:]):
        size[parent[x]]+=size[x]
    centroids=[x for x in order if 2*max([len(adj)-size[x],
              *(size[y] for y in adj[x] if parent[y]==x)])<=len(adj)]
    if len(centroids)!=1 or centroids[0]>=v:
        raise ValueError("no unique vertex centroid in this bouquet")
    root,=centroids
    parent,order=tree(root)
    code=[""]*len(adj)
    for x in reversed(order[1:]):
        inner="".join(sorted(code[y] for y in adj[x] if parent[y]==x))
        code[x]="("+inner+")" if x<v else "["+inner+"]"
    return dict(triangles=n,vertices=v,edge_lengths=q,centroid=root,
                centroid_label=labels[root],centroid_branches=len(adj[root]),
                distinct_branch_multiplicities=sorted(Counter(code[y] for y in adj[root]).values()))


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("graph",type=Path)
    args=cli.parse_args()
    raw=args.graph.read_bytes()
    report=inspect(json.loads(raw))
    report["sha256"]=sha256(raw).hexdigest()
    print(json.dumps(report,indent=2))
