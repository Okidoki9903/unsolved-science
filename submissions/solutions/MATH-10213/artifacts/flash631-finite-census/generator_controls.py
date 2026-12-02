"""Small exact independent controls for the direct centroid generator."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import json


here=Path(__file__).resolve().parent
check=run_path(str(here/"check.py"))
generator=run_path(str(here/"generate.py"))
expected=check["expected"](17)
out={}
for n in range(1,11):
    seen=set()
    digest=sha256()
    split=[0,0]
    for triangle,shape in generator["centered"](n):
        row=generator["encode"](triangle,shape,n)
        digest.update(row)
        graph=tuple(tuple(row[i:i+3]) for i in range(0,3*n,3))
        signature,_=check["typed_code"](graph,n)
        if signature in seen:
            raise ValueError("duplicate generated graph",n)
        seen.add(signature)
        split[triangle]+=1

        nv=2*n+1
        adj=[[] for _ in range(3*n+1)]
        for branch,tri in enumerate(graph,nv):
            adj[branch].extend(tri)
            for v in tri:
                adj[v].append(branch)
        root=nv if triangle else 0
        order,parent,_=check["walk"](adj,root)
        sizes=[1]*len(adj)
        for v in reversed(order[1:]):
            sizes[parent[v]]+=sizes[v]
        if any(2*sizes[v]>=len(adj) for v in adj[root]):
            raise ValueError("generation picked a non-centroid root",n)
    if len(seen)!=expected[n]:
        raise ValueError("wrong complete calibration count",n,len(seen),expected[n])
    out[n]={"types":len(seen),"vertex_centred":split[0],"triangle_centred":split[1],
            "sha256":digest.hexdigest()}

for n in (15,16):
    row=json.loads((here/f"generate{n}-replay.json").read_bytes())
    if row["generated"]!=expected[n] or row["bytes"]!=3*n*expected[n]:
        raise ValueError("large-order count and recurrence disagree",n)

print(json.dumps({"calibration":out,"order17_forecast":{
  "count":expected[17],"raw_graph_bytes":3*17*expected[17],
  "uncompressed_label_certificate_bytes":5+(5*17+1)*expected[17]}},indent=2))
