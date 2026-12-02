"""Count triangle faces of a rational straight-line arrangement exactly."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse,json


def determinant(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def vertices(rows):
    points={}
    for i,j in combinations(range(len(rows)),2):
        m,b=rows[i]
        u,v=rows[j]
        if m!=u:
            x=(v-b)/(m-u)
            points[i,j]=(x,m*x+b)
    return points


def adjacency_count(rows):
    n=len(rows)
    pts=vertices(rows)
    incident=[set() for _ in rows]
    for (i,j),p in pts.items():
        incident[i].add(p)
        incident[j].add(p)
    neighbors={p:set() for p in pts.values()}
    for pts_i in incident:
        ordered=sorted(pts_i)
        for p,q in zip(ordered,ordered[1:]):
            neighbors[p].add(q)
            neighbors[q].add(p)
    faces=[]
    for p,np in neighbors.items():
        for q,s in combinations(np,2):
            if s in neighbors[q] and p<q and p<s and determinant(p,q,s)!=0:
                faces.append((p,q,s))
    return len(faces)


def exact_faces(rows):
    n=len(rows)
    pts=vertices(rows)
    output=[]
    for i,j,k in combinations(range(n),3):
        pairs=((i,j),(i,k),(j,k))
        if any(p not in pts for p in pairs):
            continue
        vs=[pts[p] for p in pairs]
        if len(set(vs))!=3:
            continue
        for b,(m,c) in enumerate(rows):
            if b in (i,j,k):
                continue
            values=[y-m*x-c for x,y in vs]
            if min(values)<0<max(values):
                break
        else:
            output.append((i,j,k))
    return output


def read(path):
    data=json.loads(Path(path).read_text())
    if isinstance(data,dict):
        data=data["lines"]
    points=[tuple(map(Fraction,row)) for row in data]
    if any(len(row)!=2 for row in points) or len(points)!=len(set(points)):
        raise ValueError("expected distinct slope–intercept pairs")
    return points


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("inputs",nargs="+")
    args=parser.parse_args()
    for path in args.inputs:
        arr=read(path)
        direct=len(exact_faces(arr))
        via_edges=adjacency_count(arr)
        if direct!=via_edges:
            raise ValueError(f"different exact counts: {direct} and {via_edges}")
        print(path,len(arr),direct)
