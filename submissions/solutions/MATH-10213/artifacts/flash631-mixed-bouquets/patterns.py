"""Lift the same unordered triangle-difference partition across different cactus shapes."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path
import json


HERE=Path(__file__).resolve().parent
example=run_path(str(HERE/"examples.py"))
perms=[p for p in permutations(range(4)) if sum(p[i]>p[j] for i,j in combinations(range(4),2))%2==0]


def partition(rows,marks):
    return sorted(tuple(sorted(abs(marks[a]-marks[b]) for a,b in combinations(row,2))) for row in rows)


def lift_pattern(inputs,cap,rulers,hooked=False):
    """Match column permutations at shared vertices while growing each input incidence tree."""
    h=6*len(rulers)
    k=2*h+1
    q=3*len(inputs[0][0])
    example["layers"](rulers,hooked)
    cap_rows,cap_labels=cap
    example["verify"](cap_rows,cap_labels)
    if len(inputs)!=1+len(rulers) or 3*len(cap_rows)!=h:
        raise ValueError("incompatible input counts")
    cap_root=cap_labels.index(0 if hooked else h)
    rows=list(cap_rows)
    labels=list(cap_labels) if hooked else [k*q+x for x in cap_labels]
    base_pattern=partition(*inputs[0])
    predicted=partition(*cap)
    for (triangles,marks),ruler in zip(inputs,[None,*rulers],strict=True):
        example["verify"](triangles,marks)
        if partition(triangles,marks)!=base_pattern or len(triangles)%4 not in (0,1):
            raise ValueError("seeds do not share an ordinary difference partition")
        root=marks.index(0 if hooked else q)
        copies=[{root:(cap_root,0)} for _ in range(1 if ruler is None else 12)]
        for a,b,w in base_pattern:
            if ruler is None:
                predicted.append((k*a,k*b,k*w))
            else:
                for p in perms:
                    x,y,z=(ruler[p[i]] for i in range(3))
                    predicted.append(tuple(sorted((k*a+y-x,k*b+z-y,k*w+z-x))))
        pending=list(triangles)
        while pending:
            later=[]
            for tri in pending:
                attached=[v for v in tri if v in copies[0]]
                if not attached:
                    later.append(tri)
                    continue
                if len(attached)!=1:
                    raise ValueError("base incidence is not a tree")
                par,=attached
                order=sorted(tri,key=marks.__getitem__)
                increasing=marks[order[1]]-marks[order[0]]<marks[order[2]]-marks[order[1]]
                if not increasing:
                    order.reverse()
                sign=1 if increasing else -1
                den=order.index(root) if root in order else 3
                if ruler is None:
                    digits=[(0,0,0)]
                else:
                    digits=[tuple(sign*(ruler[p[j]]-ruler[p[den]]) for j in range(3)) for p in perms]
                if par!=root:
                    parent_slot=order.index(par)
                    inv={d[parent_slot]:d for d in digits}
                    if len(inv)!=len(copies):
                        raise ValueError("ambiguous parent assignment")
                    digits=[inv[c[par][1]] for c in copies]
                for c,d in zip(copies,digits,strict=True):
                    for j,v in enumerate(order):
                        if v!=par:
                            c[v]=(len(labels),d[j])
                            labels.append(k*marks[v]+(0 if hooked else h)+d[j])
                    rows.append(tuple(c[v][0] for v in tri))
            if len(later)==len(pending):
                raise ValueError("disconnected base")
            pending=later
    example["verify"](rows,labels)
    if partition(rows,labels)!=sorted(predicted):
        raise ValueError("the realized triangle partition differs from the predicted partition")
    return rows,labels,sorted(predicted)


def main():
    cases=json.loads((HERE/"fixed-seeds.json").read_bytes())
    seeds=[(c["triangles"],c["marks"]) for c in cases]
    experiments=[]
    for hooked,t in ((False,8),(True,5)):
        target=None
        for offset in (0,10):
            chosen=seeds[offset:offset+t+1]
            if hooked:
                chosen=[(r,[48-x for x in m]) for r,m in chosen]
                pairs=[(11,21),(13,22),(12,20),(16,23),(18,24),(14,19),(25,29),(28,31),(15,17),(26,27)]
                cap=([(0,j,j+1) for j in range(1,20,2)],[0,*[v for pair in pairs for v in pair]])
                rulers=example["HOOKED_RULERS"][t]
            else:
                cap=seeds[offset+9]
                rulers=example["RULERS"][t]
            rows,marks,pattern=lift_pattern(chosen,cap,rulers,hooked)
            if target is None:
                target=pattern
            elif target!=pattern:
                raise ValueError("two different bouquets produced different partitions")
            digest=sha256(json.dumps(pattern,separators=(",",":")).encode()).hexdigest()
            experiments.append(dict(order=len(rows),offset=offset,parts=len(pattern),
                  partition_sha256=digest,record_sha256=sha256(example["serialize"](rows,marks)).hexdigest()))
    print(json.dumps(experiments,indent=2))


if __name__=="__main__":
    main()
