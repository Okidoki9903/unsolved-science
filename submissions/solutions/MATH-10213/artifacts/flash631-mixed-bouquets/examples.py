"""Construct mixed bouquets from checked seed labelings and verify the resulting graphs."""
from collections import Counter
from gzip import open as open_gzip
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json


HERE=Path(__file__).resolve().parent
RULERS={
    4:((0,1,7,23),(0,2,14,19),(0,3,13,21),(0,4,15,24)),
    8:((0,3,23,37),(0,4,30,40),(0,5,21,43),(0,6,31,39),
       (0,7,18,42),(0,9,28,41),(0,15,27,44),(0,1,46,48)),
}
HOOKED_RULERS={
    1:((0,2,3,7),),
    5:((0,2,11,31),(0,1,13,27),(0,5,15,23),(0,3,19,25),(0,4,21,28)),
}


def layers(rulers,hooked=False):
    """Even permutations of four positions act sharply transitively on ordered pairs."""
    perms=[p for p in permutations(range(4)) if sum(p[i]>p[j] for i,j in combinations(range(4),2))%2==0]
    digits={0}
    matrices=[[(0,0,0)]]
    for ruler in rulers:
        cols=[tuple(ruler[p[j]]-ruler[p[0]] for j in (1,2,3)) for p in perms]
        support=sorted(x-y for x in ruler for y in ruler if x!=y)
        if len(set(support))!=12 or digits.intersection(support):
            raise ValueError("repeated ruler difference")
        digits.update(support)
        for i in range(3):
            if sorted(row[i] for row in cols)!=support:
                raise ValueError("matrix row")
            for j in range(i):
                if sorted(row[i]-row[j] for row in cols)!=support:
                    raise ValueError("matrix difference")
        matrices.append(cols)
    h=6*len(rulers)
    expected=set(range(-h,h+1))
    if hooked:
        expected.difference_update((-h,h))
        expected.update((-h-1,h+1))
    if digits!=expected or len({x%(2*h+1) for x in digits})!=2*h+1:
        raise ValueError("incomplete digit partition")
    return matrices


def coloring(rows):
    """Extend the three colors across each triangle of a connected incidence tree."""
    colors={rows[0][0]:0}
    pending=list(rows)
    while pending:
        later=[]
        for row in pending:
            seen=[v for v in row if v in colors]
            if not seen:
                later.append(row)
                continue
            if len(seen)!=1:
                raise ValueError("triangle does not meet the colored tree at one vertex")
            v,=seen
            for j,u in enumerate((x for x in row if x!=v),1):
                colors[u]=(colors[v]+j)%3
        if len(later)==len(pending):
            raise ValueError("disconnected seed")
        pending=later
    return colors


def verify(rows,marks):
    n=len(rows)
    q=3*n
    hooked=n%4 in (2,3)
    if (len(marks)!=2*n+1 or len(set(marks))!=len(marks) or min(marks)!=0
            or max(marks)!=q+int(hooked) or (hooked and q in marks)):
        raise ValueError("vertex labels")
    if {v for row in rows for v in row}!=set(range(len(marks))):
        raise ValueError("vertex inventory")
    coloring(rows)
    diffs=sorted(abs(marks[a]-marks[b]) for row in rows for a,b in combinations(row,2))
    if diffs!=[*range(1,q),q+int(hooked)]:
        raise ValueError("edge differences")


def lift(seeds,cap,rulers,hooked=False):
    h=6*len(rulers)
    k=2*h+1
    matrices=layers(rulers,hooked)
    cap_rows,cap_marks=cap
    verify(cap_rows,cap_marks)
    q=3*len(seeds[0][0])
    if h!=3*len(cap_rows) or len(seeds)!=len(matrices):
        raise ValueError("incompatible block counts")
    root=cap_marks.index(0 if hooked else h)
    rows=list(cap_rows)
    marks=list(cap_marks) if hooked else [k*q+x for x in cap_marks]
    for (base,labels),cols in zip(seeds,matrices,strict=True):
        verify(base,labels)
        if 3*len(base)!=q or len(base)%4 not in (0,1):
            raise ValueError("all seeds must be ordinary of the same order")
        colors=coloring(base)
        for digit in cols:
            rename={}
            for v,fv in enumerate(labels):
                if fv==(0 if hooked else q):
                    rename[v]=root
                else:
                    rename[v]=len(marks)
                    marks.append(k*fv+(0 if hooked else h)+digit[colors[v]])
            rows.extend(tuple(rename[v] for v in tri) for tri in base)
    verify(rows,marks)
    return rows,marks


def leaf_seeds(certificate,order,sample_size):
    q=3*order
    width=5*order+1
    leaves=0
    records=0
    digest=sha256()
    eligible=[]
    with open_gzip(certificate,"rb") as file:
        header=file.read(5)
        if header!=b"RSC1"+bytes([order]):
            raise ValueError("unexpected header")
        digest.update(header)
        while data:=file.read(width):
            if len(data)!=width:
                raise ValueError("truncated")
            digest.update(data)
            records+=1
            graph,labels=data[:q],data[q:]
            high,low=labels.index(q),labels.index(0)
            if graph.count(high)!=1 and graph.count(low)!=1:
                continue
            leaves+=1
            if len(eligible)<sample_size:
                if graph.count(high)!=1:
                    labels=bytes(q-x for x in labels)
                rows=tuple(tuple(graph[i:i+3]) for i in range(0,q,3))
                verify(rows,labels)
                eligible.append((rows,list(labels)))
    return eligible,dict(shapes=records,leaf_extreme_shapes=leaves,
                         uncompressed_certificate_sha256=digest.hexdigest())


def run_examples(sample):
    if len(sample)!=10:
        raise ValueError("ten independent order-16 inputs are required")
    rows,marks=lift(sample[:9],sample[9],RULERS[8])
    if len(rows)!=1568:
        raise ValueError("wrong output size")
    hooked_examples=[]
    for t,cap_pairs in ((1,[(3,4),(5,7)]),
                        (5,[(11,21),(13,22),(12,20),(16,23),(18,24),
                            (14,19),(25,29),(28,31),(15,17),(26,27)])):
        cap=([(0,j,j+1) for j in range(1,4*t,2)],[0,*[x for pair in cap_pairs for x in pair]])
        inputs=[(tri,[48-x for x in labels]) for tri,labels in sample[:t+1]]
        new_rows,new_marks=lift(inputs,cap,HOOKED_RULERS[t],True)
        hooked_examples.append((new_rows,new_marks))
    return (rows,marks),hooked_examples


def serialize(rows,marks):
    return (json.dumps(dict(triangles=rows,marks=marks),separators=(",",":"))+"\n").encode("ascii")


def main(certificate,out):
    seeds,receipt=leaf_seeds(certificate,16,80)
    if receipt["uncompressed_certificate_sha256"]!="dc41b4c60becbf75e0d5495a952522fc34c8f394f7ce5b4aaa4bef0c13dfe05a":
        raise ValueError("unexpected order-16 witness stream")
    ids=[0,3,6,10,20,29,39,48,73,79]
    sample=[seeds[i] for i in ids]
    out.mkdir(exist_ok=True)
    (out/"seed-sample.json").write_bytes((json.dumps(sample,separators=(",",":"))+"\n").encode("ascii"))
    (rows,marks),hooked=run_examples(sample)
    receipt.update(example_triangles=len(rows),example_vertices=len(marks),example_seed_indices=ids)
    encoded=serialize(rows,marks)
    (out/"example1568.json").write_bytes(encoded)
    receipt["example_sha256"]=sha256(encoded).hexdigest()
    f=receipt["leaf_extreme_shapes"]
    receipt["family_size_lower_bound"]=comb(f+7,8)*comb(f+1,2)
    receipt["hooked_examples"]=[]
    for t,(new_rows,new_marks) in zip((1,5),hooked,strict=True):
        filename=f"example{len(new_rows)}.json"
        (out/filename).write_bytes(serialize(new_rows,new_marks))
        receipt["hooked_examples"].append(dict(triangles=len(new_rows),vertices=len(new_marks),
                seed_types=t+1,omitted=3*len(new_rows),max_label=max(new_marks),
                sha256=sha256((out/filename).read_bytes()).hexdigest()))
    receipt["controls"]=[]
    for name,change in (("duplicate label",lambda m:m.__setitem__(1,m[0])),
                        ("excess label",lambda m:m.__setitem__(1,max(m)+1))):
        bad=marks.copy()
        change(bad)
        try:
            verify(rows,bad)
        except ValueError:
            receipt["controls"].append(name)
        else:
            raise ValueError("bad control accepted",name)
    (out/"example-replay.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt,indent=2))


if __name__=="__main__":
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("order16_archive",type=Path,nargs="?")
    cli.add_argument("--out",type=Path,default=HERE)
    args=cli.parse_args()
    if args.order16_archive:
        main(args.order16_archive,args.out)
    else:
        ordinary,hooked=run_examples(json.loads((HERE/"seed-sample.json").read_bytes()))
        for rows,marks in (ordinary,*hooked):
            encoded=serialize(rows,marks)
            if encoded!=(HERE/f"example{len(rows)}.json").read_bytes():
                raise ValueError("literal example did not reproduce",len(rows))
            print(len(rows),sha256(encoded).hexdigest())
