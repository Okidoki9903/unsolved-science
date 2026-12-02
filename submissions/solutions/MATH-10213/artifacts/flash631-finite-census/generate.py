"""Generate unlabelled triangular cacti by their unique incidence-tree centroid."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations_with_replacement, groupby
from pathlib import Path
from time import perf_counter
import json


def partitions(total, least, greatest):
    if total==0:
        yield ()
        return
    for first in range(least,min(total,greatest)+1):
        for rest in partitions(total-first,first,greatest):
            yield (first,*rest)


def groups(weights):
    return [(weight,sum(1 for _ in group)) for weight,group in groupby(weights)]


def multisets(bank, counts, i=0):
    if i==len(counts):
        yield ()
        return
    weight,multiplicity=counts[i]
    for head in combinations_with_replacement(bank[weight],multiplicity):
        for tail in multisets(bank,counts,i+1):
            yield head+tail


def planted(maximum):
    """A has a root vertex, B is the planted triangle branch attached at one vertex."""
    A=[((),)]
    B=[()]
    for n in range(1,maximum+1):
        pairs=[]
        for a in range((n-1)//2+1):
            b=n-1-a
            if a==b:
                pairs.extend(combinations_with_replacement(A[a],2))
            else:
                pairs.extend((x,y) for x in A[a] for y in A[b])
        B.append(tuple(pairs))
        A.append(tuple(shape for profile in partitions(n,1,n) for shape in multisets(B,groups(profile))))
    return A,B


def centered(n):
    # A planted B branch of weight k has 3k incidence nodes. A planted A
    # component of weight k has 3k+1. Both sides must be smaller than half.
    Bbound=(3*n)//6
    Abound=(3*n-2)//6
    A,B=planted(max(Abound,Bbound))
    for profile in partitions(n,1,Bbound):
        for shape in multisets(B,groups(profile)):
            yield False,shape
    for x in range(Abound+1):
        for y in range(x,Abound+1):
            z=n-1-x-y
            if y<=z<=Abound:
                for shape in multisets(A,groups((x,y,z))):
                    yield True,shape


def encode(triangle,shape,n):
    if triangle:
        out=bytearray((0,1,2))
        fresh=3
        task=list(zip((2,1,0),reversed(shape)))
    else:
        out=bytearray()
        fresh=1
        task=[(0,shape)]
    while task:
        parent,current=task.pop()
        for first,second in current:
            left,right=fresh,fresh+1
            fresh+=2
            out.extend((parent,left,right))
            task.extend(((right,second),(left,first)))
    if len(out)!=3*n or fresh!=2*n+1:
        raise ValueError("incorrect generated graph order",n,len(out),fresh)
    return out


def generate(n,output):
    started=perf_counter()
    digest=sha256()
    counts=[0,0]
    temporary=output.with_name(output.name+".part")
    if output.exists() or temporary.exists():
        raise FileExistsError(output)
    with temporary.open("xb",buffering=65536) as target:
        for triangle,shape in centered(n):
            payload=encode(triangle,shape,n)
            target.write(payload)
            digest.update(payload)
            counts[triangle]+=1
    if temporary.stat().st_size!=3*n*sum(counts):
        raise ValueError("incomplete output",n)
    temporary.replace(output)
    return {"order":n,"vertex_centred":counts[0],"triangle_centred":counts[1],
            "generated":sum(counts),"bytes":output.stat().st_size,"sha256":digest.hexdigest(),
            "elapsed_seconds":round(perf_counter()-started,3)}


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("order",type=int)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    if not 1<=args.order<=127:
        cli.error("the one-byte vertex format permits orders 1 through 127")
    print(json.dumps(generate(args.order,args.output),indent=2))
