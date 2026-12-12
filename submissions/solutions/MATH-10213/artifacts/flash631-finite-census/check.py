"""Independent strict-Rosa census verification using typed incidence diameters."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb


def expected(limit):
    """Unlabelled cactus coefficients by number of triangle blocks."""
    rooted=[1]
    branches=[0]
    for n in range(1,limit+1):
        d=n-1
        pairs=sum(rooted[i]*rooted[d-i] for i in range(d+1))
        fixed=rooted[d//2] if d%2==0 else 0
        branches.append((pairs+fixed)//2)
        series=[1]+[0]*n
        for i,copies in enumerate(branches[1:],1):
            for j in range(n,0,-1):
                series[j]+=sum(series[j-h*i]*comb(copies+h-1,h) for h in range(1,j//i+1))
        rooted.append(series[n])

    unrooted=[1]
    for n in range(1,limit+1):
        d=n-1
        a=sum(rooted[i]*rooted[j]*rooted[d-i-j] for i in range(d+1) for j in range(d-i+1))
        b=sum(rooted[i]*rooted[(d-i)//2] for i in range(d%2,d+1,2))
        c=rooted[d//3] if d%3==0 else 0
        unrooted.append(rooted[n]+(a+3*b+2*c)//6-sum(rooted[n-j]*branches[j] for j in range(1,n+1)))
    return unrooted


def walk(adj,root):
    parent=[-2]*len(adj)
    parent[root]=-1
    order=[root]
    distance=[0]*len(adj)
    for v in order:
        for u in adj[v]:
            if u==parent[v]:
                continue
            if parent[u]!=-2:
                raise ValueError("incidence graph contains a cycle")
            parent[u]=v
            distance[u]=distance[v]+1
            order.append(u)
    if len(order)!=len(adj):
        raise ValueError("incidence graph is disconnected")
    return order,parent,distance


def typed_code(rows,n):
    vertices=2*n+1
    if len(rows)!=n:
        raise ValueError("incorrect number of triangle blocks")
    adj=[[] for _ in range(vertices+n)]
    for j,row in enumerate(rows,vertices):
        if len(row)!=3 or len(set(row))!=3 or any(i<0 or i>=vertices for i in row):
            raise ValueError("not a triangle on the specified vertex set")
        adj[j].extend(row)
        for v in row:
            adj[v].append(j)
    order,_,_=walk(adj,0)
    order,parent,distance=walk(adj,order[-1])
    j=order[-1]
    if distance[j]%2!=0:
        raise ValueError("triangular incidence tree has odd diameter")
    for _ in range(distance[j]//2):
        j=parent[j]
    order,parent,_=walk(adj,j)
    code=[""]*len(adj)
    for v in reversed(order):
        next_codes=sorted(code[u] for u in adj[v] if u!=parent[v])
        content="".join(next_codes)
        code[v]="("+content+")" if v<vertices else "["+content+"]"
    return code[j],sum(len(adj[v])>=2 for v in range(vertices))


def literal_spectrum(rows,marks,n):
    hook=n%4 in (2,3)
    maximum=3*n+hook
    if len(marks)!=2*n+1 or len(set(marks))!=len(marks):
        raise ValueError("wrong number of distinct vertex labels")
    if min(marks)<0 or max(marks)>maximum or (hook and 3*n in marks):
        raise ValueError("out-of-range label or forbidden hooked vertex label")
    wanted=1<<(3*n+1) if hook else 1<<(3*n)
    wanted|=(1<<(3*n))-2
    actual=0
    for row in rows:
        for u,v in combinations(row,2):
            d=abs(marks[u]-marks[v])
            bit=1<<d
            if not wanted&bit or actual&bit:
                raise ValueError("forbidden or repeated edge difference",d)
            actual|=bit
    if actual!=wanted:
        raise ValueError("incomplete edge spectrum")


class Audit:
    def __init__(self,order):
        self.order=order
        self.seen=set()
        self.cuts=Counter()

    def add(self,triangles,marks):
        key,cut=typed_code(triangles,self.order)
        if key in self.seen:
            raise ValueError("repeated unlabelled shape")
        literal_spectrum(triangles,marks,self.order)
        self.seen.add(key)
        self.cuts[cut]+=1

    def finish(self):
        want=expected(self.order)[-1]
        if len(self.seen)!=want:
            raise ValueError("catalogue size",len(self.seen),want)
        shapes=sha256()
        for code in sorted(self.seen):
            shapes.update((code+"\n").encode("ascii"))
        return {"order":self.order,"shapes":want,"complete_literal_witnesses":len(self.seen),
                "cut_histogram":dict(sorted(self.cuts.items())),
                "sorted_typed_diameter_codes_sha256":shapes.hexdigest()}



def decode(record,n):
    split=3*n
    rows=tuple(tuple(record[i:i+3]) for i in range(0,split,3))
    return rows,tuple(record[split:])


def verify_stream(stream,order):
    if stream.read(5)!=b"RSC1"+bytes((order,)):
        raise ValueError("wrong certificate magic or triangle count")
    result=Audit(order)
    size=5*order+1
    for index in range(expected(order)[-1]+1):
        record=stream.read(size)
        if not record:
            return result.finish()
        if len(record)!=size:
            raise ValueError("truncated record",index,len(record),size)
        try:
            result.add(*decode(record,order))
        except ValueError as error:
            raise ValueError("invalid certificate record",index,error) from error
    raise ValueError("more records than unlabelled cactus count")


def controls():
    from gzip import GzipFile, BadGzipFile, compress
    from io import BytesIO

    one=b"RSC1\x01"+bytes((0,1,2,0,1,3))
    two=b"RSC1\x02"+bytes((0,1,2,0,3,4,0,2,7,1,4))
    alternate=two[:5]+bytes((4,1,0,4,3,2,7,2,4,1,0))
    if verify_stream(BytesIO(one),1)["shapes"]!=1 or verify_stream(BytesIO(two),2)["shapes"]!=1:
        raise ValueError("positive tiny controls failed")
    if verify_stream(BytesIO(two),2)["sorted_typed_diameter_codes_sha256"]!=\
       verify_stream(BytesIO(alternate),2)["sorted_typed_diameter_codes_sha256"]:
        raise ValueError("noninvariant shape signature")
    loose=bytes.fromhex(
        "00010200030401050603070805090a000b0c000d0e000f1000111200131403151603171802191a021b1c"
        "0314242a1b081321051f23101817292b00112726200b01250c22021d0a")
    rows,marks=decode(loose,14)
    if (not {1,42}<=set(marks)
        or sorted(abs(marks[a]-marks[b]) for row in rows for a,b in combinations(row,2))
           !=[*range(1,42),43]):
        raise ValueError("invalid loose negative fixture")
    bad=(
        ("bad magic",b"X"+two[1:],2),
        ("order mismatch",two,1),
        ("truncated record",two[:-1],2),
        ("missing record",two[:5],2),
        ("cycle and disconnected incidence",two[:5]+bytes((0,1,2,0,1,3,0,2,7,1,4)),2),
        ("duplicate vertex label",two[:-1]+bytes((7,)),2),
        ("duplicate edge difference",two[:-1]+bytes((3,)),2),
        ("isomorphic duplicate with different names",two+alternate[5:],2),
        ("loose spectrum with forbidden vertex 42",b"RSC1\x0e"+loose,14),
    )
    for name,blob,order in bad:
        try:
            verify_stream(BytesIO(blob),order)
        except ValueError:
            continue
        raise ValueError("corrupted fixture was accepted",name)
    damaged=bytearray(compress(two,mtime=0))
    damaged[-8]^=1
    try:
        with GzipFile(fileobj=BytesIO(damaged)) as stream:
            verify_stream(stream,2)
    except (BadGzipFile,EOFError):
        pass
    else:
        raise ValueError("damaged gzip CRC accepted")
    return {"positive_controls":3,"rejected_controls":len(bad)+1}


if __name__=="__main__":
    from argparse import ArgumentParser
    from gzip import GzipFile
    from pathlib import Path
    from time import perf_counter
    import json

    cli=ArgumentParser(description=__doc__)
    cli.add_argument("certificate",type=Path,nargs="?")
    cli.add_argument("--order",type=int,default=14)
    opts=cli.parse_args()
    if not 1<=opts.order<=20:
        cli.error("the audit accepts triangle counts 1 through 20")
    checked=controls()
    if opts.certificate is not None:
        started=perf_counter()
        with opts.certificate.open("rb") as raw:
            with GzipFile(fileobj=raw,mode="rb") as source:
                checked.update(verify_stream(source,opts.order))
            raw.seek(0)
            digest=sha256()
            for chunk in iter(lambda:raw.read(65536),b""):
                digest.update(chunk)
        checked["certificate_sha256"]=digest.hexdigest()
        checked["elapsed_seconds"]=round(perf_counter()-started,3)
    print(json.dumps(checked,indent=2))
