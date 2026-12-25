"""Pack one graph and one literal labeling per record after direct verification."""
from argparse import ArgumentParser
from gzip import GzipFile
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import perf_counter
import json


def pack(n, graphs, labels, out, expected):
    started = perf_counter()
    vertices = 2*n+1
    hooked = n % 4 in (2,3)
    top = 3*n+int(hooked)
    allowed = set(range(top+1))
    if hooked:
        allowed.remove(3*n)
    target = sorted(allowed-{0})
    dig = sha256()
    count = 0
    partial = out.with_suffix(".partial")
    with graphs.open("rb") as raw, labels.open("rb") as answers, partial.open("wb") as file:
        with GzipFile(filename="",fileobj=file,mode="wb",mtime=0,compresslevel=6) as zipped:
            header = b"RSC1"+bytes([n])
            zipped.write(header)
            dig.update(header)
            block = bytearray()
            while rows := raw.read(3*n):
                marks = answers.read(vertices)
                if len(rows)!=3*n or len(marks)!=vertices or set(rows)!=set(range(vertices)):
                    raise ValueError("malformed record",count)
                if len(set(marks))!=vertices or not set(marks)<=allowed:
                    raise ValueError("bad vertex labels",count)
                differences = sorted(abs(marks[x]-marks[y]) for i in range(0,3*n,3)
                                     for x,y in combinations(rows[i:i+3],2))
                if differences!=target:
                    raise ValueError("bad edge differences",count)
                block.extend(rows)
                block.extend(marks)
                count+=1
                if len(block)>=65536:
                    zipped.write(block)
                    dig.update(block)
                    block.clear()
            zipped.write(block)
            dig.update(block)
            if answers.read(1) or count!=expected:
                raise ValueError("wrong inventory size",count,expected)
    partial.replace(out)
    receipt = dict(order=n,verified_graphs=count,uncompressed_sha256=dig.hexdigest(),
                   compressed_sha256=sha256(out.read_bytes()).hexdigest(),
                   compressed_bytes=out.stat().st_size,
                   elapsed_seconds=round(perf_counter()-started,3))
    print(json.dumps(receipt,indent=2))


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("order",type=int)
    cli.add_argument("graphs",type=Path)
    cli.add_argument("labels",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("count",type=int)
    args=cli.parse_args()
    pack(args.order,args.graphs,args.labels,args.output,args.count)
