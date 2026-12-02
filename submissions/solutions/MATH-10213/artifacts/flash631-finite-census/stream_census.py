"""Generate, solve and independently score small batches without writing large catalogues."""
from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack
from hashlib import sha256
from itertools import islice
from pathlib import Path
from runpy import run_path
from struct import pack
from subprocess import PIPE, Popen
from time import perf_counter
import json


BRACKET_BITS=str.maketrans({"(":"1","[":"1",")":"0","]":"0"})


def fixed_partition(path,n):
    count,line=path.read_text(encoding="ascii").splitlines()
    values=list(map(int,line.split()))
    if count!="1" or len(values)!=2*n:
        raise ValueError("a fixed partition needs exactly one complete table")
    target=set(range(1,3*n))|{3*n+int(n%4>=2)}
    parts=[(w,g,w-g) for w,g in zip(values[::2],values[1::2])]
    flat=[d for row in parts for d in row]
    if len(set(flat))!=3*n or set(flat)!=target:
        raise ValueError("invalid fixed difference partition")
    table=[-1]*(max(target)+1)
    for i,row in enumerate(parts):
        for d in row:
            table[d]=i
    return table


def check_partition(graph,marks,table):
    for a,b,c in zip(graph[::3],graph[1::3],graph[2::3]):
        x,y,z=marks[a],marks[b],marks[c]
        t=table[abs(x-y)]
        if t<0 or t!=table[abs(y-z)] or t!=table[abs(z-x)]:
            raise ValueError("triangle does not realize a prescribed part")


def packed_tree_code(key):
    # The root's type fixes all other types by depth parity. Full balanced
    # parentheses reconstruct the rooted unordered tree without hash collisions.
    bits=key.translate(BRACKET_BITS)
    return int(("11" if key[0]=="[" else "10")+bits,2)


def run_census(order,bank_file,work,source,lean=None,match=None,match_graphs=None,
               fixed=False,compact=False,rescue_banks=None):
    if lean and not (match or match_graphs):
        raise ValueError("supply the audited record or graph hash for a Lean replay")
    work=work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    generate=run_path(str(source/"generate.py"))
    check=run_path(str(source/"check.py"))
    native=run_path(str(Path(__file__).with_name("replay.py")))["compile_solver"](work)
    expected=check["expected"](order)[-1]
    audit=check["Audit"](order)
    controls=check["controls"]()
    stream=iter(generate["centered"](order))
    graph_hash=sha256()
    cert_hash=sha256(b"RSC1"+bytes([order]))
    label_size=2*order+1
    passes=Counter()
    codes=set()
    code_stream=sha256()
    cut_counts=Counter()
    partition=fixed_partition(bank_file,order) if fixed else None
    count=0
    started=perf_counter()
    cmd=[*native,"pipe",str(bank_file.resolve()),"-","-","12000","160","71293",str(order)]
    if rescue_banks:
        cmd.append(str(rescue_banks.resolve()))
    with ExitStack() as stack, (work/"chunks.jsonl").open("x",encoding="ascii") as log, \
         (work/"unresolved.jsonl").open("x",encoding="ascii") as unresolved, \
         Popen(cmd,stdin=PIPE,stdout=PIPE) as solver:
        verifier=None
        if lean:
            verifier=stack.enter_context(Popen([str(lean.resolve()),str(order),str(expected)],stdin=PIPE,stdout=PIPE))
            verifier.stdin.write(b"RSC1"+bytes([order]))
        try:
            while cases:=list(islice(stream,512)):
                graphs=[generate["encode"](*case,order) for case in cases]
                packet=b"".join(graphs)
                graph_hash.update(packet)
                solver.stdin.write(pack("<I",len(cases))+packet)
                solver.stdin.flush()
                reply=solver.stdout.read(len(cases)*(label_size+1))
                if len(reply)!=len(cases)*(label_size+1):
                    raise ValueError("short solver response",count,len(reply))
                chunk=sha256()
                literal=bytearray()
                for k,graph in enumerate(graphs):
                    start=k*(label_size+1)
                    status=reply[start]
                    marks=reply[start+1:start+1+label_size]
                    passes[status]+=1
                    if status==0:
                        unresolved.write(json.dumps([count,graph.hex()])+"\n")
                    elif status in (1,2,3,4):
                        if partition is not None and status!=4:
                            check_partition(graph,marks,partition)
                        if status==4:
                            unresolved.write(json.dumps([count,graph.hex(),"alternate table",marks.hex()])+"\n")
                        if verifier is None:
                            rows=tuple(tuple(graph[i:i+3]) for i in range(0,len(graph),3))
                            if compact:
                                key,cut=check["typed_code"](rows,order)
                                code=packed_tree_code(key)
                                if code in codes:
                                    raise ValueError("isomorphic duplicate",count)
                                codes.add(code)
                                code_stream.update(code.to_bytes((6*order+11)//8,"big"))
                                cut_counts[cut]+=1
                                check["literal_spectrum"](rows,marks,order)
                            else:
                                audit.add(rows,marks)
                    else:
                        raise ValueError("unknown solver status",status,count)
                    record=bytes(graph)+marks
                    cert_hash.update(record)
                    chunk.update(record)
                    if verifier is not None and status!=0:
                        literal.extend(record)
                    count+=1
                if verifier is not None:
                    verifier.stdin.write(literal)
                log.write(json.dumps([count,chunk.hexdigest(),passes[0]])+"\n")
                if count%32768==0:
                    log.flush()
                    unresolved.flush()
            solver.stdin.write(pack("<I",0))
            solver.stdin.close()
            if solver.wait()!=0:
                raise ValueError("solver failed")
            if verifier is not None:
                verifier.stdin.close()
                lean_stdout=verifier.stdout.read().decode("ascii").strip()
                exitcode=verifier.wait()
                if not passes[0] and (exitcode!=0 or lean_stdout!=f"order={order} records={expected}"):
                    raise ValueError("Lean rejected the record stream",lean_stdout)
        except BaseException:
            solver.kill()
            if verifier is not None:
                verifier.kill()
            raise
    report=dict(order=order,graphs=count,expected=expected,search_passes=dict(passes),
                graph_sha256=graph_hash.hexdigest(),raw_record_stream_sha256=cert_hash.hexdigest(),
                elapsed_seconds=round(perf_counter()-started,2),**controls)
    if partition is not None:
        report["fixed_difference_parts"]=[[d for d,index in enumerate(partition) if index==row] for row in range(order)]
        report["fixed_partition_witnesses"]=count-passes[0]-passes[4]
    if count==expected and passes[0]==0:
        if lean:
            report["lean_driver_output"]=lean_stdout
        elif compact:
            if len(codes)!=expected:
                raise ValueError("wrong exact shape count",len(codes),expected)
            report.update(shapes=len(codes),complete_literal_witnesses=len(codes),
                          ordered_binary_diameter_code_sha256=code_stream.hexdigest(),
                          cut_histogram=dict(sorted(cut_counts.items())))
        else:
            report.update(audit.finish())
    (work/"result.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print(json.dumps(report,indent=2))
    if count!=expected or passes[0]:
        raise ValueError("incomplete census",count,expected,passes[0])
    if match and cert_hash.hexdigest()!=match:
        raise ValueError("ordered stream does not match the original audit")
    if match_graphs and graph_hash.hexdigest()!=match_graphs:
        raise ValueError("graph inventory does not match the original audit")


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("order",type=int,choices=range(2,21))
    cli.add_argument("banks",type=Path)
    cli.add_argument("work",type=Path)
    cli.add_argument("--source",type=Path,default=Path(__file__).resolve().parent)
    cli.add_argument("--lean",type=Path,help="replay a previous Python census against the native Lean checker")
    cli.add_argument("--match",help="expected SHA-256 of the uncompressed RSC1 stream")
    cli.add_argument("--match-graphs",help="expected SHA-256 of the ordered graph inventory")
    cli.add_argument("--fixed",action="store_true",help="check one prescribed partition of differences for every graph")
    cli.add_argument("--compact",action="store_true",help="store an exact integer encoding of each typed tree")
    cli.add_argument("--rescue-banks",type=Path,help="save a general witness for any graph still missing a fixed-table witness")
    args=cli.parse_args()
    run_census(args.order,args.banks,args.work,args.source,args.lean,args.match,args.match_graphs,
               args.fixed,args.compact,args.rescue_banks)
