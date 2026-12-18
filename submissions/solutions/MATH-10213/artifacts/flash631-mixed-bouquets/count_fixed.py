"""Count certified degree-two extreme roots for one order-16 Skolem table."""
from argparse import ArgumentParser
from hashlib import sha256
from math import comb
from pathlib import Path
from runpy import run_path
from subprocess import run
import json


GRAPH_SHA="cac9b85dc4847f4bbf363f21570177991b61df3d94e6062f7d5808148406afd1"
LABEL_SHA="111ac9e3092030e4b62a0fd1a9bcc9fc4a91cb62f5d5febdc7e81da79500b5dc"
TAKE={0,3,6,10,20,29,39,48,73,79,101,127,153,248,376,489,672,993,1290,1600}


def count(graphs,labels,table,output):
    target=[-1]*49
    wgs=list(map(int,table.read_text(encoding="ascii").splitlines()[1].split()))
    for i,(w,g) in enumerate(zip(wgs[::2],wgs[1::2])):
        for d in (g,w-g,w):
            if not 1<=d<=48 or target[d]!=-1:
                raise ValueError("invalid difference partition")
            target[d]=i
    if any(x<0 for x in target[1:]):
        raise ValueError("incomplete difference partition")
    eligible=0
    records=0
    missing=0
    samples=[]
    gh=sha256()
    lh=sha256()
    with graphs.open("rb") as census,labels.open("rb") as witnesses:
        while rows:=census.read(48):
            m=witnesses.read(33)
            i=records
            records+=1
            gh.update(rows)
            lh.update(m)
            if len(rows)!=48 or len(m)!=33:
                raise ValueError("malformed record",i)
            if m==bytes([255])*33:
                missing+=1
                continue
            if len(set(m))!=33 or max(m)!=48 or min(m)!=0:
                raise ValueError("bad vertex labels",i)
            if rows.count(m.index(48))!=1:
                if rows.count(m.index(0))!=1:
                    continue
                m=bytes(48-x for x in m)
            diffs=0
            for a,b,c in zip(rows[::3],rows[1::3],rows[2::3]):
                x,y,z=abs(m[a]-m[b]),abs(m[b]-m[c]),abs(m[c]-m[a])
                if target[x]!=target[y] or target[y]!=target[z]:
                    raise ValueError("wrong triangle partition",i)
                diffs|=(1<<x)|(1<<y)|(1<<z)
            if diffs!=(1<<49)-2:
                raise ValueError("wrong edge spectrum",i)
            if eligible in TAKE:
                samples.append(dict(id=i,triangles=[list(rows[j:j+3]) for j in range(0,48,3)],marks=list(m)))
            eligible+=1
        if witnesses.read(1):
            raise ValueError("extra labels")
    if gh.hexdigest()!=GRAPH_SHA or lh.hexdigest()!=LABEL_SHA:
        raise ValueError("unexpected graph or labeling stream")
    sample_bytes=(json.dumps(samples,separators=(",",":"))+"\n").encode("ascii")
    checked=Path(__file__).with_name("fixed-seeds.json")
    if sample_bytes!=checked.read_bytes():
        raise ValueError("sample does not match the checked seed table")
    report=dict(order=16,attempted=records,first_pass_unknown=missing,eligible=eligible,
                source_graphs_sha256=gh.hexdigest(),first_pass_labels_sha256=lh.hexdigest(),
                lower_bound=comb(eligible+7,8)*comb(eligible+1,2))
    output.write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("census_artifact",type=Path,help="flash631-finite-census from PR 3946")
    cli.add_argument("graphs",type=Path,help="graphs.bin produced by the order-16 replay")
    cli.add_argument("new_directory",type=Path)
    cli.add_argument("--labels",type=Path,help="reuse an existing first-pass file (its hash is checked)")
    args=cli.parse_args()
    args.new_directory.mkdir(parents=True,exist_ok=False)
    bank=Path(__file__).with_name("skolem16.txt")
    marks=args.labels
    if marks is None:
        command=run_path(str(args.census_artifact/"replay.py"))["compile_solver"](args.new_directory.resolve())
        marks=args.new_directory/"labels.bin"
        run([*command,"batch",str(bank),str(args.graphs),str(marks),"16000","160","71293","16"],check=True)
    count(args.graphs,marks,bank,args.new_directory/"result.json")
