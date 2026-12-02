"""Retry only missing witnesses; keep the original search output intact."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
import json


def retry(n, graphs, labels, banks, solver, output, nodes, restart, seed):
    width=2*n+1
    unknown=bytes([255])*width
    current=bytearray(labels.read_bytes())
    size=graphs.stat().st_size
    if size%(3*n) or len(current)!=size//(3*n)*width:
        raise ValueError("inconsistent graph and label record counts")
    pending=[i for i in range(len(current)//width) if current[i*width]==255]
    subset=output.with_suffix(".pending-graphs")
    answers=output.with_suffix(".retry-labels")
    with graphs.open("rb") as source, subset.open("xb") as dst:
        for i in pending:
            if current[i*width:(i+1)*width]!=unknown:
                raise ValueError("invalid unknown marker",i)
            source.seek(i*3*n)
            dst.write(source.read(3*n))
    command=solver if isinstance(solver,list) else [str(solver.resolve())]
    log=run([*command,"batch",str(banks),str(subset),str(answers),
             str(nodes),str(restart),str(seed),str(n)],capture_output=True,text=True,check=True)
    recovered=answers.read_bytes()
    if len(recovered)!=width*len(pending):
        raise ValueError("incomplete second search")
    still=[]
    for k,i in enumerate(pending):
        row=recovered[k*width:(k+1)*width]
        if row==unknown:
            still.append(i)
        current[i*width:(i+1)*width]=row
    with output.open("xb") as f:
        f.write(current)
    print(json.dumps(dict(order=n,pending_indices=pending,remaining=still,
                          nodes=nodes,restart=restart,seed=seed,solver_output=log.stdout.strip())))


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int)
    for name in ("graphs","labels","banks","solver","output"):
        cli.add_argument(name,type=Path)
    for name in ("nodes","restart","seed"):
        cli.add_argument(name,type=int)
    retry(**vars(cli.parse_args()))
