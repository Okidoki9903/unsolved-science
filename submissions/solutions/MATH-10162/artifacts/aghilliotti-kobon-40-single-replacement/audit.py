"""Check emitted maxima through an independent direct arrangement recount."""

import argparse
from fractions import Fraction
from pathlib import Path
import re

from verify import adjacency_count, exact_faces, read


def counts_for_line(rows, row, vertical, slope, intercept, direct=False):
    local=rows.copy()
    if vertical:
        shear=1
        while any(1+shear*m==0 for m,b in rows):
            shear+=1
        local=[(m/(1+shear*m),b/(1+shear*m)) for m,b in rows]
        local[row]=Fraction(1,shear),-intercept/shear
    else:
        local[row]=slope,intercept
    n=adjacency_count(local)
    if direct and len(exact_faces(local))!=n:
        raise ValueError("independent triangle-face counts disagree")
    return n


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arrangement")
    parser.add_argument("log")
    parser.add_argument("--direct",action="store_true")
    args=parser.parse_args()
    rows=read(args.arrangement)
    checked=0
    row=None
    match=r"\s+candidate count=(\d+) vertical=([01]) slope=([^ ]+) intercept=([^ ]+)"
    for line in Path(args.log).read_text().splitlines():
        if line.startswith("row "):
            row=int(line.split()[1])
        rec=re.fullmatch(match,line)
        if not rec:
            continue
        count=int(rec[1])
        result=counts_for_line(rows,row,rec[2]=="1",Fraction(rec[3]),Fraction(rec[4]),args.direct)
        if count!=result:
            raise ValueError(f"row {row}: {line}; independent recount={result}")
        checked+=1
    print(f"{checked} independently recounted sample arrangements")
