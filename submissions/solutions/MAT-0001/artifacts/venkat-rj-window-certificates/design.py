"""Trace halide substitution in two fast oxychlorides and one vacancy-bearing fluoride."""
import argparse
import json
from pathlib import Path
from screen import analyze,composition,read_mp

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mp',type=Path)
    ap.add_argument('out',type=Path)
    args=ap.parse_args()
    groups=read_mp(args.mp)
    result=[]
    for backbone,sites in [('LiTaO',4),('LiNbO',4),('Li2.8Al0.8Si0.2',6)]:
        for i in range(4*sites+1):
            chloride=i/4
            fluoride=sites-chloride
            formula=backbone+(f'Cl{chloride:g}' if chloride else '')+(f'F{fluoride:g}' if fluoride else '')
            result.append(dict(formula=formula,backbone=backbone,chloride=chloride,fluoride=fluoride,
                               **analyze(composition(formula),groups)))
    args.out.write_text(json.dumps(result,indent=1)+'\n')
