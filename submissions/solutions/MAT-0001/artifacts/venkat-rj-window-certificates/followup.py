"""Apply the same Li chemical-potential tests to independently published compositions."""
import argparse
import json
from pathlib import Path
from screen import read_mp,analyze,composition

CANDIDATES = {
 'Li2.8Al0.8Si0.2F6': ('Si-substituted fluoride','https://doi.org/10.1021/acsaem.4c00115'),
 'Li2.5Al0.5Ti0.5F6': ('Ti-substituted fluoride','https://pure.kaist.ac.kr/en/publications/vacancy-induced-lisupsup-conduction-of-lisub3xsubalsub1xsubtisubx/'),
 'LiTaOCl4': ('tantalum oxychloride','https://doi.org/10.3390/cryst15050475'),
 'LiNbOCl4': ('niobium oxychloride','https://doi.org/10.3390/cryst15050475'),
 'Li2Ta2OCl10': ('mixed-phase comparison','https://doi.org/10.1002/aenm.71736'),
 'Li3C3B31H34': ('two-to-one mixed cage lithium salt','https://doi.org/10.1021/acsenergylett.3c02117'),
}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mp',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    groups=read_mp(args.mp)
    rows=[dict(formula=f,role=role,source=ref,**analyze(composition(f),groups))
          for f,(role,ref) in CANDIDATES.items()]
    args.out.write_text(json.dumps(rows,indent=1)+'\n')
