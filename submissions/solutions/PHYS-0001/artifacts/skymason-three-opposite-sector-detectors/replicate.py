"""Independent, locked replication of the primary period-five experiment."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

from three import score

HERE=Path(__file__).resolve().parent

if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("basis",choices=["X","Z"])
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    design=json.loads((HERE/"replication_design.json").read_bytes())
    for path,expected in design["locked_files_sha256"].items():
        if sha256((HERE/path).read_bytes()).hexdigest()!=expected:
            raise ValueError(f"The locked implementation at {path} has changed")
    seeds=[b+5000+100*int(args.basis=="Z")+1 for b in design["offsets"]]
    report=score(5,args.basis,.0015,seeds,design["shots_per_bank"])
    part=args.output.with_suffix(".tmp")
    part.write_text(json.dumps(report,indent=2)+"\n")
    part.replace(args.output)
