# Seed table for lw.py. Paths are relative to this file; the BB72 file is the repo artifact
# submissions/solutions/PHYS-0001/artifacts/rynkatze-bb72-12-6.json (override with the BB72 environment variable).
import json,os
from prep import *
_D=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","seeds")
_BB=os.environ.get("BB72",os.path.join(_D,"..","..","..","..","..","..","solutions","PHYS-0001","artifacts","rynkatze-bb72-12-6.json"))
SEEDS={"bb72":_BB,
"pivot":os.path.join(_D,"pivoted_72_12_6_nonBB.json"),
"a4c3":os.path.join(_D,"a4c3_72_12_6.json"),
"c66":os.path.join(_D,"gate_c66_72_12_6.json")}
def load(name):
    d=json.load(open(SEEDS[name])); n=len(d["H_X"][0]); return rows_to_ints(d["H_X"]),rows_to_ints(d["H_Z"]),n
