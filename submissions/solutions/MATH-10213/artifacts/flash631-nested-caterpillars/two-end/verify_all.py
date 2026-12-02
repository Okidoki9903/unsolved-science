"""Run the exact two-end proof and independent literal replays."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter

import z3

HERE=Path(__file__).resolve().parent


def main():
    if sys.argv[1:] not in ([],["--json"]):
        raise SystemExit("Use --json to emit the verification record")
    as_json = bool(sys.argv[1:])
    checks=(
        ("First two integer proofs and literals",["first_two_proofs.py"],
         ("UNSAT 1 0 0","UNSAT 1 0 1","UNSAT 1 1 0","UNSAT 1 1 1",
          "UNSAT 2 0 1","UNSAT 2 1 0","2953")),
        ("Order 4m proof",["zero_fast.py"],("0 0 unsat","0 1 unsat","1 0 unsat","1 1 unsat")),
        ("Large hooked orders",["hooked_three_fast.py"],
         ("0 2 unsat","1 0 unsat","1 1 unsat","1 2 unsat")),
        ("Opposite run parities",["direct_three.py","--min","16"],("0 1 unsat","1 0 unsat")),
        ("Equal run parities",["direct_three.py","--equal","--min","16"],("0 0 unsat","1 1 unsat")),
        ("Small orders",["-O","small_check.py"],('"finiteCases": 2135','"smallLiteral": 7')),
        ("Ordinary literal replay",["-O","zero_literal.py"],("4348","1194","unresolved first 20 []")),
        ("Hooked startup and endpoint check",["-O","generic_literal.py"],("42 endpoint/rail/special-mark","3936")),
        ("Arbitrary order 4m integer proof",["arbitrary_zero_symbolic.py"],("32 of 32 unbounded order-4m two-joint queries UNSAT",)),
        ("Arbitrary order 4m literal replay",["-O","arbitrary_zero_literal.py"],
         ("small 4 0","small 8 10","small 12 100","small 16 406","small 20 1128","362","150")),
        ("Arbitrary order 4m+1 integer proof",["arbitrary_one_symbolic.py"],
         ("0 0 unsat","0 1 unsat","1 0 unsat","1 1 unsat")),
        ("Arbitrary order 4m+1 literal replay",["-O","arbitrary_one_literal.py"],
         ("prefix cases 64","literal graphs 5228","'small extra pairing': 1")),
        ("Arbitrary order 4m+2 integer proof",["arbitrary_two_symbolic.py"],("32 unrestricted parity and center regions UNSAT",)),
        ("Arbitrary order 4m+2 literal replay",["-O","arbitrary_two_literal.py"],("small [1, 38, 215, 700, 1725]","312","72")),
        ("Arbitrary order 4s-1 integer proof",["arbitrary_three_symbolic.py"],("Opposite-parity two-site queries UNSAT 64",)),
        ("Arbitrary order 4s-1 literal replay",["-O","arbitrary_three_literal.py"],
         ("small 3 0","small 7 4","small 11 64","small 15 300","small 19 896","small 23 2100","small 27 4224","433","431")),
        ("Final hooked rules",["-O","third_literal.py"],("9684","'direct O with H low': 67")),
    )
    result=[]
    for label,arguments,required in checks:
        command=[sys.executable,"-I","-B",*arguments]
        start=perf_counter()
        report=subprocess.run(command,cwd=HERE,text=True,capture_output=True,encoding="utf-8")
        if report.returncode or any(line not in report.stdout for line in required):
            raise RuntimeError(label,report.returncode,report.stdout,report.stderr)
        record={"check":label,"command":"python -I -B "+" ".join(arguments),
                "wallSeconds":round(perf_counter()-start,3),"result":report.stdout.strip()}
        if not as_json:
            print(label,record["wallSeconds"],flush=True)
        result.append(record)
    sources=sorted(path.name for path in HERE.iterdir()
                   if path.is_file() and path.name!="verified.json")
    siblings=("density/path_density.py","density/density_one_two.py","density/okee2.py",
              "density/density_one_three.py","prescribed/prescribed_one.py",
              "alternating/alternating_davies.py","alternating/alternating_repeat.py",
              "alternating/alternating_zero.py","alternating/alternating_joints.py",
              "density/degree-six-two/pairings.py",
              "joints/two_joint_zero.py")
    sources.extend("../"+name for name in siblings)
    sha={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in sources}
    data={"z3Version":z3.get_version_string(),"checks":result,"Sha256":sha}
    if as_json:
        print(json.dumps(data,indent=2))
    else:
        print("PASS",len(result),"replays; hashes for",len(sha),"files",flush=True)


if __name__=="__main__":
    main()
