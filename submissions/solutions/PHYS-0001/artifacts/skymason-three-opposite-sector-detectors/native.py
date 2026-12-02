"""Emit the deterministic input matrices and run the registered PHYS-0001 verifier."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"source"))
from family import check_matrices


def emit(path,period):
    n,x,z=check_matrices(period)
    fill=bytearray(b"["+b"0,"*(n-1)+b"0]")
    with path.open("wb") as out:
        out.write(b'{"max_weight_limit":6')
        for name,matrix in ((b"H_X",x),(b"H_Z",z)):
            out.write(b',"'+name+b'":[')
            for i,row in enumerate(matrix):
                bits=fill.copy()
                for site in row:
                    bits[1+2*site]=ord("1")
                if i:
                    out.write(b",")
                out.write(bits)
            out.write(b"]")
        out.write(b"}\n")


def check(repo):
    reports={}
    for t in [5,6]:
        with TemporaryDirectory(prefix="phys-herald-native-") as tmp:
            path=Path(tmp)/"solution.json"
            emit(path,t)
            verifier=repo/"verifiers/phys-0001-qldpc/verify.py"
            cmd=[sys.executable,"-B",str(verifier),str(path)]
            data=json.loads(subprocess.run(cmd,check=True,capture_output=True,text=True).stdout)
            if not data["verified"] or not data["meets_spec_targets"]:
                raise ValueError("Matrix does not pass the registered LDPC and rate checks")
            if (data["n_physical_qubits"],data["k_logical_qubits"],data["max_generator_weight"],data["commutation_violations"]) != (275*t,{5:279,6:334}[t],6,0):
                raise ValueError("Unexpected native CSS parameters")
            official=subprocess.run([sys.executable,"-B","tools/unsolved.py","verify","PHYS-0001",str(path)],
                                    cwd=repo,check=True,text=True,capture_output=True)
            reports[str(t)]={"registered":data,"payload_sha256":sha256(path.read_bytes()).hexdigest(),
                             "registered_script_sha256":sha256(verifier.read_bytes()).hexdigest(),
                             "official_cli_exit":official.returncode}
    return reports


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--period",type=int,choices=[5,6])
    ap.add_argument("--emit",type=Path)
    ap.add_argument("--repo",type=Path)
    a=ap.parse_args()
    if a.emit:
        if a.period is None: ap.error("--emit needs --period 5 or 6")
        emit(a.emit,a.period)
    if a.repo:
        print(json.dumps(check(a.repo.resolve()),indent=2))
