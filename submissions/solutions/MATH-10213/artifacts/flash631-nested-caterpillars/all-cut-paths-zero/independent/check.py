"""Compare full literal ordinary frames with the finite residual generator."""
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import os
import subprocess

HERE = Path(__file__).resolve().parent


def compile_native(directory, source):
    exe = directory / (source.stem + ".exe")
    if os.name == "nt":
        compiler = Path(os.environ["WINDIR"]) / "Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        subprocess.run([compiler, "/nologo", "/optimize+", "/out:" + str(exe), source], check=True)
        return [str(exe)]
    subprocess.run(["mcs", "-optimize+", "-out:" + str(exe), source], check=True)
    return ["mono", str(exe)]


def main():
    residual = run_path(str(HERE.parent / "finite.py"))["nonisolated_residual"]
    counts = [(6827,34), (109227,120), (1747627,1008), (27962027,8960)]
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        census = compile_native(scratch, HERE / "Audit.cs")
        for m,(tested,failed) in zip(range(4,8),counts,strict=True):
            cases = set(residual(m))
            path = scratch / "candidate-pairs.txt"
            path.write_text("".join(f"{x} {y}\n" for x,y in sorted(cases)),encoding="ascii")
            line = subprocess.check_output([*census,str(m),str(path)],text=True).strip()
            if f"input={tested} " not in line or not line.endswith(f"literalFailures={failed} extraListed=0"):
                raise ValueError("unexpected literal residual",m,line)
            print(line,flush=True)
        probe = compile_native(scratch, HERE / "IsolatedAudit.cs")
        line = subprocess.check_output(probe,text=True).strip()
        if line != ("m=12 all critical half words=50688, ordered half-pair tests=1419264, "
                    "turned=1005312, fixed donor=413952, switched=225792"):
            raise ValueError("unexpected isolated control",line)
        print(line,flush=True)


if __name__ == "__main__":
    main()
