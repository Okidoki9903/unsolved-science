"""Regenerate and independently audit all literal labelings at order 15 or 16."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from shutil import which
from subprocess import check_output, run
import gzip
import json
import os


HERE=Path(__file__).resolve().parent
ORDERS={
    15:(321572,6000,120,"6439d15f7bd039af6a9f04417dc600f9e496d621920a508c491af331f0469859",
        "696da9f260e90d5c51e3af13a7f312525541ac20d366fb5dec085ca1fe646925"),
    16:(1063146,10000,150,"cac9b85dc4847f4bbf363f21570177991b61df3d94e6062f7d5808148406afd1",
        "dc41b4c60becbf75e0d5495a952522fc34c8f394f7ce5b4aaa4bef0c13dfe05a"),
}


def compile_solver(work):
    source=HERE/"BankSearch.cs"
    exe=work/"BankSearch.exe"
    if os.name=="nt":
        compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        if compiler.is_file():
            run([str(compiler),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
            return [str(exe)]
    if which("mcs") and which("mono"):
        run(["mcs","-optimize+","-out:"+str(exe),str(source)],check=True)
        return ["mono",str(exe)]
    if which("dotnet"):
        sdks=check_output(["dotnet","--list-sdks"],text=True).splitlines()
        majors=[int(line.split(".")[0]) for line in sdks if line[:1].isdigit()]
        if majors and max(majors)>=6:
            project=work/"BankSearch.csproj"
            version=max(majors)
            project.write_text('<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup>'
                               f'<OutputType>Exe</OutputType><TargetFramework>net{version}.0</TargetFramework>'
                               '</PropertyGroup></Project>',encoding="utf-8")
            (work/"BankSearch.cs").write_bytes(source.read_bytes())
            run(["dotnet","build",str(project),"-c","Release","--nologo","-m:1"],check=True)
            return ["dotnet",str(work/"bin"/"Release"/f"net{version}.0"/"BankSearch.dll")]
    raise RuntimeError("A C# compiler is required (Windows .NET Framework, Mono or the .NET SDK).")


def replay(n,work):
    count,nodes,restart,graph_hash,cert_hash=ORDERS[n]
    work=work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    solver=compile_solver(work)
    graphs=work/"graphs.bin"
    generator=run_path(str(HERE/"generate.py"))
    topology=generator["generate"](n,graphs)
    if topology["sha256"]!=graph_hash or topology["generated"]!=count:
        raise ValueError("unexpected census",topology)
    banks=HERE/f"banks{n}.txt"
    marks=work/"first.bin"
    run([*solver,"batch",str(banks),str(graphs),str(marks),str(nodes),str(restart),"71293",str(n)],check=True)
    if n==15:
        final=work/"recovered.bin"
        run_path(str(HERE/"retry.py"))["retry"](n,graphs,marks,banks,solver,final,100000,280,61319)
        marks=final
    cert=work/f"order{n}.rsc.gz"
    run_path(str(HERE/"pack.py"))["pack"](n,graphs,marks,cert,count)
    audit=run_path(str(HERE/"check.py"))
    report=audit["controls"]()
    with gzip.open(cert,"rb") as stream:
        report.update(audit["verify_stream"](stream,n))
    digest=sha256()
    with gzip.open(cert,"rb") as stream:
        for block in iter(lambda:stream.read(65536),b""):
            digest.update(block)
    if digest.hexdigest()!=cert_hash:
        raise ValueError("literal witness stream does not match the recorded run")
    report["uncompressed_sha256"]=digest.hexdigest()
    (work/"final-audit.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("order",type=int,choices=ORDERS)
    cli.add_argument("new_directory",type=Path)
    args=cli.parse_args()
    replay(args.order,args.new_directory)
