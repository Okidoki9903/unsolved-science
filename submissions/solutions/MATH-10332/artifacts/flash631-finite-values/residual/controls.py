"""Compare the compiled checker with direct enumeration on planted small cases."""

from itertools import combinations
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
from verify import check_all

HERE = Path(__file__).resolve().parent


def small(n, target, prefix, variant):
    L = 2*n
    rng = Random(100*n+variant)
    triangular = lambda m: [[rng.randrange(-5,6) if j<=i else 0 for j in range(m)]
                            for i in range(m)]
    e,o = triangular(n-1),triangular(n+1)
    W = [[0,0] for _ in range(L-1)]
    for d in (2,n-1):
        W[d-1] = [rng.randrange(2,9),rng.randrange(2,9)]
    def sumsq(matrix,z,rows):
        return sum(sum(a*b for a,b in zip(row,z))**2//16 for row in matrix[:rows])
    expected=set()
    Q=0
    for indexes in combinations(range(L),n):
        ones=set(indexes)
        x=[int(i in ones) for i in range(L)]
        E=[x[i]+x[-1-i]-1 for i in range(n)]
        Y=[x[i]-x[-1-i] for i in range(n)]
        if next((t for t in E[:prefix] if t),1)<0:
            continue
        moment=sum((2*i+1-L)*a for i,a in enumerate(x))
        if not 0<=moment<=n*n:
            continue
        counts={}
        for i in ones:
            for j in range(L):
                if j not in ones: counts[i-j]=counts.get(i-j,0)+1
        if max(counts.values())>target:
            continue
        expected.add(sum(1<<i for i in ones))
        deficit=sum(w*(min(target,L-d)-counts.get(d*sgn,0))
                    for d in range(1,L) for sgn,w in zip((1,-1),W[d-1]))
        # Pick a budget guaranteed by evaluation on every actual feasible word.
        Q=max(Q,deficit+sumsq(e,E,prefix)+sumsq(o,[1]+Y,n+1))
    assert expected
    row=dict(n=n,cap=target,Q=Q,qshift=4,e=e,o=o,moment=n*n,
             pos=[sum(W[g-1][0] for g in {d,L-d}) for d in range(1,n+1)],
             neg=[sum(W[g-1][1] for g in {d,L-d}) for d in range(1,n+1)],
             lag=[sum(pair) for pair in W])
    return row,expected


def main():
    branches=[0]*4
    forced=words=0
    with TemporaryDirectory() as temporary:
        folder=Path(temporary)
        listing=[]
        answers=[]
        for n,target in ((3,2),(4,2),(5,3),(6,3),(7,3),(8,4)):
            for variant,prefix in enumerate((0,2,n-1)):
                cert,expected=small(n,target,prefix,variant)
                file=folder/f"{n}-{prefix}.json"
                file.write_text(json.dumps(cert))
                listing.append(dict(file=str(file),prefix=prefix))
                answers.append(expected)
        manifest=folder/"list.json"
        manifest.write_text(json.dumps(listing))
        run=subprocess.run(["pwsh","-NoProfile","-File",str(HERE/"check.ps1"),
                            "-InputFile",str(manifest),"-Controls"],text=True,capture_output=True,check=True)
        results=[json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        assert len(results)==len(answers)
        for result,expected in zip(results,answers):
            got=[int(h,16) for h in result["hits"]]
            assert result["complete"] and len(got)==len(expected) and set(got)==expected
            words+=len(got)
            forced+=result["forcedRows"]
            branches=[a+b for a,b in zip(branches,result["prefixBranches"])]
    assert all(branches) and forced>0
    print(f"{len(answers)} literal word-set controls passed. {words} surviving words, "
          f"{forced} forced rows, prefix branches {branches}.")

    with TemporaryDirectory() as temporary:
        folder=Path(temporary)
        for name in ("coefficients.json","upper.json"):
            (folder/name).write_bytes((HERE/"order63"/name).read_bytes())
        for field in ("square","lag","threshold","triangular"):
            row=json.loads((HERE/"order63"/"row-0.json").read_bytes())
            if field=="square": row["o"][0][0]=2**39
            if field=="lag": row["lag"][0]+=1
            if field=="threshold": row["momentMin"]=1
            if field=="triangular": row["e"][0][1]=1
            (folder/"row-0.json").write_text(json.dumps(row))
            try:
                with redirect_stdout(io.StringIO()):
                    check_all(folder,63,24)
            except ValueError:
                continue
            raise AssertionError(f"Incorrect input accepted: {field}")
    print("Four corrupted inputs rejected.")


if __name__=="__main__":
    main()
