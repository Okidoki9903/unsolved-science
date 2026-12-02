"""Small-order census of oriented words, with an independent binomial count."""
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess


def combinations_count(N, budget):
    # For h positive L runs and r isolated Rs, the end indicators
    # specify r=h-1+e1+e2. Distribute the L surplus among the h runs.
    result = 0
    for h in range(1, N + 1):
        for e1 in (0, 1):
            for e2 in (0, 1):
                r = h - 1 + e1 + e2
                extra = N - r - h
                if 0 <= extra <= budget:
                    result += comb(extra + h - 1, h - 1)
    return result


def schedules(n, bases):
    # A turn replaces (W,g) by (W-g,-g), preserving all three differences.
    seen = set()
    masks = [set(), {1}, *(t for g in range(2,n+1) for t in ({g},{1,g}))]
    for mask in masks:
        for base in bases:
            rows = tuple(sorted(((w-g,-g) if g in mask else (w,g) for w,g in base), reverse=True))
            if rows[0][0]!=3*n+1 or len({w for w,g in rows})!=n or rows in seen:
                continue
            seen.add(rows)
            yield " ".join(str(k) for row in rows for k in row)


def main():
    here = Path(__file__).resolve().parent
    data = json.loads((here / "base-pairings.json").read_text(encoding="utf-8"))
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        exe = folder / "Finite.exe"
        if os.name == "nt":
            cc = Path(os.environ["WINDIR"]) / "Microsoft.NET/Framework64/v4.0.30319/csc.exe"
            subprocess.run([cc, "/nologo", "/optimize+", "/out:"+str(exe), here/"Finite.cs"], check=True)
            launch = [str(exe)]
        else:
            subprocess.run(["mcs", "-optimize+", "-out:"+str(exe), here/"Finite.cs"], check=True)
            launch = ["mono", str(exe)]
        for s in range(1, 13):
            n = 4*s-1
            bases = list(data[str(s)].values())
            for name, base in data[str(s)].items():
                if (sorted(x for w,g in base for x in (w-n,w-g-n)) != [*range(1,2*n),2*n+1]
                        or sorted(g for w,g in base) != list(range(1,n+1))):
                    raise ValueError("invalid base pairing", n, name)
            tables = folder/"tables.txt"
            tables.write_text("\n".join(schedules(n,bases))+"\n",encoding="ascii")
            budget = n-2 if s<8 else 5
            got = subprocess.check_output([*launch,str(tables),str(budget)],text=True).strip()
            expected = f"{n} {budget} {combinations_count(n-1,budget)} 0"
            if got != expected:
                raise ValueError(got,expected)
            print(got,flush=True)


if __name__ == "__main__":
    main()
