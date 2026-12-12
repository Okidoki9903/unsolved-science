"""Compare both affine searches against literal balanced-word enumeration."""

import importlib.util
from itertools import combinations
import json
from pathlib import Path
from random import Random
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("independent",HERE/"check_paths.py")
ind=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ind)
rng=Random(420016)


def synthetic(n, chosen, number):
    a=set(chosen);b=set(range(2*n))-a
    D={d:sum(i-j==d for i in a for j in b) for d in range(-2*n,2*n+1)}
    cap=max(D.values())
    weight={d:rng.randint(8,25) if D[d]==min(cap,2*n-abs(d)) else rng.randrange(2)
            for d in D if d}
    slack=sum(weight[d]*(min(cap,2*n-abs(d))-D[d]) for d in weight)
    M=abs(sum(2*i+1-2*n for i in a))
    return dict(n=n,cap=cap,leaf=number,scale=max(slack,1),moment_min=max(0,M-2),moment_max=M+2,
        pos=[sum(weight[j] for j in {d,2*n-d}) for d in range(1,n+1)],
        neg=[sum(weight[-j] for j in {d,2*n-d}) for d in range(1,n+1)],
        lag_pos=[weight[d] for d in range(1,2*n)],lag_neg=[weight[-d] for d in range(1,2*n)])


if __name__=="__main__":
    tests=[];planted=[]
    for n in range(3,9):
        for j in range(3):
            word=rng.sample(range(2*n),n)
            tests.append(synthetic(n,word,len(tests)))
            planted.append(sum(1<<i for i in word))
    # Deliberate contradiction and a loose control with many survivors.
    tests.append(dict(tests[0],leaf=18,moment_min=100,moment_max=100))
    tests.append(dict(tests[3],leaf=19,cap=4,scale=10_000,moment_min=0,moment_max=100))
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"controls.json"
        path.write_text(json.dumps(tests))
        worker=subprocess.run(["pwsh","-NoProfile","-File",str(HERE/"check_paths.ps1"),str(path),"-Control"],
                              check=True,capture_output=True,text=True)
        csharp=json.loads(worker.stdout)
    all_valid=[]
    for i,cfg in enumerate(tests):
        expected=ind.direct(cfg)
        counts,words=ind.scan(cfg,collect=True)
        reported={int(w,16) for w in csharp[i]["witnesses"]}
        if expected!=set(words) or expected!=reported or len(expected)!=counts["survived"]:
            raise ValueError(f"Mismatch at case {i}")
        if i<len(planted) and planted[i] not in expected:
            raise ValueError(f"Lost planted witness in case {i}")
        if any(csharp[i][key]!=value for key,value in counts.items()):
            raise ValueError(f"Different search counts in case {i}")
        all_valid.append(len(expected))
    if all_valid[-2:]!=[0,70]:
        raise ValueError("Failure of empty/complete controls")
    print(json.dumps({"cases":len(tests),"surviving_words":all_valid},indent=2))
