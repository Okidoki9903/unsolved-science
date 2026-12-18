import argparse, json, os, pathlib, subprocess, sys, tempfile, shutil

root = pathlib.Path(__file__).resolve().parent
names = sorted(p.name for p in root.glob("cell_*_160.json"))
expected = {
 ("5","X",8):(44,28),("5","Z",8):(37,20),("6","X",8):(23,9),("6","Z",8):(36,10),
 ("5","X",10):(112,65),("5","Z",10):(113,62),("6","X",10):(97,43),("6","Z",10):(92,31),
 ("5","X",12):(90,51),("5","Z",12):(83,54)
}

def audit(path):
    existing = sorted(p.name for p in path.glob("cell_*_160.json"))
    if existing != names or len(existing)!=20:
        raise ValueError("Expected exactly the 20 fixed simulation banks")
    sums, seeds, ids = {}, set(), set()
    for filename in existing:
        d=json.loads((path/filename).read_text())
        id_=(str(d["period"]),d["basis"],d["depth"])
        triplet=(id_,d["bank"])
        assert id_ in expected and d["bank"] in (0,1) and triplet not in ids
        ids.add(triplet)
        assert d["seed"] not in seeds
        seeds.add(d["seed"])
        assert d["shots"] == 160 and d.get("rounds", 4) == 4
        assert d["p"]==0.0015 and d["n"] in (1375,1650)
        w=d["weight_records"]
        assert len(w)==160 and all(len(r)==2 and all(isinstance(v,int) and 0<=v<=d["k"] for v in r) for r in w)
        totals=tuple(sum(row[i]>0 for row in w) for i in range(2))
        assert tuple(d["fails"])==totals
        sums[id_]=tuple(x+y for x,y in zip(sums.get(id_,(0,0)),totals))
    assert sums==expected, (sums,expected)
    return {
      "eight_layer_three_detector_failures":sum(v[1] for k,v in sums.items() if k[2]==8),
      "ten_layer_three_detector_failures":sum(v[1] for k,v in sums.items() if k[2]==10),
      "eight_layer_marginal_failures":sum(v[0] for k,v in sums.items() if k[2]==8),
      "ten_layer_marginal_failures":sum(v[0] for k,v in sums.items() if k[2]==10),
      "padded_one_flag_three_detector_failures":sum(v[1] for k,v in sums.items() if k[2]==12),
    }

if __name__=="__main__":
    ap=argparse.ArgumentParser(description="Audit frozen simulation banks or independently replay them")
    ap.add_argument("--rerun",action="store_true")
    a=ap.parse_args()
    result=audit(root)
    if a.rerun:
        with tempfile.TemporaryDirectory(prefix="phys0001-replay-") as td:
            target=pathlib.Path(td)
            for f in ("fetch_baseline.sh","baseline_sha256.txt","prepare_short.py","compare.py","setup_pad.py"):
                shutil.copyfile(root/f,target/f)
            env={**os.environ,"OPENBLAS_NUM_THREADS":"1","OMP_NUM_THREADS":"1","MPLCONFIGDIR":str(target/"mpl")}
            def cmd(*args):
                subprocess.run(args,cwd=target,env=env,check=True)
            cmd("bash","fetch_baseline.sh")
            cmd(sys.executable,"prepare_short.py")
            cmd(sys.executable,"setup_pad.py")
            cmd(sys.executable,"compare.py","--shots","160","--banks","2","--workers","4")
            cmd(sys.executable,"compare_padded.py","--shots","160","--banks","2","--workers","2")
            assert audit(target)==result
    print(json.dumps(result,indent=2))
