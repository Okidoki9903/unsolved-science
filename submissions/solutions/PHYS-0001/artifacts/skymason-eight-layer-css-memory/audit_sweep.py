"""Validate and summarize the higher-noise simulations (standard library only)."""
import argparse,glob,json,pathlib,statistics
want_p=(2500,3000,3500,4000,6000,8000)
def validate(records):
    expected={(p,t,b,d) for p in want_p for t in (5,6) for b in ('X','Z') for d in (8,10)}
    keys=set();seeds=set(); out={}
    for row in records:
        p=round(row["p"]*1_000_000)
        t,b,d=(row[k] for k in ("period","basis","depth"))
        key=(p,t,b,d);assert key in expected and key not in keys
        keys.add(key)
        assert row["bank"]==0 and row["shots"]==96
        assert row["seed"]==271000000+p*10000+1000*d+10*t+int(b=="Z") and row["seed"] not in seeds
        seeds.add(row["seed"])
        assert row["n"]=={5:1375,6:1650}[t] and row["k"]=={5:279,6:334}[t]
        weights=row["weight_records"]
        assert len(weights)==96 and all(len(w)==2 and all(0<=x<=row['k'] for x in w) for w in weights)
        assert [sum(w[i]>0 for w in weights) for i in (0,1)]==row["fails"]
        sums=[sum(x[i] for x in weights) for i in (0,1)]
        assert all(abs(sums[i]/96-row["mean_wrong"][i])<1e-12 for i in (0,1))
        block=out.setdefault((p,d),[0,0,0,0,0,0,[]])
        block[0]+=96;block[1]+=row['fails'][0];block[2]+=row['fails'][1];block[3]+=sums[0];block[4]+=sums[1];block[5]+=96*row['k']
        block[6].append(dict(size=row["n"],basis=b,marginal_failures=row["fails"][0],three_detector_failures=row["fails"][1]))
    assert keys==expected
    return [dict(noise=p/1_000_000,layers=d,shots=k[0],marginal_failures=k[1],three_detector_failures=k[2],
                 marginal_wrong_bit_fraction=k[3]/k[5],three_detector_wrong_bit_fraction=k[4]/k[5],strata=k[6]) for (p,d),k in sorted(out.items())]
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--collect",action="store_true");a=ap.parse_args()
    archive=pathlib.Path("sweep-banks.json")
    if a.collect:
        records=[json.loads(pathlib.Path(f).read_text()) for f in sorted(glob.glob("sweep_*_96.json"))]
        data=validate(records)
        archive.write_text(json.dumps(records,separators=(",",":"))+"\n")
        pathlib.Path("sweep-summary.json").write_text(json.dumps(data,indent=2)+"\n")
    else:
        data=validate(json.loads(archive.read_text()))
        assert data==json.loads(pathlib.Path("sweep-summary.json").read_text())
    for r in data:
        print(f'{r["noise"]:.3%} {r["layers"]:2} {r["three_detector_failures"]:3}/{r["shots"]} three-detector; {r["marginal_failures"]:3}/{r["shots"]} marginal; {r["three_detector_wrong_bit_fraction"]:.3%} wrong bits')
