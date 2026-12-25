"""Crossed-treatment prediction of visible reproductive-taxon counts in ThreeD grassland turfs."""
import argparse
import csv
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import shutil
from statistics import mean
import urllib.request

ROOT = Path(__file__).resolve().parent
SHA256 = "0d5394fccceb37b9fd2d6957c0fc5f9f68ed16e19c192111bfeb034713f31f70"
URL = "https://zenodo.org/records/17301125/files/viii_Three-D_clean_community_presence_2019-2022.csv?download=1"
YEARS = ("2019", "2022")
CELLS = ("AC", "AI", "WC", "WI")


def get_source(path, fetch):
    if fetch and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        partial = path.with_suffix(".part")
        with urllib.request.urlopen(URL, timeout=180) as source, partial.open("wb") as dest:
            shutil.copyfileobj(source, dest)
        with partial.open("rb") as source:
            if hashlib.file_digest(source, "sha256").hexdigest() != SHA256:
                raise ValueError("The downloaded data differ from archive v003.")
        partial.replace(path)
    with path.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != SHA256:
            raise ValueError("Unexpected ThreeD data version.")


def summarize_turfs(path):
    observed = defaultdict(set)
    scored = defaultdict(set)
    fertile = defaultdict(set)
    surveyed = defaultdict(set)
    dates = defaultdict(set)
    doses = defaultdict(set)
    metadata = {}
    with path.open(newline="") as source:
        for r in csv.DictReader(source):
            if r["Namount_kg_ha_y"] != "NA":
                doses[r["Nlevel"]].add(float(r["Namount_kg_ha_y"]))
            if r["year"] not in YEARS or r["grazing"] not in ("C", "I"):
                continue
            turf = r["turfID"]
            info = (r["origSiteID"], int(r["origBlockID"]), r["Nlevel"], r["warming"] + r["grazing"])
            if metadata.setdefault(turf, info) != info:
                raise ValueError(f"Inconsistent assignment for {turf}")
            k = (r["year"], turf)
            if r["date"] != "NA":
                dates[k].add(r["date"])
            pair = (r["subplot"], r["species"])
            if r["variable"] == "presence" and r["value"] == "1":
                observed[k].add(pair)
                surveyed[k].add(r["subplot"])
            if r["variable"] == "fertile":
                assert r["value"] in ("0", "1")
                scored[k].add(pair)
                if r["value"] == "1":
                    fertile[k].add(r["species"])
    assert len(doses) == 10 and all(len(v) == 1 for v in doses.values())
    summaries = []
    for (year, turf), seen in sorted(observed.items()):
        orphan_scores = scored[year,turf] - seen
        assert all(name in fertile[year,turf] for _, name in orphan_scores)
        assert len(dates[year,turf]) == 1
        site, block, level, cell = metadata[turf]
        recorded = fertile[year,turf]
        unscored = seen - scored[year,turf]
        possible = {name for _, name in unscored} - recorded
        def named_count(names):
            return sum(not name.lower().startswith("unknown") for name in names)
        summaries.append(dict(year=int(year), turf=turf, site=site, block=block, level=int(level),
                              dose=next(iter(doses[level])), cell=cell, date=next(iter(dates[year,turf])),
                              subplots=len(surveyed[year,turf]), unscored_records=len(unscored), orphan_scores=len(orphan_scores),
                              positive_labels=len(recorded), fertile=named_count(recorded),
                              upper=named_count(recorded | possible),
                              no_carex=named_count(n for n in recorded if not n.startswith("Carex "))))
    assert len(metadata) == 80 and len(summaries) == 160
    return summaries


def panel(turfs, outcome, endpoint):
    blocks = defaultdict(dict)
    by_turf = defaultdict(dict)
    for r in turfs:
        by_turf[r["turf"]][r["year"]] = r
    for turf, pair in by_turf.items():
        assert set(pair) == {2019, 2022}
        pre, post = pair[2019], pair[2022]
        if endpoint == "change":
            y = post[outcome] - pre[outcome]
            low, high = post["fertile"] - pre["upper"], post["upper"] - pre["fertile"]
        else:
            y = post[outcome]
            low, high = post["fertile"], post["upper"]
        k = post["site"], post["block"], post["dose"]
        assert post["cell"] not in blocks[k]
        blocks[k][post["cell"]] = dict(y=y, low=low, high=high, turf=turf, pre=pre[outcome])
    assert len(blocks) == 20 and all(set(b) == set(CELLS) for b in blocks.values())
    return blocks


def difference(b, field):
    return b["WI"][field] - b["WC"][field] - b["AI"][field] + b["AC"][field]


def predictions(blocks, endpoint):
    # Only zero-dose blocks supply the transfer term. The three comparison cells
    # in a positive-dose block are measured at that dose on other turfs.
    training = defaultdict(list)
    for (site, block, dose), values in sorted(blocks.items()):
        if dose == 0:
            lower = values["WI"]["low"] - values["WC"]["high"] - values["AI"]["high"] + values["AC"]["low"]
            upper = values["WI"]["high"] - values["WC"]["low"] - values["AI"]["low"] + values["AC"]["high"]
            training[site].append((block, difference(values, "y"), lower, upper))
    out = []
    for (site, block, dose), values in sorted(blocks.items()):
        if dose == 0:
            continue
        controls = training[site]
        assert len(controls) == 3
        ac, ai, wc, test = (values[key] for key in CELLS)
        additive = wc["y"] + ai["y"] - ac["y"]
        transfer = mean(v[1] for v in controls)
        predictions_loo = [additive + mean(q[1] for q in controls if q != t) for t in controls]
        # Conditional bounds for all unscored statuses among recorded taxa.
        lo = wc["low"]+ai["low"]-ac["high"] + mean(v[2] for v in controls) - test["high"]
        hi = wc["high"]+ai["high"]-ac["low"] + mean(v[3] for v in controls) - test["low"]
        out.append(dict(site=site, block=block, dose=dose, turf=test["turf"], observed=test["y"],
                        additive=additive, transferred=additive+transfer,
                        persistence=0 if endpoint == "change" else test["pre"],
                        feasible_transfer=max(-test["pre"] if endpoint == "change" else 0, additive+transfer),
                        transfer_term=transfer, error=additive+transfer-test["y"],
                        min_error_unscored=lo, max_error_unscored=hi,
                        **{f"omit_zero_{i+1}": val for i,val in enumerate(predictions_loo)}))
    assert len(out) == 14
    return sorted(out, key=lambda r: (r["site"], r["dose"]))


def metrics(rows):
    scores = {}
    for site in sorted({r["site"] for r in rows}):
        group = [r for r in rows if r["site"] == site]
        def mae(col, selection):
            return mean(abs(r[col]-r["observed"]) for r in selection)
        loo_training = [mae(f"omit_zero_{i}",group) for i in (1,2,3)]
        loo_target = [mae("transferred",group[:i]+group[i+1:]) for i in range(len(group))]
        scores[site] = dict(n=len(group), mean_observed=mean(r["observed"] for r in group),
                            mean_error=mean(r["error"] for r in group), transferred_mae=mae("transferred",group),
                            additive_mae=mae("additive",group), persistence_mae=mae("persistence",group),
                            feasible_transfer_mae=mae("feasible_transfer",group),
                            omit_training_mae_range=[min(loo_training),max(loo_training)],
                            omit_target_mae_range=[min(loo_target),max(loo_target)])
    return scores


def write_csv(path, rows):
    with path.open("w",newline="") as dest:
        writer=csv.DictWriter(dest,fieldnames=rows[0],lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path)
    parser.add_argument("--fetch",action="store_true")
    parser.add_argument("--out-dir",type=Path,required=True)
    args=parser.parse_args()
    get_source(args.data,args.fetch)
    args.out_dir.mkdir(parents=True,exist_ok=True)
    turfs=summarize_turfs(args.data)
    write_csv(args.out_dir/"turfs.csv",turfs)
    outputs={}
    for name,outcome,endpoint in (("all","fertile","change"),("no_sedges_Carex","no_carex","change"),
                                   ("including_unknown_labels","positive_labels","change"),("post_only","fertile","post")):
        rows=predictions(panel(turfs,outcome,endpoint),endpoint)
        outputs[name]=metrics(rows)
        if name=="all":
            write_csv(args.out_dir/"predictions.csv",rows)
    (args.out_dir/"metrics.json").write_text(json.dumps(outputs,indent=2)+"\n")
    print(json.dumps(outputs["all"],indent=2))


if __name__=="__main__":
    main()
