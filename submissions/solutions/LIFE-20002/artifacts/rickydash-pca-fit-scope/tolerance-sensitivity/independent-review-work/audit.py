"""Compare two-stage independent fits with all registered tolerance outputs and frozen anchors."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import h5py
import numpy as np
from sklearn.metrics import f1_score

from reconstruct import ARMS, COUNTS, HEADER, PANELS, PATHS, STUDIES, TOLS, decode, digest

METRICS = ("accuracy","official_f1_macro","fixed_f1_macro")
PRIMARY = ("accuracy","fixed_f1_macro")
PAIRS = tuple(itertools.combinations(PATHS,2))


def read_json(path):
    return json.loads(path.read_text())


def verify_published_archive(directory, metadata, independent_file):
    raw = independent_file.read_bytes()
    expected_sha = "098a9f4ff67772dc09f412efe58b63d19942010e297a48ebf03043b42681f1ce"
    chunk_size = 98_304
    assert hashlib.sha256(raw).hexdigest() == expected_sha
    names = [f"part-{i:03d}.bin" for i in range((len(raw) + chunk_size - 1) // chunk_size)]
    assert metadata == {"bytes": len(raw), "sha256": expected_sha, "part_bytes": chunk_size, "parts": names}
    assert sorted(path.name for path in directory.iterdir()) == names
    pieces = []
    inventory = []
    for index, name in enumerate(names):
        piece = (directory / name).read_bytes()
        start = index * chunk_size
        assert piece == raw[start:start + chunk_size], ("Prediction or margin part differs", name)
        pieces.append(piece)
        inventory.append({"name": name, "bytes": len(piece), "sha256": hashlib.sha256(piece).hexdigest()})
    joined = b"".join(pieces)
    assert joined == raw and hashlib.sha256(joined).hexdigest() == expected_sha
    git_blob = hashlib.sha1(f"blob {len(joined)}\0".encode() + joined).hexdigest()
    assert git_blob == "a15a5691c822ef25a2974447179cdacc0b890f09"
    return {"bytes": len(joined), "sha256": expected_sha, "git_blob": git_blob,
            "part_bytes": chunk_size, "part_count": len(names), "parts": inventory}


def sign(x):
    return int(x > 0) - int(x < 0)


def score(truth, guess, universe):
    true = Counter(truth)
    pred = Counter(guess)
    hits = Counter(t for t,p in zip(truth,guess,strict=True) if p == t)
    accuracy = Fraction(sum(hits.values()),len(truth))
    f1s = [Fraction(2 * hits[t],true[t]+pred[t]) if true[t]+pred[t] else Fraction(0) for t in universe]
    macro = sum(f1s,Fraction(0))/len(universe)
    assert abs(float(macro)-f1_score(truth,guess,labels=sorted(universe),average="macro",zero_division=0)) < 1e-12
    return accuracy, macro


def change_key(row):
    return (row["dataset"],row["batch"],row["panel"],row["components"],row["arm"])


def keyed(rows, key):
    result = {key(row):row for row in rows}
    assert len(result) == len(rows)
    return result


def margin_summary(values):
    ordered = sorted(values)
    result = {"count":len(ordered), "at_or_below_threshold":
              {str(t):sum(m<=t for m in ordered) for t in (1e-8,1e-6,1e-4,1e-2)}}
    for name,q in (("minimum",0),("p01",.01),("median",.5),("p99",.99),("maximum",1)):
        if not ordered:
            result[name] = None
            continue
        index = q*(len(ordered)-1)
        lo,hi = math.floor(index),math.ceil(index)
        manual = ordered[lo] + (index-lo)*(ordered[hi]-ordered[lo])
        linear = float(np.quantile(ordered,q,method="linear"))
        assert abs(manual-linear) <= 2e-16
        result[name] = linear
    return result


def audit(evidence, work, human, mouse):
    prior = evidence.parent / "convergence-sensitivity"
    raw_path = work/"independent-predictions.csv.gz"
    fits = read_json(work/"independent-fits.json")
    official = read_json(evidence/"results.json")
    assert set(official) == {"algorithms","component_counts","datasets","inputs","max_iter","parent_commit","prediction_archive",
                             "predeclaration_commit","prediction_diagnostics","sign_summary","software","task_commit","tolerances"}
    assert official["parent_commit"] == "b628df40c4099f89c236a4cd8ca1e0b48152866d"
    scientific_results = {name: value for name, value in official.items() if name != "prediction_archive"}
    previous_bytes = (json.dumps(scientific_results, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    previous_sha = hashlib.sha256(previous_bytes).hexdigest()
    assert previous_sha == "87ae8d894f6ef7c0b3cbe7ceb6c136cb4f8be17c0f9318f4b964c46fa572dfde"
    assert official["predeclaration_commit"] == "34df480ca8a90b47a62c6f2ed23188300a2acd4d"
    assert official["task_commit"] == "f37b6048a071ee81280b05e4b5c582903fa6287b"
    assert official["software"] == fits["software"] and official["max_iter"] == 5000
    assert official["tolerances"] == TOLS and tuple(official["component_counts"]) == COUNTS
    assert tuple(official["algorithms"]) == PATHS and set(official["datasets"]) == set(STUDIES)
    assert official["inputs"] == {s:{"sha256":data[1],"dataset_id":data[0]} for s,data in STUDIES.items()}
    assert digest(raw_path) == fits["prediction_sha256"]
    pred, marg = defaultdict(dict),defaultdict(dict)
    with gzip.open(raw_path,"rt",newline="") as stream:
        rows = csv.DictReader(stream)
        assert tuple(rows.fieldnames) == HEADER
        for row in rows:
            s,b,p,k,t,a,method = (row["dataset"],row["batch"],row["panel"],int(row["components"]),
                                 row["tolerance"],row["arm"],row["algorithm"])
            key = s,b,p,k,a,t,method
            cell = row["cell_id"]
            assert cell not in pred[key]
            pred[key][cell] = row["prediction"]
            marg[key][cell] = float(row["top_two_probability_margin"])
            assert 0 <= marg[key][cell] <= 1
    expected = {(s,b,p,k,a,t,m) for s,(_,_,batches) in STUDIES.items() for b in batches for p in PANELS
                for k in COUNTS for a in ARMS for t in TOLS for m in PATHS}
    fit_records = keyed(fits["fits"], lambda r:change_key(r)+(r["tolerance"],r["algorithm"]))
    assert pred.keys() == marg.keys() == fit_records.keys() == expected
    assert len(expected) == 720 and sum(len(v) for v in pred.values()) == 144000
    # Verify all published labels, keys and margins, including byte order across part boundaries.
    archive = verify_published_archive(evidence/"prediction-parts", official["prediction_archive"], raw_path)

    # Score in a separate process after all predictions have been saved to raw_path.
    truth, sample_order = {},{}
    for (s,(identifier,fingerprint,batches)),path in zip(STUDIES.items(),(human,mouse),strict=True):
        assert digest(path) == fingerprint
        with h5py.File(path,"r") as h:
            assert decode(h["uns/dataset_id"],()) == identifier
            ids = decode(h["obs"][h["obs"].attrs["_index"]])
            labels = decode(h["obs/cell_type"])
            bs = decode(h["obs/batch"])
            assert len(set(ids))==len(ids)==600 and set(bs)==set(batches)
            truth[s] = dict(zip(ids,labels,strict=True))
            for b in batches:
                sample_order[s,b] = ids[bs == b].tolist()
    for key in expected:
        assert list(pred[key]) == list(marg[key]) == sample_order[key[:2]]

    prior_pred = prior/"predictions.csv.gz"
    prior_diagnostics = prior/"independent-review-work"/"alternate-decomposition-check.json"
    prior_work = prior/"independent-review-work"/"independent-results.json"
    assert digest(prior_pred) == "1d2cf6d1c2061eb5acdca3e6e66521b379a00df381691cd334a4005966b02a10"
    assert digest(prior_diagnostics) == "379578f693bf2a556f45a1684e7dd24e5389fb70522644ace38251b67b2cce41"
    assert digest(prior_work) == "8143aaa56d562f3828ad79b98ec5ae374530f8b2d2e42d1046d9094a4aa94243"
    with gzip.open(prior_pred,"rt",newline="") as stream:
        old_rows=keyed(list(csv.DictReader(stream)),lambda r:(r["dataset"],r["cell_id"]))
    assert len(old_rows)==1200
    anchor_n = 0
    alt_ids = {m:{} for m in PATHS[1:]}
    for (s,b,p,k,a,t,m),values in pred.items():
        if t!="default_tolerance":
            continue
        if m=="scipy_gram":
            for cell,guess in values.items():
                old=old_rows[s,cell]
                assert old["batch"]==b and old[f"{p}_{k}_higher_iteration_{a}"]==guess
                anchor_n+=1
        else:
            ref=pred[s,b,p,k,a,t,"scipy_gram"]
            changed=sorted(cell for cell,v in values.items() if v!=ref[cell])
            if changed:
                alt_ids[m][s,b,p,k,a]=changed
    alternate=read_json(prior_diagnostics)
    assert anchor_n==24000 and set(alternate)==set(alt_ids)
    for m,by_fit in alt_ids.items():
        previous=alternate[m]["fits_with_label_differences"]
        assert all(row["budget"]=="higher_iteration" for row in previous)
        assert {change_key(row):sorted(row["cell_ids"]) for row in previous}==by_fit
    old_records=keyed([r for r in read_json(prior_work)["per_fit"] if r["budget"]=="higher_iteration"],change_key)
    for fit,item in old_records.items():
        for m in PATHS:
            current=fit_records[fit+("default_tolerance",m)]
            assert current["n_iter"]==item["iterations"][m] and current["convergence_warning"]==item["warning"]

    diagnostics=official["prediction_diagnostics"]
    assert set(diagnostics)=={"cross_path","default_to_stricter_changed_predictions","default_to_stricter_per_fit",
                              "iteration_summary","strict_tolerance_cross_path_disagreement_change"}
    observed_changes=keyed(diagnostics["default_to_stricter_per_fit"],lambda r:change_key(r)+(r["algorithm"],))
    common_keys=sorted({key[:5] for key in expected})
    changes=Counter()
    for base in common_keys:
        for m in PATHS:
            first=pred[base+("default_tolerance",m)]
            other=pred[base+("stricter_tolerance",m)]
            number=sum(v!=other[c] for c,v in first.items())
            rec=observed_changes[base+(m,)]
            assert set(rec)=={"algorithm","arm","batch","changed_predictions","components","dataset","panel","query_cells"}
            assert rec["query_cells"]==len(first) and rec["changed_predictions"]==number
            changes[m]+=number
    assert len(observed_changes)==360 and dict(changes)==diagnostics["default_to_stricter_changed_predictions"]
    cross_precise={}
    assert set(diagnostics["cross_path"])==set(TOLS)
    for t in TOLS:
        published=diagnostics["cross_path"][t]
        assert set(published)=={"nonunanimous_cell_contexts","pairs","pairwise_comparisons","pairwise_disagreements",
                                "per_fit","unanimous_cell_contexts"}
        per_fit=keyed(published["per_fit"],lambda r:change_key(r)+(r["first"],r["second"]))
        collected={ab:[] for ab in PAIRS}
        absolute_margin_diff={ab:0.0 for ab in PAIRS}
        comparisons={ab:0 for ab in PAIRS}
        nonunanimous=[]
        n_ctx=0
        for base in common_keys:
            cells=sample_order[base[:2]]
            n_ctx+=len(cells)
            for c in cells:
                predicted_labels=[pred[base+(t,m)][c] for m in PATHS]
                if len(set(predicted_labels))!=1:
                    nonunanimous.append([*base,c])
            for ab in PAIRS:
                pa,pb=(pred[base+(t,m)] for m in ab)
                ma,mb=(marg[base+(t,m)] for m in ab)
                different=[c for c in cells if pa[c]!=pb[c]]
                collected[ab].extend(min(ma[c],mb[c]) for c in different)
                absolute_margin_diff[ab]=max(absolute_margin_diff[ab],max(abs(ma[c]-mb[c]) for c in cells))
                comparisons[ab]+=len(cells)
                rec=per_fit[base+ab]
                assert set(rec)=={"arm","batch","components","dataset","disagreements","first","panel","query_cells","second"}
                assert rec["query_cells"]==len(cells) and rec["disagreements"]==len(different)
        assert len(per_fit)==360 and n_ctx==24000
        total=sum(map(len,collected.values()))
        assert sum(comparisons.values())==published["pairwise_comparisons"]==72000
        assert total==published["pairwise_disagreements"]
        assert len(nonunanimous)==published["nonunanimous_cell_contexts"]
        assert n_ctx-len(nonunanimous)==published["unanimous_cell_contexts"]
        recorded={}
        for ab in PAIRS:
            pair="__".join(ab)
            recorded[pair]={"disagreements":len(collected[ab]),"comparisons":comparisons[ab],
                            "smaller_margin_on_disagreements":margin_summary(collected[ab])}
        assert recorded==published["pairs"]
        cross_precise[t]={"comparisons":sum(comparisons.values()),"disagreements":total,"contexts":n_ctx,
                          "nonunanimous_contexts":nonunanimous,"pairs":recorded,
                          "maximum_absolute_margin_difference":{"__".join(ab):v for ab,v in absolute_margin_diff.items()}}
    before=cross_precise["default_tolerance"]["disagreements"]
    after=cross_precise["stricter_tolerance"]["disagreements"]
    desc="decreased" if after<before else "increased" if after>before else "unchanged"
    assert diagnostics["strict_tolerance_cross_path_disagreement_change"]==desc
    iteration={}
    for m in PATHS:
        iteration[m]={}
        for t in TOLS:
            keys=[(s,b,p,k,a,t,m) for s,(_,_,bb) in STUDIES.items() for p in PANELS for b in bb for k in COUNTS for a in ARMS]
            values=[fit_records[key]["n_iter"] for key in keys]
            warns=sum(fit_records[key]["convergence_warning"] for key in keys)
            summary={"values":values,"warnings":warns,"minimum":min(values),
                     "median":float(np.median(values)),"maximum":max(values)}
            assert summary==diagnostics["iteration_summary"][m][t], (m,t,"iteration summary differs")
            iteration[m][t]={k:v for k,v in summary.items() if k!="values"}

    counts=Counter()
    exact_delta={}
    round_delta={}
    independently_scored=[]
    means={}
    sign_details=[]
    retained_by_path=Counter()
    for s,payload in official["datasets"].items():
        assert set(payload)=={"equal_batch_means","folds","retained_signs_by_algorithm","retained_signs_total",
                              "sign_comparisons","total_sign_comparisons"}
        by_fold=keyed(payload["folds"],lambda r:(r["batch"],r["panel"],r["components"],r["algorithm"]))
        batches=STUDIES[s][2]
        assert len(by_fold)==90
        for b,p,k,m in itertools.product(batches,PANELS,COUNTS,PATHS):
            fold=by_fold[b,p,k,m]
            cells=sample_order[s,b]
            ys=[truth[s][c] for c in cells]
            assert fold["dataset"]==s and fold["query_cells"]==len(cells)
            assert set(fold)=={"dataset","batch","panel","components","algorithm","tolerances","query_cells"}
            assert set(fold["tolerances"])==set(TOLS)
            for t in TOLS:
                yr={a:[pred[s,b,p,k,a,t,m][c] for c in cells] for a in ARMS}
                fixed=set(ys)|set(yr[ARMS[0]])|set(yr[ARMS[1]])
                frac={}
                by_arm={}
                for a in ARMS:
                    key=s,b,p,k,a,t,m
                    own=set(ys)|set(yr[a])
                    acc,official_f1=score(ys,yr[a],own)
                    _,fixed_f1=score(ys,yr[a],fixed)
                    frac[a]=dict(zip(METRICS,(acc,official_f1,fixed_f1)))
                    by_arm[a]={q:float(v) for q,v in frac[a].items()}
                    by_arm[a].update(official_class_count=len(own),fixed_class_count=len(fixed),
                                     n_iter=fit_records[key]["n_iter"],convergence_warning=fit_records[key]["convergence_warning"])
                    counts["arm_score_records"]+=1
                ky=s,b,p,k,t,m
                exact_delta[ky]={q:frac[ARMS[1]][q]-frac[ARMS[0]][q] for q in METRICS}
                round_delta[ky]={q:float(frac[ARMS[1]][q])-float(frac[ARMS[0]][q]) for q in METRICS}
                expected_fold={"arms":by_arm,"training_minus_all":round_delta[ky]}
                assert expected_fold==fold["tolerances"][t], ("fold values differ",ky)
                independently_scored.append({"dataset":s,"batch":b,"panel":p,"components":k,"algorithm":m,
                                             "tolerance":t,"query_cells":len(cells),**expected_fold})
                counts["fold_contrast_records"]+=1
        local_retained=Counter()
        for m,p,k in itertools.product(PATHS,PANELS,COUNTS):
            raw_exact={}
            for t in TOLS:
                keys=[(s,b,p,k,t,m) for b in batches]
                raw_exact[t]={q:sum(exact_delta[key][q] for key in keys)/3 for q in METRICS}
                nums={q:math.fsum(round_delta[key][q] for key in keys)/3 for q in METRICS}
                assert nums==payload["equal_batch_means"][m][p][str(k)][t]
                assert all(sign(nums[q])==sign(raw_exact[t][q]) for q in METRICS)
                means[s,m,p,k,t]=nums
                counts["equal_batch_mean_values"]+=3
            for q in PRIMARY:
                ds=sign(raw_exact["default_tolerance"][q])
                hs=sign(raw_exact["stricter_tolerance"][q])
                shift=means[s,m,p,k,"stricter_tolerance"][q]-means[s,m,p,k,"default_tolerance"][q]
                target={"default_tolerance_sign":ds,"stricter_tolerance_sign":hs,
                        "retained":ds==hs,"stricter_minus_default_mean":shift}
                assert target==payload["sign_comparisons"][m][p][str(k)][q]
                sign_details.append({"dataset":s,"algorithm":m,"panel":p,"components":k,"metric":q,**target,
                                     "default_mean":means[s,m,p,k,"default_tolerance"][q],
                                     "stricter_mean":means[s,m,p,k,"stricter_tolerance"][q]})
                local_retained[m]+=int(ds==hs)
        assert dict(local_retained)==payload["retained_signs_by_algorithm"]
        assert (sum(local_retained.values()),60)==(payload["retained_signs_total"],payload["total_sign_comparisons"])
        retained_by_path.update(local_retained)
    assert official["sign_summary"]=={"retained_by_algorithm":dict(retained_by_path),
                                      "retained_total":sum(retained_by_path.values()),"total_comparisons":len(sign_details)}
    with (evidence/"summary.csv").open(newline="") as stream:
        rows=keyed(list(csv.DictReader(stream)),lambda r:(r["dataset"],r["algorithm"],r["panel"],int(r["components"]),r["tolerance"]))
    assert rows.keys()==means.keys() and len(rows)==120
    for key,row in rows.items():
        assert set(row)=={"dataset","algorithm","panel","components","tolerance",*METRICS}
        assert {q:float(row[q]) for q in METRICS}==means[key]
    remaining=[r for r in sign_details if not r["retained"]]
    all_human_alt=all(s=="human_immune" for x in alt_ids.values() for s,b,p,k,a in x)
    full_report={"counts":dict(counts),"fits":len(fit_records),"predictions":sum(len(x) for x in pred.values()),
                 "margins":sum(len(x) for x in marg.values()),"cross_path":cross_precise,"iteration_summary":iteration,
                 "default_to_stricter_changes":dict(changes),"sign_count":len(sign_details),
                 "sign_retained":sum(retained_by_path.values()),"retained_by_path":dict(retained_by_path),"exceptions":remaining,
                 "sign_comparisons":sign_details,"source":fits["source"],"software":fits["software"],
                 "prior_scipy_label_anchor":anchor_n,"prior_alternate_id_differences":
                     {m:sum(len(ids) for ids in by_fit.values()) for m,by_fit in alt_ids.items()},
                 "prior_alternate_differences_all_human":all_human_alt,"prior_default_tolerance_n_iter_warning_records":len(old_records)*3,
                 "per_path_per_tolerance_queries":24000,"human_per_path_per_tolerance_queries":12000,
                 "prediction_archive":archive,
                 "pre_packaging_results_sha256":previous_sha,
                 "evidence_sha256":{n:digest(evidence/n) for n in ("PROTOCOL.md","results.json","summary.csv")}}
    (work/"independent-results.json").write_text(json.dumps(full_report,sort_keys=True,indent=2)+"\n")
    (work/"independent-fold-scores.json").write_text(json.dumps(independently_scored,sort_keys=True,indent=2)+"\n")
    log = {k:v for k,v in full_report.items() if k not in ("cross_path","sign_comparisons","source","software")}
    log["prediction_archive"] = {k:v for k,v in archive.items() if k != "parts"}
    print(json.dumps(log,sort_keys=True,indent=2))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    parser=argparse.ArgumentParser()
    for name in ("evidence","work","human","mouse"):
        parser.add_argument("--"+name,type=Path,required=True)
    arg=parser.parse_args()
    audit(arg.evidence,arg.work,arg.human,arg.mouse)
