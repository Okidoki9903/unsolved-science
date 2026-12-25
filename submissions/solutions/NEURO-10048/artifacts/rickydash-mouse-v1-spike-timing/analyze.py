"""Held-block decoding of grating temporal frequency using Allen mouse V1."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import hashlib
import gzip
import json
from pathlib import Path

import numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from threadpoolctl import threadpool_limits

FREQ = np.array([1, 2, 4, 8, 15])
SEED = 20261202
UNITS = 16


def consistency(times, events, count, ntrials):
    shape = (ntrials, UNITS)
    denom = count * (count - 1)
    pairs = []
    for frequency in FREQ:
        phase = times * (2 * np.pi * frequency)
        re = np.bincount(events, weights=np.cos(phase), minlength=count.size)
        im = np.bincount(events, weights=np.sin(phase), minlength=count.size)
        numer = re * re + im * im - count
        ppc = np.divide(numer, denom, out=np.zeros_like(numer), where=denom > 0)
        if np.max(ppc, initial=0) > 1.0000001 or np.min(ppc, initial=0) < -1.0000001:
            raise ValueError("Out of range pairwise phase consistency")
        pairs.append(ppc.reshape(shape))
    return np.concatenate(pairs, axis=1)


def fit_score(features, target, train, test, actual):
    scaler = StandardScaler().fit(features[train])
    lr = LogisticRegression(C=.1, class_weight="balanced", solver="lbfgs", max_iter=2000)
    lr.fit(scaler.transform(features[train]), target[train])
    if lr.n_iter_.max() >= 2000:
        raise ArithmeticError("Fit did not converge")
    pred = lr.predict(scaler.transform(features[test]))
    recalls = [float(np.mean(pred[actual == f] == f)) for f in FREQ]
    return float(np.mean(recalls)), recalls, pred


def jitter_times(times, width_ms, rng):
    bins = 1000 // width_ms
    original_bins = np.minimum((times * bins).astype(np.int32), bins-1)
    new = (original_bins + rng.random(len(times))) / bins
    if not np.array_equal(np.minimum((new * bins).astype(np.int32), bins-1), original_bins):
        raise ArithmeticError("Jitter changed a spike's interval")
    return new


def session_scores(args):
    session, folder = args
    sid = session["session"]
    meta = json.loads((folder / f"{sid}.json").read_text())
    if meta["etag"] != session["etag"]:
        raise ValueError("Cached extraction refers to another source revision")
    if meta["status"] != "included":
        return meta, {}, []
    npz = folder / f"{sid}.npz"
    if hashlib.sha256(npz.read_bytes()).hexdigest() != meta["extraction_sha256"]:
        raise ValueError("Extraction hash mismatch")
    with np.load(npz,allow_pickle=False) as data:
        t, e, y, angle, blocks, ids = (data[k] for k in ["times","events","frequency","orientation","block","trial_ids"])
    test = blocks == max(blocks)
    train, actual = ~test, y[test]
    count = np.bincount(e, minlength=len(y)*UNITS)
    assert count.size == len(y)*UNITS and int(count.sum()) == meta["spikes"]
    base = np.log1p(count.reshape(len(y),UNITS))
    timing = consistency(t,e,count,len(y))
    augmented = np.column_stack((base, timing))
    scores = {}
    predictions = []
    def score(arm, rep, features, labels):
        v, recalls, guesses = fit_score(features,labels,train,test,actual)
        scores[(arm,rep)] = (v,recalls)
        predictions.extend((sid,int(trial),int(a),int(true),arm,rep,int(guess))
                           for trial,a,true,guess in zip(ids[test],angle[test],actual,guesses,strict=True))

    with threadpool_limits(limits=1):
        score("count",0,base,y)
        score("count_timing",0,augmented,y)
        for width in (20,100,1000):
            for rep in range(5):
                rng = np.random.default_rng(np.random.SeedSequence([SEED,sid,width,rep]))
                control = jitter_times(t,width,rng)
                feat = consistency(control,e,count,len(y))
                score(f"jitter_{width}ms",rep,np.column_stack((base,feat)),y)
        for rep in range(5):
            rng = np.random.default_rng(np.random.SeedSequence([SEED,sid,8671,rep]))
            labels = y.copy()
            for b in np.unique(blocks[train]):
                for a in np.unique(angle[train]):
                    idx = np.flatnonzero(train & (blocks == b) & (angle == a))
                    labels[idx] = rng.permutation(y[idx])
            score("shuffle_labels",rep,augmented,labels)
    return meta, scores, predictions


def write_csv(path,header,rows):
    with path.open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def summary(cohort, records):
    arms = list(records[0])
    values = {arm: np.array([d[arm][0] for d in records]) for arm in arms}
    rng = np.random.default_rng(SEED)
    boot = rng.integers(0,len(records),size=(20000,len(records)))
    def describe(vec):
        ci = np.quantile(vec[boot].mean(axis=1),[.025,.975])
        return {"mean": float(vec.mean()), "paired_bootstrap_95": ci.tolist()}
    estimates = {arm: dict(describe(v), class_recalls=list(np.mean([d[arm][1] for d in records],axis=0)))
                 for arm,v in values.items()}
    contrasts = {f"count_timing_minus_{arm}": describe(values["count_timing"]-v)
                 for arm,v in values.items() if arm != "count_timing"}
    diff = values["count_timing"] - values["count"]
    scope = [c for c in cohort if c["status"] == "included"]
    return {"screened_mice":len(cohort),"included_mice":len(records),"training_trials":sum(sum(c["class_counts_train_test"][0]) for c in scope),
            "test_trials":sum(sum(c["class_counts_train_test"][1]) for c in scope),
            "spikes":sum(c["spikes"] for c in scope), "excluded_invalid_trials_in_included_sessions":sum(c["excluded_invalid_trials"] for c in scope),
            "frequencies_hz":FREQ.tolist(), "arms":estimates, "paired_contrasts":contrasts,
            "primary_gain_mouse_counts":{"higher":int(np.sum(diff>1e-12)),"equal":int(np.sum(abs(diff)<=1e-12)),"lower":int(np.sum(diff < -1e-12))}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("extraction",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=3)
    args = p.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    pinned = json.loads(Path(__file__).with_name("source_objects.json").read_text())["cohort"]
    metas, raw, decisions, records = [], [], [], []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for meta,scores,pred in pool.map(session_scores,[(c,args.extraction) for c in pinned]):
            metas.append(meta)
            if not scores:
                continue
            decisions.extend(pred)
            arms = {}
            for (arm,rep),(acc,recalls) in scores.items():
                raw.append((meta["session"],arm,rep,acc,*recalls))
                arms.setdefault(arm,[]).append([acc,*recalls])
            means = {a:np.mean(v,axis=0) for a,v in arms.items()}
            records.append({a:(v[0],v[1:]) for a,v in means.items()})
    result = summary(metas,records)
    (args.output / "cohort.json").write_text(json.dumps(metas, indent=2)+"\n")
    (args.output / "results.json").write_text(json.dumps(result, indent=2)+"\n")
    write_csv(args.output / "session_scores.csv",["session","arm","replicate","balanced_accuracy",*[f"recall_{f}hz" for f in FREQ]],raw)
    write_csv(args.output / "predictions.csv",["session","trial","orientation","true_hz","arm","replicate","prediction_hz"],decisions)
    predictions_file = args.output / "predictions.csv"
    (args.output / "predictions.csv.gz").write_bytes(gzip.compress(predictions_file.read_bytes(), mtime=0))
    predictions_file.unlink()
    print(json.dumps({k:result[k] for k in ["included_mice","training_trials","test_trials","paired_contrasts"]}))


if __name__ == "__main__":
    main()
