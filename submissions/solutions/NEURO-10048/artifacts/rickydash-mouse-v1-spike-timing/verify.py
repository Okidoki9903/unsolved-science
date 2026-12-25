"""Independently rescore every held-out prediction and check the spike-timing features."""
from collections import defaultdict
import csv
import gzip
import json
import math
from pathlib import Path
import sys

import numpy as np
from analyze import consistency, FREQ, UNITS


def check(extraction, results):
    saved = json.loads((results/"results.json").read_text())
    decisions = defaultdict(lambda:defaultdict(list))
    file = results/"predictions.csv.gz"
    with gzip.open(file,"rt",newline="") as f:
        for row in csv.DictReader(f):
            key = (row["session"],row["arm"],row["replicate"])
            decisions[key][int(row["true_hz"])].append((int(row["trial"]),int(row["prediction_hz"])))
    aggregate = defaultdict(lambda:defaultdict(list))
    nfit = 0
    with (results/"session_scores.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            key = (row["session"],row["arm"],row["replicate"])
            true = decisions.pop(key)
            recalls = []
            trial_ids = []
            for hz in saved["frequencies_hz"]:
                predictions = true[hz]
                trial_ids.extend(t for t,_ in predictions)
                rec = sum(v==hz for _,v in predictions)/len(predictions)
                assert abs(rec-float(row[f"recall_{hz}hz"])) < 1e-12
                recalls.append(rec)
            assert len(trial_ids)==len(set(trial_ids))
            score = sum(recalls)/len(recalls)
            assert abs(score-float(row["balanced_accuracy"])) < 1e-12
            aggregate[row["arm"]][row["session"]].append(score)
            nfit += 1
    assert not decisions
    for arm,per_mouse in aggregate.items():
        values = [sum(v)/len(v) for v in per_mouse.values()]
        assert len(values)==saved["included_mice"]
        assert abs(sum(values)/len(values)-saved["arms"][arm]["mean"])<1e-12

    # Direct cosine over unordered spike pairs, calculated separately from complex resultants.
    sid = next(x["session"] for x in json.loads((results/"cohort.json").read_text()) if x["status"]=="included")
    with np.load(extraction/f"{sid}.npz") as data:
        events,times=data["events"],data["times"]
        ntrials=len(data["trial_ids"])
    counts=np.bincount(events,minlength=UNITS*ntrials)
    computed=consistency(times,events,counts,ntrials)
    rotated=consistency((times+0.471253)%1.0,events,counts,ntrials)
    assert np.max(np.abs(rotated-computed))<1e-11
    checked=0
    for pos in np.linspace(0,len(counts)-1,160,dtype=int):
        spikes=times[events==pos]
        for j,hz in enumerate(FREQ):
            total=math.fsum(math.cos(2*math.pi*int(hz)*(u-v)) for i,u in enumerate(spikes) for v in spikes[:i])
            direct=total/math.comb(len(spikes),2) if len(spikes)>1 else 0.
            trial,unit=divmod(int(pos),UNITS)
            assert abs(direct-computed[trial,j*UNITS+unit])<1e-11
            checked+=1
    print(f"Verified {nfit} fitted decoders, {sum(len(a) for a in aggregate.values())} mouse-arm means, {checked} direct pairwise timing features and circular-phase invariance.")


if __name__=="__main__":
    check(Path(sys.argv[1]),Path(sys.argv[2]))
