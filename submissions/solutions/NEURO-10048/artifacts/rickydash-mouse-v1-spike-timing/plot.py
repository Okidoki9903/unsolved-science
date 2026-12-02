from collections import defaultdict
import csv
import json
from pathlib import Path
import sys

import numpy as np
import matplotlib.pyplot as plt

root=Path(sys.argv[1])
rank=defaultdict(dict)
with (root/"results/session_scores.csv").open() as f:
    for row in csv.DictReader(f):
        if row["arm"] in {"count","count_timing"}:
            rank[row["session"]][row["arm"]]=100*float(row["balanced_accuracy"])
data=json.loads((root/"results/results.json").read_text())
fig,(left,right)=plt.subplots(1,2,figsize=(9.5,4.5),width_ratios=(1,1.08),layout="constrained")
for session, pair in sorted(rank.items()):
    a,b=pair["count"],pair["count_timing"]
    color="#208071" if b>=a else "#a45340"
    left.plot([0,1],[a,b],color=color,alpha=.49,lw=1,marker="o",ms=2.7)
left.plot([0,1],[100*data["arms"][k]["mean"] for k in ["count","count_timing"]],color="#17283d",lw=2.6,marker="o",ms=5)
left.set(xlim=(-.2,1.2),xticks=[0,1],xticklabels=["Counts","Counts + timing"],ylabel="Balanced accuracy (%)",title="One line per mouse")
arms=[("count_timing","Recorded times"),("jitter_20ms","20 ms jitter"),("jitter_100ms","100 ms jitter"),("jitter_1000ms","1,000 ms jitter"),("count","Counts only"),("shuffle_labels","Shuffled labels")]
for idx,(key,title) in enumerate(arms):
    d=data["arms"][key]; m=100*d["mean"]; lo,hi=np.array(d["paired_bootstrap_95"])*100
    right.errorbar(m,idx,xerr=[[m-lo],[hi-m]],fmt="o",color="#176f65" if idx==0 else "#40566d",capsize=3)
right.set(yticks=range(len(arms)),yticklabels=[a[1] for a in arms],xlabel="Balanced accuracy (%)",title="Means and 95% mouse intervals",xlim=(16,67))
right.invert_yaxis()
left.axhline(20,lw=1,ls="--",color="#72777b")
right.axvline(20,lw=1,ls="--",color="#72777b")
for ax in (left,right):
    ax.spines[["right","top"]].set_visible(False)
    ax.tick_params(length=2)
fig.savefig(root/"spike-timing.png",dpi=175)
