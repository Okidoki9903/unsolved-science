"""Independent truth-table and native-decoder regression controls."""
from itertools import product
import json
import math
from pathlib import Path

from herald import two_bit_law
from decoder import score_cell


def truth_table():
    factors = [(1, .004), (1, .017), (2, .03), (3, .019), (3, .057), (0, .1)]
    totals = [0.0]*4
    for flips in product((0,1),repeat=len(factors)):
        outcome, mass = 0, 1.0
        for (out,prob),flip in zip(factors,flips):
            if flip:
                outcome ^= out
            mass *= prob if flip else 1-prob
        totals[outcome] += mass
    actual = [totals[1]/(totals[0]+totals[1]),totals[3]/(totals[2]+totals[3])]
    fl = sum(math.log1p(-2*p) for mask,p in factors if mask & 1)
    hl = sum(math.log1p(-2*p) for mask,p in factors if mask & 2)
    shared = sum(math.log1p(-2*p) for mask,p in factors if mask==3)
    p0,p1,_ = two_bit_law(fl,hl,shared)
    deviation=max(abs(a-b) for a,b in zip(actual,[p0,p1]))
    assert deviation<1e-14
    return dict(elementary_combinations=2**len(factors),conditional_priors=actual,
                max_error=deviation)


def baseline_regression(report):
    result=score_cell(report["period"],report["basis"],report["p"],4,"parallel",
                      [b["seed"] for b in report["banks"]],report["banks"][0]["shots"])
    for a,b in zip(report["banks"],result["banks"]):
        assert a["selected_sha256"]==b["detector_sha256"]
        assert a["terminal_sha256"]==b["raw_terminal_sha256"]
        assert [w[0] for w in a["wrong_logicals"]]==[w[0] for w in b["wrong_bits"]]
    return dict(period=report["period"],basis=report["basis"],
                banks=len(report["banks"]),physical_blocks=sum(a["shots"] for a in report["banks"]),
                all_native_failure_counts_and_bank_hashes_matched=True)


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    s=baseline_regression(json.loads((here/"smoke.json").read_text()))
    out=dict(joint_parity_truth_table=truth_table(),baseline_regression=s)
    (here/"controls.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))
