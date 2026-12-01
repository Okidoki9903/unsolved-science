"""Check the archived generations offline using the frozen evaluator."""
import json
from pathlib import Path
from intent import score, SEEDS, BASE, RULE
d=json.loads((Path(__file__).parent/"results.json").read_text())
assert d["prompts"]=={"baseline":BASE.format(rule=""),"explicit":BASE.format(rule=RULE)}
for arm in d["prompts"]:
    rows=[r for r in d["trials"] if r["arm"]==arm]
    assert sorted(r["seed"] for r in rows)==sorted(SEEDS)
    for r in rows: assert score(r["text"])==r["score"]
    a=[r["score"] for r in rows]
    assert d["totals"][arm]==dict(sampled=len(a),parsed=sum(x["parsed"] for x in a),ordinaryPass=sum(x.get("ordinary",False) for x in a),ordinaryPassDuplicate=sum(x.get("ordinary",False) and x.get("duplicateA",False) for x in a),retryCorrect=sum(x.get("retryCorrect",False) for x in a))
print("All 24 completions and both denominators reproduced")
