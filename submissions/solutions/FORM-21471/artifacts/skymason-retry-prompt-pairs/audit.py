"""Re-score archived completions offline and verify each reported denominator."""
import json
from pathlib import Path

from intent import BASE, NAME, REV, RULE, SEEDS, score

archive = json.loads((Path(__file__).parent / "results.json").read_text())
assert archive["model"] == NAME and archive["revision"] == REV
assert archive["seeds"] == SEEDS
assert archive["prompts"] == {"baseline": BASE.format(rule=""), "explicit": BASE.format(rule=RULE)}
assert len(archive["trials"]) == 2 * len(SEEDS)

for arm in archive["prompts"]:
    trials = [trial for trial in archive["trials"] if trial["arm"] == arm]
    assert sorted(trial["seed"] for trial in trials) == sorted(SEEDS)
    scores = []
    for trial in trials:
        observed = score(trial["text"])
        if observed["parsed"]:
            # Python represents each stored row as a tuple. The archive uses JSON arrays.
            observed["retryRows"] = [list(row) for row in observed["retryRows"]]
        assert observed == trial["score"], (arm, trial["seed"], observed, trial["score"])
        scores.append(observed)
    measured = {
        "sampled": len(scores),
        "parsed": sum(s["parsed"] for s in scores),
        "ordinaryPass": sum(s.get("ordinary", False) for s in scores),
        "ordinaryPassDuplicate": sum(s.get("ordinary", False) and s.get("duplicateA", False) for s in scores),
        "retryCorrect": sum(s.get("retryCorrect", False) for s in scores),
    }
    assert measured == archive["totals"][arm], (arm, measured, archive["totals"][arm])

print("All 24 completions and both denominators reproduced")
