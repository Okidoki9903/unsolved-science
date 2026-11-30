"""Development harness: scores a model on the DEV origins only (never prints TEST results)."""
import json
import sys

import verify_benchmark as vb

data = vb.load(vb.SNAPSHOT)
fn = vb.load_model(sys.argv[1])
base = {n: vb.score(data, vb.run_blinded(f, data, vb.DEV_ORIGINS, vb.PUBLIC_SEED)) for n, f in vb.BASELINES.items()}
mc = vb.score(data, vb.run_blinded(fn, data, vb.DEV_ORIGINS, vb.PUBLIC_SEED))
print(json.dumps(vb.summarise(mc, base), indent=1))
