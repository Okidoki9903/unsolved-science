"""Equal weight per family; report all five Monte Carlo seeds."""
import json
from pathlib import Path
from statistics import mean
from fetch import HERE

def summarize(rows):
    def family_mean(key):
        return mean(mean(key(r) for r in rows if r['family']==g) for g in sorted({r['family'] for r in rows}))
    return dict(w1=family_mean(lambda r:r['w1']),contact_mse=family_mean(lambda r:r['contact_mse']),
                mean_size_mae=family_mean(lambda r:abs(r['rg']-r['reference_rg'])),
                length_law_mae=family_mean(lambda r:abs(2.54*r['n']**.522-r['reference_rg'])))

if __name__=='__main__':
    results={}
    for seed in range(19457,19462):
        filename='prediction.json' if seed==19457 else f'repeat-{seed}.json'
        rows=json.loads((HERE/filename).read_text())
        results[seed]={name:summarize([r for r in rows if r['aware']==aware]) for aware,name in [(False,'blind'),(True,'sequence')]}
    print(json.dumps(results,indent=2))
