"""Validate the fixed calendar and summarize frozen circuit data."""
from pathlib import Path
import json
from schedule import verify

def audit():
    cal=json.loads(Path('calendar_8.json').read_text())
    checked=verify(cal["calendar"])
    assert all(checked[key]==cal[key] for key in ('depth','data_qubits','checked_overlapping_pairs','layer_cnots'))
    assert cal['depth']==8 and cal['data_qubits']==3857 and cal['checked_overlapping_pairs']==12180
    cert=[json.loads(s) for s in Path('cover_certificate.jsonl').read_text().splitlines() if s.strip()]
    assert len(cert)==4
    for row in cert:
        assert row['conditional_min_faults']==(6 if row['basis']=='X' else 7)
        assert row['max_reduced']==3 and row['sig_count']==96425
    records=json.loads(Path('cover-banks.json').read_text())
    results={}
    keys=set();seeds=set()
    for r in records:
        p=round(r['p']*1e6); d=r['depth']; b=r['basis']
        assert (p,d,b) not in keys and r['seed'] not in seeds
        keys.add((p,d,b)); seeds.add(r['seed'])
        assert d in (8,10) and b in ('X','Z') and p in (1500,2500,3000,4000,8000)
        assert r['period']==203 and r['n']==3857 and r['k']==609 and r['bank']==0 and r['shots']==80
        assert r['seed']==929340000+(p-1500)*10000+100000*d+20300+int(b=='Z')
        weights=r['weight_records']
        assert len(weights)==80 and all(len(w)==2 and all(0<=x<=609 for x in w) for w in weights)
        assert [sum(w[i]>0 for w in weights) for i in (0,1)]==r['fails']
        assert all(abs(sum(w[i] for w in weights)/80-r['mean_wrong'][i])<1e-12 for i in (0,1))
        key=(p,d)
        x=results.setdefault(key,{"shots":0,"marginal_failures":0,"conditioned_failures":0,"conditioned_wrong_bits":0})
        x["shots"]+=80;x["marginal_failures"]+=r["fails"][0];x["conditioned_failures"]+=r["fails"][1];x["conditioned_wrong_bits"]+=sum(w[1] for w in weights)
    assert keys=={(p,d,b) for p in (1500,2500,3000,4000,8000) for d in (8,10) for b in ('X','Z')}
    return {"physical_qubits":3857,"schedule_entangling_layers":8,"conditional_fault_distance_X_memory_minimum":6,"conditional_fault_distance_Z_memory_minimum":7,"cells":[dict(noise=p/1e6,depth=d,**x) for (p,d),x in sorted(results.items())]}
if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
