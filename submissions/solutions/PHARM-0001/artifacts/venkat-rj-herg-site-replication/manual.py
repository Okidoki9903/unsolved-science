"""External replay of the stated gate with nominal and author-corrected concentrations."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys
from openpyxl import load_workbook
from cross_site import HERE,score


def main():
    source=Path(sys.argv[1])
    assert hashlib.sha256(source.read_bytes()).hexdigest()=='2f5fa2d4bded30d84a50aaa96ea682a2a706576179a4740556f2d8217db302f6'
    workbook=load_workbook(source,data_only=True,read_only=True)
    raw=iter(workbook['hERG data'].values)
    names=next(raw)
    assert names==('Current','Drug','ExperimentID','NominalConc (uM)','CorrectedConc (uM)','Fractional inhibition','Lab')
    marketed=json.loads((HERE/'market-evidence.json').read_text())['products']
    methods={'Constant perfusion','Direct pipetting','Direct pipetting, real experiment samples'}
    groups={k:defaultdict(list) for k in ('nominal','corrected_9_to_11')}
    flow=dict(raw=0,main_reference=0,nominal_10=0,corrected_9_to_11=0)
    for channel,drug,exp,dose,corr,frac,lab in raw:
        flow['raw']+=1
        assert channel=='hERG'
        name=drug.strip().lower()
        if name not in marketed or exp not in methods or lab not in {f'Lab {i}' for i in range(1,6)}:continue
        flow['main_reference']+=1
        if dose!=10:continue
        flow['nominal_10']+=1
        group=name,10000,lab
        groups['nominal'][group].append(100*float(frac))
        if isinstance(corr,(int,float)) and 9<=corr<=11:
            flow['corrected_9_to_11']+=1
            groups['corrected_9_to_11'][group].append(100*float(frac))
    out={'flow':flow,'results':{key:score(group) for key,group in groups.items()}}
    (HERE/'manual-results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(flow)
    for key,s in out['results'].items():
        print(key,{a:b for a,b in s.items() if a!='rows'})
        print([(r['drug'],[round(v['estimate'],1) for v in r['sites'].values()]) for r in s['rows']])

if __name__=='__main__':main()
