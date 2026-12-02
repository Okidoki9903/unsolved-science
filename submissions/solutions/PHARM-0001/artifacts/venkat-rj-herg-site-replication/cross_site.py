"""Audit measured human hERG block, preserving the published drug, dose and site."""
import argparse
import csv
import hashlib
import io
from itertools import combinations
from collections import Counter,defaultdict
import json
import math
from pathlib import Path
from statistics import mean,median
from zipfile import ZipFile

HERE=Path(__file__).parent
PIN='931beb426374e1ffaf4f483ad050905b1cd4b23c'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def product_evidence(names,archive):
    with ZipFile(archive) as z:
        raw=z.read('products.txt')
    rows=list(csv.DictReader(io.StringIO(raw.decode('latin1')),delimiter='~'))
    evidence={}
    for name in names:
        matched=[]
        for row in rows:
            if row['Type'] not in {'RX','OTC'}:
                continue
            ingredients=[s.strip().lower().split() for s in row['Ingredient'].split(';')]
            if any(words and words[0]==name for words in ingredients):
                matched.append(row)
        if matched:
            selected=min(matched,key=lambda r:(r['Type'],r['Appl_No'],r['Product_No']))
            evidence[name]={k:selected[k] for k in ('Ingredient','Trade_Name','Appl_Type','Appl_No','Product_No','Type')}
    return dict(products_sha256=sha(raw),archive_sha256=sha(Path(archive).read_bytes()),products=evidence)


def load(cipa,market):
    target_file=cipa/'BHM/Input/bhm_run_data/bhm_run_data.dat'
    names={r.split()[1] for r in target_file.read_text().splitlines() if r.startswith('drug ')}
    files=sorted(cipa.glob('BHM/Input/phase*_four_concentrations/herg/*.csv'))
    assert len(files)==22 and len(names)==28
    manifest={str(target_file.relative_to(cipa)):sha(target_file.read_bytes())}
    flow=Counter()
    groups=defaultdict(list)
    for f in files:
        raw=f.read_bytes()
        manifest[str(f.relative_to(cipa))]=sha(raw)
        site=f.name.split('_')[0]
        for row in csv.DictReader(io.StringIO(raw.decode('utf-8-sig'))):
            flow['raw']+=1
            assert row['units']=='nM' and row['channel']=='hERG'
            drug=row['drug']
            if drug not in names:continue
            flow['canonical']+=1
            if drug not in market:continue
            flow['market_listed']+=1
            dose=float(row['conc'])
            value=float(row['block'])
            assert dose>0 and math.isfinite(dose)
            if not math.isfinite(value):continue
            flow['finite']+=1
            groups[drug,dose,site].append(value)
    return groups,dict(flow),manifest


def score(groups,minrep=3,fn=mean,concentration=None):
    buckets=defaultdict(dict)
    for (drug,dose,site),v in groups.items():
        if len(v)>=minrep and (concentration is None or dose==concentration):
            buckets[drug,dose][site]=dict(n=len(v),estimate=fn(v),pass_gate=fn(v)<20)
    rows=[]
    for (drug,dose),sites in sorted(buckets.items()):
        if len(sites)<2:continue
        vals=list(sites.values())
        cd=sum(a['pass_gate']!=b['pass_gate'] for a,b in combinations(vals,2))
        pairs=math.comb(len(sites),2)
        held_out=[]
        for lab,v in sites.items():
            pred=median(w['estimate'] for other,w in sites.items() if other!=lab)
            held_out.append(dict(site=lab,predicted_mean=pred,actual=v['estimate'],correct=(pred<20)==v['pass_gate']))
        rows.append(dict(drug=drug,dose_nM=dose,sites=sites,discordant_pairs=cd,total_pairs=pairs,discordance=cd/pairs,
                         correct_held_out=sum(o['correct'] for o in held_out),held_out=held_out))
    bydrug=defaultdict(list)
    for r in rows:bydrug[r['drug']].append(r['discordance'])
    return dict(drugs=len(bydrug),matched_conditions=len(rows),mixed_conditions=sum(r['discordant_pairs']>0 for r in rows),
                site_conditions=sum(len(r['sites']) for r in rows),readouts=sum(st['n'] for r in rows for st in r['sites'].values()),
                discordant_pairs=sum(r['discordant_pairs'] for r in rows),total_pairs=sum(r['total_pairs'] for r in rows),
                drug_balanced_discordance=mean(mean(v) for v in bydrug.values()) if bydrug else None,
                correct_held_out=sum(r['correct_held_out'] for r in rows),rows=rows)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('cipa',type=Path)
    ap.add_argument('--orange-book',type=Path)
    args=ap.parse_args()
    lock=json.loads((HERE/'source-lock.json').read_text())
    evidence=HERE/'market-evidence.json'
    if args.orange_book:
        names={r.split()[1] for r in (args.cipa/'BHM/Input/bhm_run_data/bhm_run_data.dat').read_text().splitlines() if r.startswith('drug ')}
        market=product_evidence(names,args.orange_book)
        if market['products_sha256'] != lock['orange_book']:
            raise ValueError('Orange Book products.txt differs from the frozen analysis.')
        evidence.write_text(json.dumps(market,indent=2,sort_keys=True)+'\n')
    market=json.loads(evidence.read_text())['products']
    groups,flow,manifest=load(args.cipa,market)
    if manifest != lock['raw']:
        raise ValueError('Source hash mismatch in the FDA CiPA archive.')
    analyses={k:score(groups,n,fn,conc) for k,n,fn,conc in (
        ('primary',3,mean,10000),('median',3,median,10000),('four_readouts',4,mean,10000),('all_measured_doses',3,mean,None))}
    summary=dict(revision=PIN,manifest=manifest,flow=flow,marketed_ingredients=len(market),
                 results={k:{a:b for a,b in v.items() if a!='rows'} for k,v in analyses.items()})
    (HERE/'results.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    for kind,analysis in analyses.items():
        with (HERE/(kind+'.jsonl')).open('w') as f:
            for r in analysis['rows']:
                f.write(json.dumps(r,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k!='manifest'},indent=2))


if __name__=='__main__':main()
