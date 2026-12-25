"""Prepare opaque word lists, fit sign profiles without gold, and score frozen rankings."""
import argparse
import csv
import hashlib
import io
import json
import subprocess
import random
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

ROOT = Path(__file__).parent
FILES = {
    'linear_b': ('linear_b-greek.cog','0e8099cd9f02c36fc14599d9bc12836489816c0b1d17f471e723b98c978b10fa'),
    'ugaritic': ('uga-heb.no_spe.cog','b4ef9c91a245cb1ff1583c56a3c243fb3db8078da12fb9b895982dffebe4fa7e'),
}


def digest(value):
    return hashlib.sha256(value.encode()).digest()


def corpus(path,script,salt):
    filename,sha = FILES[script]
    raw=(path/filename).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==sha
    rows=csv.reader(io.StringIO(raw.decode()),delimiter='\t')
    next(rows)
    gold=defaultdict(set)
    targets=set()
    parent={}
    def find(source):
        root=parent.setdefault(source,source)
        while parent[root]!=root:
            root=parent[root]
        parent[source]=root
        return root
    owner={}
    for src,tgt in rows:
        forms=set(src.split('|'))-{'_'}
        matches=set(tgt.split('|'))-{'_'}
        targets.update(matches)
        for s in forms:
            a=find(s)
            gold[s].update(matches)
            for t in matches:
                b=find(owner.setdefault(t,s))
                parent[max(a,b)]=min(a,b)
                a=min(a,b)
    def selected(s,seed):
        return int.from_bytes(digest(f'{script}:{seed}:{find(s)}')[:8],'big')%5==0
    queries=sorted(s for s in gold if selected(s,salt) and
                   (salt!='fresh' or not any(selected(s,old) for old in ('primary','sensitivity'))))
    fit=sorted(set(gold)-set(queries))
    assert not (set().union(*(gold[s] for s in fit)) & set().union(*(gold[s] for s in queries)))
    targets=sorted(targets,key=lambda t:digest('target:'+script+':'+t))
    def encode(forms,role):
        symbols=sorted(set(''.join(forms)),key=lambda c:digest(role+script+c))
        codec={c:i for i,c in enumerate(symbols)}
        return [[codec[c] for c in w] for w in forms],len(symbols)
    source,ns=encode(fit+queries,'source')
    target,nt=encode(targets,'target')
    idx={t:i for i,t in enumerate(targets)}
    labels=[{idx[t] for t in gold[s]} for s in queries]
    return source[:len(fit)],source[len(fit):],target,ns,nt,labels


def features(words,size):
    count=np.zeros(size)
    table=np.zeros((size,5))
    for w in words:
        length=len(w)
        repeated=Counter(w)
        for i,x in enumerate(w):
            count[x]+=1
            table[x]+=(i==0,i==length-1,i/max(1,length-1),np.log(length),repeated[x]>1)
    prior=table.sum(axis=0)/count.sum()
    feat=np.column_stack((np.log1p(count),(table+5*prior)/(count[:,None]+5)))
    seen=count>0
    return np.clip((feat-feat[seen].mean(axis=0))/np.maximum(.01,feat[seen].std(axis=0)),-3,3)


def patterns(words):
    out=[]
    for w in words:
        seen={}
        out.append([seen.setdefault(s,len(seen)) for s in w])
    return out


def rank(exe,cost,queries,targets):
    lines=[f'{len(cost)} {len(cost[0])} {len(queries)} {len(targets)}']
    lines+=[' '.join(map(str,row)) for row in cost]
    lines+=[' '.join(map(str,[len(w)]+w)) for words in (queries,targets) for w in words]
    result=subprocess.check_output([str(exe)],input='\n'.join(lines)+'\n',text=True)
    rankings=[[int(x) for x in line.split()] for line in result.splitlines()]
    assert len(rankings)==len(queries) and all(len(set(r))==5 for r in rankings)
    return rankings


def null_control(queries,rankings,gold):
    groups=defaultdict(list)
    for i,(q,g) in enumerate(zip(queries,gold)):
        if g:
            groups[len(q)].append(i)
    rng=random.Random(6472026)
    actual=sum(bool(g.intersection(r[:1])) for g,r in zip(gold,rankings))
    hits=[]
    for _ in range(500):
        count=0
        for ids in groups.values():
            perm=ids.copy()
            rng.shuffle(perm)
            count+=sum(rankings[i][0] in gold[j] for i,j in zip(ids,perm))
        hits.append(count)
    return dict(draws=len(hits),observed=actual,mean=sum(hits)/len(hits),
                maximum=max(hits),at_least_observed=sum(x>=actual for x in hits))


def run(exe,path,script,salt,second=False,output=None):
    fit,q,t,ns,nt,gold=corpus(path,script,salt)
    fs,ft=features(fit,ns),features(t,nt)
    distance=np.mean((fs[:,None,:]-ft[None,:,:])**2,axis=2)
    costs=2*distance/(1+distance)
    if second and np.mean([len(w) for w in t])>1.6*np.mean([len(w) for w in fit]):
        from syllables import alignment,segment
        segmented,nseg=segment(t,nt)
        learned=rank(exe,alignment(fit,segmented,ns,nseg,features),q,segmented)
    else:
        learned=rank(exe,costs,q,t)
    qp,tp=patterns(q),patterns(t)
    size=max(max(w) for w in qp+tp)+1
    baseline=rank(exe,1-np.eye(size),qp,tp)
    summary=dict(script=script,salt=salt,fit=len(fit),queries=len(q),targets=len(t),
                 labeled=sum(bool(g) for g in gold))
    for k in (1,5):
        counts=Counter()
        for g,ours,other in zip(gold,learned,baseline):
            if g:
                h1=bool(g.intersection(ours[:k]))
                h2=bool(g.intersection(other[:k]))
                counts['learned']+=h1
                counts['baseline']+=h2
                counts['wins']+=h1 and not h2
                counts['losses']+=h2 and not h1
        summary[f'top{k}']=counts
    summary['ranks_sha256']=hashlib.sha256(json.dumps([learned,baseline],separators=(',',':')).encode()).hexdigest()
    if output is not None:
        output.mkdir(parents=True,exist_ok=True)
        data=json.dumps([learned,baseline],separators=(',',':'))
        (output/f'{script}-{salt}.json').write_text(data+'\n')
    if second and salt=='fresh':
        summary['length_matched_null']=null_control(q,learned,gold)
    return summary


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('data',type=Path)
    ap.add_argument('executable',type=Path)
    ap.add_argument('--second',action='store_true')
    ap.add_argument('--rankings',type=Path)
    args=ap.parse_args()
    for salt in (('primary','sensitivity','fresh') if args.second else ('primary','sensitivity')):
        for script in FILES:
            print(json.dumps(run(args.executable.resolve(),args.data,script,salt,args.second,args.rankings)),flush=True)
