from collections import Counter
from pathlib import Path
import json,sys
from doubles import local_checks,incidence_tree,physical,LETTERS
from certificate import physical_certificate


def analyze(p,source,limit=None):
    counts=Counter();weighted=Counter(); examples={};seen=0
    for line in Path(source).read_text().splitlines():
        fields=list(map(int,line.split()))
        mult,rep,upper,v=fields[0],fields[1:7],fields[7],fields[8:]
        rows=[local_checks()[k] for k in rep];idx,_=incidence_tree(rows)
        phy=[''.join(LETTERS[a] for a in w) for w in physical(rows,idx,v,p)]
        ans=physical_certificate(phy,p)
        key=(ans['k'],str(ans.get('distance','>=7')))
        if key not in examples:
            examples[key]=dict(labels=rep,voltage=v,n=8*p,k=ans['k'],d=ans.get('distance'),certificate=ans,rows=phy)
            print(p,'first',key,rep,flush=True)
        counts[key]+=1;weighted[key]+=mult;seen+=1
        if limit is not None and seen>=limit:break
    def labels(kv):return {f'{k},{d}':val for (k,d),val in kv.items()}
    return dict(p=p,covered=seen,counts=labels(counts),weighted=labels(weighted),examples=list(examples.values()))


if __name__=='__main__':
    data=analyze(int(sys.argv[1]),sys.argv[2],int(sys.argv[4]) if len(sys.argv)>4 else None)
    Path(sys.argv[3]).write_text(json.dumps(data,indent=2)+'\n')
    print({k:v for k,v in data.items() if k!='examples'},flush=True)
