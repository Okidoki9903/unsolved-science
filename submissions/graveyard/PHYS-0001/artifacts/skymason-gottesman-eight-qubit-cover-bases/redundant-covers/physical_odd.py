"""Check physical Pauli rank, commutation and minimum distance for surviving prime covers."""
from collections import Counter
from pathlib import Path
import json,sys
from doubles import local_checks,incidence_tree,physical,logical_parameters,LETTERS


def survivors(path):
    for line in Path(path).read_text().splitlines():
        fields=line.split()
        if fields[0]=='v':
            yield mult,labels,list(map(int,fields[1:]))
        else:
            data=list(map(int,fields))
            mult,labels=data[0],tuple(data[1:7])
            if data[-2]:
                raise ValueError("unresolved branching dimensions")


def analyze(prime,path):
    candidates=local_checks()
    classes=Counter();weights=Counter(); examples={}; seen=set(); byrep=Counter()
    for mult,labels,volt in survivors(path):
        rows=[candidates[c] for c in labels]
        idx,_=incidence_tree(rows)
        actual=physical(rows,idx,volt,prime)
        k,d,w=logical_parameters(actual,4)
        if d is None:
            k,d,w=logical_parameters(actual,5)
        if d is None:
            k,d,w=logical_parameters(actual,6)
        assert d is None or d>=4
        key=f'{k},{d}'
        classes[key]+=1
        weights[key]+=mult
        byrep[labels]+=1
        if key not in examples:
            examples[key]=dict(labels=labels,voltage=volt,n=len(actual[0]),k=k,d=d,logical=w,
                               rows=[''.join(LETTERS[i] for i in row) for row in actual])
            print('first parameters',prime,labels,k,d,flush=True)
        seen.add(labels)
    return dict(prime=prime,surviving_presentation_orbits=len(seen),representative_projective_voltages=classes,
                presentation_weighted_projective_voltages=weights,examples=list(examples.values()))


if __name__=='__main__':
    prime=int(sys.argv[1])
    result=analyze(prime,sys.argv[2])
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k!='examples'},flush=True)
