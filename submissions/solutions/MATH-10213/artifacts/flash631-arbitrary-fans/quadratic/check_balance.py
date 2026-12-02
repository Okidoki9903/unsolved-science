"""Exhaustive checks on ordered small cacti, using integer weights throughout."""
from itertools import product
import json


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def colorings(parents):
    adjusted=[]
    for choices in product((0,1),repeat=len(parents)):
        colors=[0]
        for p,swap in zip(parents,choices):
            available=[k for k in range(3) if k!=colors[p]]
            colors.extend(available[::(-1 if swap else 1)])
        adjusted.append(colors)
    return adjusted


def audit(configs, weights):
    w=sum(weights)
    if not w:
        return 0
    p=max(weights)
    best=w+1
    for colors in configs:
        total=[0,0,0]
        for k,v in zip(colors,weights):
            total[k]+=v
        if max(total)<best:
            best=max(total)
            picked=(colors,total)
    need(2*best<=w+p,'minimum maximum class bound')
    colors,total=picked
    roots=[i for i,v in enumerate(weights) if v==p]
    for root in roots:
        high=max(total[k] for k in range(3) if k!=colors[root])
        need(4*high>=w-p and 2*(w-high)>=w-p,'fixed largest fan')
    return len(roots)


def main():
    histories=tests=roots=0
    for e in range(1,5):
        for parents in product(*(range(2*i+1) for i in range(e))):
            configs=colorings(parents)
            histories+=1
            for weights in product(range(3 if e<=2 else 2),repeat=2*e+1):
                if any(weights):
                    roots+=audit(configs,weights)
                    tests+=1
    sharp=0
    for t in range(1,5):
        # r,u,v, followed by t pairs at u and t pairs at v.
        config=colorings([0]+[1]*t+[2]*t)
        for w in (2,3,7):
            for colors in config:
                total=[0,0,0]
                for k,v in zip(colors,[w,0,0]+[1]*(4*t)):
                    total[k]+=v
                need(total==[w+2*t,t,t],'sharp rooted example')
                sharp+=1
    return dict(orderedParentHistories=histories,nonzeroWeightAssignments=tests,
                designatedLargestVertices=roots,sharpExampleColorings=sharp)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
