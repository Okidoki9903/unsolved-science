"""Rebuild each quadratic leaf from literal directed products, then check it by a characteristic polynomial."""

from fractions import Fraction
from itertools import combinations
from math import lcm
import json
from pathlib import Path
from flint import ctx, fmpz_mat

BOX=10**6
UNIT=10**12


def require(test,message):
    if not test:
        raise ValueError(message)


def certify_leaf(data,box,target):
    weights=data['lags']
    multipliers=data['products']
    pad=data['padding']
    require(len(weights)==12 and all(type(x) is int and x>=0 for x in weights) and sum(weights)>0,'lag weights')
    require(type(pad) is int and pad>=0,'padding')
    require(all(type(i) is int and 0<=i<78 and type(v) is int and v>0 for i,v in multipliers),'multipliers')
    total=sum(weights)
    den=lcm(total,target.denominator,UNIT*BOX**2)
    def evaluate(vector):
        u,*e=vector
        e.append(-sum(e))
        signs=e+e[::-1]
        lags=[sum((u+x)*(u-y) for x,y in zip(signs,signs[d:])) for d in range(12)]
        linear=[BOX*u]
        for x,(lo,hi) in zip(e,box):
            linear.extend((BOX*x-lo*u,hi*u-BOX*x))
        products=[x*y for x,y in combinations(linear,2)]
        return ((den//total)*sum(w*a for w,a in zip(weights,lags))
                -24*(den//target.denominator)*target.numerator*u*u
                +(den//UNIT)*pad*(sum(x*x for x in e)-6*u*u)
                -(den//(UNIT*BOX**2))*sum(w*products[i] for i,w in multipliers))
    basis=[[int(i==j) for j in range(6)] for i in range(6)]
    values=[evaluate(a) for a in basis]
    gram=[[evaluate([x+y for x,y in zip(u,v)])-values[i]-values[j]
           for j,v in enumerate(basis)] for i,u in enumerate(basis)]
    coeffs=list((-fmpz_mat(gram)).charpoly())
    require(len(coeffs)==7 and all(v>0 for v in coeffs),'quadratic form is not positive definite')


def check(certificate):
    target=Fraction(certificate['target'])
    require(target==Fraction(38225883,10**8),'unexpected threshold')
    initial=[(0,BOX)]+[(-BOX,BOX)]*5
    queue=[(certificate['tree'],initial)]
    leaves=0
    while queue:
        node,bounds=queue.pop()
        if node['status']=='CERTIFIED':
            certify_leaf(node['data'],bounds,target)
            leaves+=1
            continue
        require(node['status']=='SPLIT','incomplete tree')
        i,middle=node['index'],node['step']
        require(type(i) is int and 0<=i<6 and type(middle) is int,'invalid split')
        lo,hi=bounds[i]
        require(lo<middle<hi,'split missed the parent interval')
        left,right=bounds.copy(),bounds.copy()
        left[i]=(lo,middle)
        right[i]=(middle,hi)
        queue.extend(((node['left'],left),(node['right'],right)))
    require(leaves==31 and 2*leaves-1==certificate['nodes'],'tree size mismatch')
    return leaves


if __name__=='__main__':
    ctx.threads=1
    path=Path(__file__).resolve().parent.parent/'twelve/symmetric-tight.json'
    print('Checked',check(json.loads(path.read_bytes())),'positive definite matrices and complete coverage.')
