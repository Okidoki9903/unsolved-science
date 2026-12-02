"""Predeclared cluster-randomization study. Python 3.12, NumPy and SciPy."""
import json
import numpy as np
from scipy.stats import t

N = 8
CLUSTERS = 64
DRAWS = 10000
X = np.array([-1, 1] * 4)


def kernel(adjacency, probabilities):
    # Conditional on true edges, the product has expectation equal to
    # the indicator of no one-edge or two-edge path between i and j.
    corrected = adjacency / probabilities
    out = np.empty((N, N))
    for i in range(N):
        for j in range(N):
            if i == j:
                out[i,j] = 1
            else:
                out[i,j] = 1 - (1-corrected[i,j])*np.prod(1-corrected[i,:]*corrected[:,j])
    return out


def make_tables(kind, probability):
    edges = [(i,(i+1)%N) for i in range(N)] + [(kind,kind+4)]
    p = np.ones((N,N))
    a = np.zeros((N,N),int)
    ep = []
    for e,(i,j) in enumerate(edges):
        rate = probability if probability is not None else (0.8 if e%2==0 else 0.5)
        p[i,j] = p[j,i] = rate
        a[i,j] = a[j,i] = 1
        ep.append(rate)
    reach = (a@a>0) & (a==0)
    np.fill_diagonal(reach,False)
    one = a / a.sum(axis=1,keepdims=True)
    two = reach / reach.sum(axis=1,keepdims=True)
    oracle = kernel(a,np.ones_like(p))
    weighted, naive = [], []
    for mask in range(1<<len(edges)):
        sampled = np.zeros((N,N))
        for e,(i,j) in enumerate(edges):
            sampled[i,j] = sampled[j,i] = (mask>>e)&1
        weighted.append(kernel(sampled,p))
        naive.append(kernel(sampled,np.ones_like(p)))
    return one,two,oracle,np.array(weighted),np.array(naive),ep


def run(regime, probability, seed):
    rng=np.random.default_rng(seed)
    bundles=[make_tables(k,probability) for k in range(2)]
    one,two,oracle,weighted,naive,ep=map(np.array,zip(*bundles))
    names=['oracle','observed','cluster','inverse','combined']
    samples={name:[] for name in names}
    crit=t.ppf(.975,CLUSTERS-1)
    target=1.5+1.8+1.2+0.4
    for start in range(0,DRAWS,50):
        shape=(min(50,DRAWS-start),CLUSTERS)
        kind=rng.integers(2,size=shape)
        z=rng.integers(2,size=shape+(N,))
        sign=2*z-1
        sampled=rng.random(shape+(9,))<ep[kind]
        masks=sampled@(1<<np.arange(9))
        def left(matrix,vector): return (matrix@vector[...,None])[...,0]
        first=left(one[kind],z)
        y=(1+0.5*X+(1.5+0.8*X)*z+1.8*first+1.2*left(two[kind],z)
           +0.4*z*first+rng.normal(0,.5,size=z.shape))
        def score(neighborhood_signs):
            return np.mean(2*(y-2.5)*neighborhood_signs,axis=-1)
        all_units=score(sign.sum(axis=-1,keepdims=True))
        inverted=score(left(weighted[kind,masks],sign))
        delta=inverted-all_units
        combo=all_units.copy()
        for train,test in ((slice(0,32),slice(32,64)),(slice(32,64),slice(0,32))):
            diff=delta[:,train]
            centered=diff-diff.mean(axis=1,keepdims=True)
            denom=np.sum(centered**2,axis=1)
            numer=-np.sum(centered*all_units[:,train],axis=1)
            alpha=np.clip(np.divide(numer,denom,out=np.zeros_like(denom),where=denom>0),0,1)
            combo[:,test]+=alpha[:,None]*delta[:,test]
        scores=[score(left(oracle[kind],sign)),score(left(naive[kind,masks],sign)),
                all_units,inverted,combo]
        for name,values in zip(names,scores):
            error=values.mean(axis=1)-target
            half=crit*values.std(axis=1,ddof=1)/np.sqrt(CLUSTERS)
            samples[name].append(np.stack((error,error**2,np.abs(error)<=half,2*half),axis=1))
    result={}
    for name,batches in samples.items():
        bias,mse,coverage,width=np.concatenate(batches).mean(axis=0)
        result[name]=dict(bias=bias,rmse=np.sqrt(mse),coverage=coverage,width=width)
    return dict(regime=regime,draws=DRAWS,target=target,statistics=result)


if __name__=='__main__':
    for j,(name,p) in enumerate([('complete',1),('75pct',.75),('50pct',.5),('unequal',None)]):
        print(json.dumps(run(name,p,20261201+j)),flush=True)
