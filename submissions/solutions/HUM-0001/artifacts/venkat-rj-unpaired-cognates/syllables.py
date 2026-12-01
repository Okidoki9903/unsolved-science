"""Infer target nuclei from bigrams and compare conditional neighbor distributions."""
import numpy as np


def segment(words,symbols):
    edges=np.zeros((symbols,symbols))
    for w in words:
        for i,j in zip(w,w[1:]):
            if i!=j:
                edges[i,j]+=1
                edges[j,i]+=1
    # Maximize the weight of edges across the two classes by greedy local flips.
    _,vectors=np.linalg.eigh(edges)
    side=np.where(vectors[:,0]>0,1,-1)
    while True:
        gains=side*(edges@side)
        i=np.argmax(gains)
        if gains[i]<=0:
            break
        side[i]*=-1
    nuclei=side==(1 if np.sum(side==1)<np.sum(side==-1) else -1)
    tokens={}
    segmented=[]
    for w in words:
        items=[]
        for i,x in enumerate(w):
            if nuclei[x]:
                onset=w[i-1] if i>0 and not nuclei[w[i-1]] else -1
                items.append((onset,x))
        if not items:
            items=[(x,-2) for x in w]
        segmented.append([tokens.setdefault(pair,len(tokens)) for pair in items])
    return segmented,len(tokens)


def neighborhood(words,size):
    links=np.zeros((size+1,size+1))
    for w in words:
        for a,b in zip([size]+w,w+[size]):
            links[a,b]+=1
    def conditional(mat):
        rows=mat[:size]+.001
        return rows/rows.sum(axis=1,keepdims=True)
    return (conditional(links),conditional(links.T)),links[:size].sum(axis=1)+1


def alignment(source,target,ns,nt,features):
    fs,ft=features(source,ns),features(target,nt)
    raw=np.mean((fs[:,None,:]-ft[None,:,:])**2,axis=2)
    prior=raw/(1+raw)
    left,ms=neighborhood(source,ns)
    right,mt=neighborhood(target,nt)
    cost=prior.copy()
    ms=ms/ms.sum()
    mt=mt/mt.sum()
    for _ in range(25):
        kernel=np.exp(-cost/.07)
        v=np.ones(nt)
        for _ in range(35):
            u=ms/(kernel@v)
            v=mt/(kernel.T@u)
        joint=(u[:,None]*kernel)*v
        forward=np.zeros((ns+1,nt+1))
        forward[-1,-1]=1
        forward[:-1,:-1]=joint/joint.sum(axis=1,keepdims=True)
        backward=np.zeros((nt+1,ns+1))
        backward[-1,-1]=1
        backward[:-1,:-1]=joint.T/joint.T.sum(axis=1,keepdims=True)
        penalty=np.zeros_like(cost)
        for first,second in zip(left,right):
            penalty+=1-np.sqrt(first@forward)@np.sqrt(second).T
            penalty+=1-np.sqrt(first)@np.sqrt(second@backward).T
        cost=.30*prior+.70*penalty/4
    # Calibrate within each source symbol so rare-target costs do not dominate.
    best=cost.min(axis=1,keepdims=True)
    typical=np.maximum(.01,np.median(cost,axis=1,keepdims=True)-best)
    return np.minimum(1.8,.15+(cost-best)/typical)
