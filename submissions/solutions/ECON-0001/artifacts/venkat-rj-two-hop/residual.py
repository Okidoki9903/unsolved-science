import json
import numpy as np
from bootstrap import trial
from sim import make_tables, N, X


def train():
    rng=np.random.default_rng(46122)
    kind=rng.integers(2,size=128)
    z=rng.integers(2,size=(128,N))
    one,two,*_=map(np.array,zip(*(make_tables(k,1) for k in range(2))))
    def exposure(mat): return (mat[kind]@z[...,None])[...,0]
    f=exposure(one)
    y=1+.5*X+(1.5+.8*X)*z+1.8*f+1.2*exposure(two)+.4*z*f+rng.normal(0,.5,size=z.shape)
    features=np.stack([np.ones_like(z),np.broadcast_to(X,z.shape),z,X*z],axis=-1)
    return np.linalg.lstsq(features.reshape(-1,4),y.flatten(),rcond=None)[0]


if __name__=='__main__':
    control=train()
    for j,(name,p) in enumerate([('complete',1),('75pct',.75),('50pct',.5),('unequal',None)]):
        record=trial(name,p,671201+j,control)
        record['frozen_control']=control.tolist()
        print(json.dumps(record),flush=True)
