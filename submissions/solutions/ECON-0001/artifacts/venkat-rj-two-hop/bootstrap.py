"""Fresh trials of a cluster-bootstrap interval for the inverse two-hop estimator."""
import json
import numpy as np
from scipy.stats import t
from sim import make_tables, N, CLUSTERS, DRAWS, X


def trial(name,p,seed,control=None,group=None,clusters=CLUSTERS,replicates=599):
    rng=np.random.default_rng(seed)
    bootstrap_rng=np.random.default_rng(seed+100)
    bundles=[make_tables(k,p) for k in range(2)]
    one,two,_,weighted,_,ep=map(np.array,zip(*bundles))
    measurements=[]
    crit=t.ppf(.975,clusters-1)
    members=np.ones(N,dtype=bool) if group is None else X==group
    truth=4.9 if group is None else 4.9+.8*group
    for start in range(0,DRAWS,32):
        shape=(min(32,DRAWS-start),clusters)
        kind=rng.integers(2,size=shape)
        z=rng.integers(2,size=shape+(N,))
        sampled=rng.random(shape+(9,))<ep[kind]
        masks=sampled@(1<<np.arange(9))
        def mul(mat,v): return (mat@v[...,None])[...,0]
        f=mul(one[kind],z)
        y=1+.5*X+(1.5+.8*X)*z+1.8*f+1.2*mul(two[kind],z)+.4*z*f+rng.normal(0,.5,size=z.shape)
        if control is None:
            residual, addback = y-2.5, 0.
        else:
            b0,bx,bt,btx=control
            residual=y-(b0+bx*X+bt*z+btx*X*z)
            addback=bt+btx*X[members].mean()
        contribution=2*residual*mul(weighted[kind,masks],2*z-1)
        local=addback+contribution[...,members].mean(axis=-1)
        estimate=local.mean(axis=1)
        se=local.std(axis=1,ddof=1)/np.sqrt(clusters)
        centered = local-estimate[:,None]
        # Common random bootstrap indices within a batch; new indices for every batch.
        weights=bootstrap_rng.multinomial(clusters,np.full(clusters,1/clusters),size=replicates).T.astype(float)
        means=centered@weights/clusters
        variances=(centered**2@weights/clusters-means**2)/(clusters-1)
        if (variances<=0).any():raise ArithmeticError("degenerate resample")
        lo,hi=np.quantile(means/np.sqrt(variances),[.025,.975],axis=1)
        error=estimate-truth
        measurements.append(np.stack((error,error**2,abs(error)<=crit*se,2*crit*se,
                                      (lo*se<=error)&(error<=hi*se),(hi-lo)*se),axis=1))
    bias,mse,c_student,w_student,c_boot,w_boot=np.concatenate(measurements).mean(axis=0)
    return dict(regime=name,seed=seed,draws=DRAWS,bootstrap_samples=replicates,clusters=clusters,group=group,target=truth,bias=bias,rmse=np.sqrt(mse),
                student_coverage=c_student,student_width=w_student,bootstrap_coverage=c_boot,bootstrap_width=w_boot)


if __name__=="__main__":
    for j,(name,p) in enumerate([('complete',1),('75pct',.75),('50pct',.5),('unequal',None)]):
        print(json.dumps(trial(name,p,790130+j)),flush=True)
