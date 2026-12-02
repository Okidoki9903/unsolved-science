"""Three opposite-sector heralds, with exact within-triple conditioning."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
import math
from pathlib import Path

from herald import (BlockReadout, Terminal, digest, echelon, fault_model, geometry, guess,
                    ldpc, memory, np, reduce_row, tables, to_mask, two_bit_law, version)


def parity_convolution(logs):
    """Exact XOR convolution of independent parity factors, for all columns at once."""
    width=logs.shape[0]
    indexes=np.arange(width)
    dist=np.zeros_like(logs)
    dist[0]=1
    if np.any(logs>2e-12):
        raise ValueError("A partition of the independent directions has negative mass")
    for mask in range(1,width):
        q=-0.5*np.expm1(np.minimum(0.0,logs[mask]))
        dist=(1-q)*dist+q*dist[indexes ^ mask]
    return dist


def joint_tables(circuit,selected,model):
    single,details=tables(circuit,selected,model,details=True)
    first,p0,p1,summary=single
    dem,order,keys,floor,hlogs,shared=details
    width=first.size
    dummy=circuit.num_detectors
    ranked=[[] for _ in range(width)]
    for (j,h),log in shared.items():
        if h != first[j]:
            score=two_bit_law(floor[j],hlogs[h],log)[2]
            ranked[j].append((-float(f"{score:.12g}"),h))
    chosen=np.full((width,3),dummy,dtype=np.int32)
    chosen[:,0]=first
    for j,remaining in enumerate(ranked):
        for i,(_,h) in enumerate(sorted(remaining)[:2],start=1):
            chosen[j,i]=h
    real=[tuple(int(h) for h in row if h!=dummy) for row in chosen]
    masks=[{h:1<<i for i,h in enumerate(row)} for row in real]
    global_logs={}
    for row in set(real):
        for length in (2,3):
            for group in combinations(sorted(row),length):
                global_logs[group]=0.
    # The high bit indicates that the direction belongs to the target fault class.
    log_groups=np.zeros((16,width))
    for op in dem.flattened():
        if op.type != "error":
            continue
        ids=[t.val for t in op.targets_copy() if t.is_relative_detector_id()]
        projected=tuple(sorted(order[h] for h in ids if h in order))
        other=sorted(h for h in ids if h not in order)
        log=math.log1p(-2*op.args_copy()[0])
        if projected:
            j=keys[projected]
            subset=sum(masks[j].get(h,0) for h in other)
            log_groups[8|subset,j]+=log
        for length in (2,3):
            for group in combinations(other,length):
                if group in global_logs:
                    global_logs[group]+=log
    # For each triple, invert intersection counts on the Boolean subset lattice.
    # Then subtract directions in the target fault class to obtain the F=0 groups.
    cache={}
    for j,row in enumerate(real):
        if row not in cache:
            intersection=np.zeros(8)
            for mask in range(1,1<<len(row)):
                group=tuple(sorted(h for i,h in enumerate(row) if (mask>>i)&1))
                intersection[mask]=hlogs[group[0]] if len(group)==1 else global_logs[group]
            exact=intersection.copy()
            for bit in (1,2,4):
                for mask in range(1,8):
                    if not mask&bit:
                        exact[mask]-=exact[mask|bit]
            cache[row]=exact
        for mask in range(1,8):
            log_groups[mask,j]=cache[row][mask]-log_groups[8|mask,j]
    dist=parity_convolution(log_groups)
    total=dist[:8]+dist[8:]
    joint=np.divide(dist[8:],total,out=np.broadcast_to(model.priors,total.shape).copy(),where=total>0)
    difference=np.max(np.abs(dist[8:].sum(axis=0)-model.priors))
    # Summing out heralds two and three must reproduce the independent two-bit method.
    neg=total[0::2].sum(axis=0)
    pos=total[1::2].sum(axis=0)
    live=first!=dummy
    one_error=max(np.max(abs(dist[8::2].sum(axis=0)/neg-p0)),
                  np.max(abs(dist[9::2].sum(axis=0)[live]/pos[live]-p1[live])))
    if difference>1e-12 or one_error>1e-10 or np.max(abs(total.sum(axis=0)-1))>2e-14:
        raise ValueError(f"The joint and marginal laws differ: {difference}, {one_error}")
    if np.any((joint<0)|(joint>1)):
        raise ValueError("Invalid conditional probability")
    summary=dict(summary,three_choice_histogram=np.bincount([len(i) for i in real],minlength=4).tolist(),
                 joint_to_native_marginal_max_error=float(difference),recovered_one_herald_max_error=float(one_error),
                 positive_mass_entries_needing_clip=int(np.count_nonzero((total>0)&((joint<1e-12)|(joint>1-1e-12)))),
                 max_conditional_prior_three=float(joint.max()),different_herald_sets=len(cache))
    return chosen,p0,p1,np.clip(joint,1e-12,1-1e-12),summary


def score(period,basis,p,seeds,shots):
    geo=geometry(period)
    circuit,selected,hx,hz=memory(period,basis,p,4,"parallel")
    checks,stabs=(hx,hz) if basis=="X" else (hz,hx)
    pivots=echelon(to_mask(s) for s in stabs)
    scorer=BlockReadout(geo.n,checks,stabs)
    model=fault_model(circuit,selected,geo.n,basis,pivots)
    terminal=Terminal(geo,checks,basis,p,4,"parallel")
    heralds,p0,p1,conditioned,summary=joint_tables(circuit,selected,model)
    column=np.arange(heralds.shape[0])
    conv=circuit.compile_m2d_converter(skip_reference_sample=True)
    params=dict(error_channel=model.priors.tolist(),max_iter=15,bp_method="minimum_sum",
                ms_scaling_factor=0.75,schedule="parallel",omp_thread_count=1,input_vector_type="syndrome")
    solvers=[ldpc.BpDecoder(model.H,**params) for _ in range(4)]
    banks=[]
    for seed in seeds:
        raw=circuit.compile_sampler(seed=seed).sample(shots)
        events,_=conv.convert(measurements=raw,separate_observables=True)
        det=events[:,selected].astype(np.uint8)
        extra=np.pad(events,((0,0),(0,1)),constant_values=False)
        final=raw[:,-geo.n:].astype(np.uint8)
        counts=[]
        for i,y in enumerate(det):
            solvers[1].update_channel_probs(np.where(extra[i,heralds[:,0]],p1,p0))
            for arm,row in ((2,i),(3,(i+1)%shots)):
                bits=extra[row,heralds[:,0]].astype(np.uint8)+2*extra[row,heralds[:,1]]+4*extra[row,heralds[:,2]]
                solvers[arm].update_channel_probs(conditioned[bits,column])
            guesses=[guess(y,s,model,terminal) for s in solvers]
            if not np.array_equal((terminal.h @ final[i])%2,terminal.total(y)):
                raise AssertionError("Observed terminal syndrome failed")
            wrong=[]
            for prediction in guesses:
                err=int.from_bytes(np.packbits(prediction^final[i],bitorder="little").tobytes(),"little")
                w=scorer.logical_mask(err).bit_count()
                if bool(w)!=bool(reduce_row(err,pivots)):
                    raise AssertionError("Full logical scoring check failed")
                wrong.append(w)
            counts.append(wrong)
        banks.append(dict(seed=seed,shots=shots,detector_sha256=digest(events),selected_sha256=digest(det),
                          terminal_sha256=digest(final),wrong_logicals=counts))
        print(period,basis,p,seed,np.count_nonzero(np.asarray(counts),axis=0).tolist(),flush=True)
    return dict(period=period,basis=basis,p=p,rounds=4,n=geo.n,k=scorer.k,model=summary,
                circuit_sha256=sha256(str(circuit).encode()).hexdigest(),banks=banks,
                columns=["marginal","one_herald","three_heralds","permuted_three_heralds"],
                versions={lib:version(lib) for lib in ("stim","ldpc","scipy","numpy")})


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("period",type=int)
    ap.add_argument("basis",choices=["X","Z"])
    ap.add_argument("p",type=float,choices=[.0015,.008])
    ap.add_argument("output",type=Path)
    ap.add_argument("--smoke",action="store_true")
    a=ap.parse_args()
    if a.smoke:
        if a.period!=1: ap.error("Smoke is reserved for period one")
        seeds,number=[109251,110293],4
    else:
        if a.period not in (5,6): ap.error("The design specifies periods five and six")
        tag=1000*a.period+100*int(a.basis=="Z")+(1 if a.p==.0015 else 2)
        seeds,number=[b+tag for b in (711000000,809000000)],160 if a.p==.0015 else 16
    report=score(a.period,a.basis,a.p,seeds,number)
    temp=a.output.with_suffix(".tmp")
    temp.write_text(json.dumps(report,indent=2)+"\n")
    temp.replace(a.output)
