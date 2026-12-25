"""Finite paired decoding of a four-round private two-flag CSS memory."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from importlib.metadata import version
import json
import math
from pathlib import Path
import sys

import ldpc
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "source"))
from decoder import BlockReadout, Terminal, digest, echelon, fault_model, reduce_row, to_mask
from parallel_circuit import geometry, memory


def parity_probability(log_bias):
    return -0.5 * math.expm1(min(0.0, log_bias))


def two_bit_law(fault_log, herald_log, shared_log):
    """P(F=1|H=0), P(F=1|H=1), explained variance via three independent parities."""
    for x in (fault_log, herald_log):
        if x - shared_log > 2e-12:
            raise ValueError("Shared parity factors exceed the source marginal")
    shared = parity_probability(shared_log)
    only_fault = parity_probability(fault_log - shared_log)
    only_herald = parity_probability(herald_log - shared_log)
    h = parity_probability(herald_log)
    p11 = (1 - shared) * only_fault * only_herald + shared * (1 - only_fault) * (1 - only_herald)
    p10 = (1 - shared) * only_fault * (1 - only_herald) + shared * (1 - only_fault) * only_herald
    p0, p1 = p10 / (1 - h), p11 / h
    if abs((1-h)*p0 + h*p1 - parity_probability(fault_log)) > 5e-14:
        raise ValueError("Conditioned marginal does not sum to the fault prior")
    return p0, p1, h * (1 - h) * (p1 - p0) ** 2


def tables(circuit, selected, model, *, details=False):
    """Join the direct, mixed-basis Stim law to the validated one-sector model."""
    order = {int(h): i for i, h in enumerate(selected)}
    hc = model.H.tocsc()
    keys = {tuple(sorted(map(int, hc.indices[hc.indptr[i]:hc.indptr[i+1]]))): i for i in range(hc.shape[1])}
    if len(keys) != hc.shape[1] or () in keys:
        raise ValueError("This circuit requires ambiguous projected columns to be handled explicitly")
    joint = circuit.detector_error_model(decompose_errors=False, approximate_disjoint_errors=False)
    floor = np.zeros(hc.shape[1])
    hlogs = np.zeros(circuit.num_detectors)
    shared = defaultdict(float)
    count = 0
    for op in joint.flattened():
        if op.type == "detector":
            continue
        if op.type != "error":
            raise ValueError(f"Unexpected detector model operation {op.type}")
        ids = [target.val for target in op.targets_copy() if target.is_relative_detector_id()]
        key = tuple(sorted(order[h] for h in ids if h in order))
        extra = [h for h in ids if h not in order]
        log = math.log1p(-2 * op.args_copy()[0])
        count += 1
        if key:
            j = keys[key]
            floor[j] += log
            for h in extra:
                shared[j, h] += log
        for h in extra:
            hlogs[h] += log
    deviation = np.max(np.abs(-0.5*np.expm1(floor) - model.priors))
    if np.any(floor == 0) or deviation > 1e-12:
        raise ValueError(f"Direct Stim projection differs from the reference channel ({deviation})")
    ids = np.full(hc.shape[1], circuit.num_detectors, dtype=np.int32)
    blind = model.priors.copy()
    p0, p1, best = blind.copy(), blind.copy(), np.zeros_like(blind)
    for (j,h), log in sorted(shared.items()):
        q0,q1,score = two_bit_law(floor[j],hlogs[h],log)
        # Ties at floating-point precision choose the lowest physical detector index.
        if score > best[j]*(1+1e-12):
            ids[j],p0[j],p1[j],best[j] = h,q0,q1,score
    mask = ids != circuit.num_detectors
    if not np.all(p1[mask] >= p0[mask]) or not (np.all(p0 > 0) and np.all(p1 < 1)):
        raise ValueError("Invalid conditioned source probability")
    if not set(map(int,ids[mask])).isdisjoint(order):
        raise ValueError("A decoder input was used again as an opposite-sector herald")
    summary = dict(raw_full_detector_directions=count, marginal_columns=hc.shape[1],
                   reweighted_columns=int(mask.sum()), opposite_detector_count=circuit.num_detectors-len(order),
                   selected_heralds=len(set(map(int,ids[mask]))), max_marginal_error=float(deviation),
                   max_conditional_prior=float(p1.max()), min_conditional_prior=float(p0.min()),
                   mean_explained_variance=float(best.mean()))
    table = ids,p0,p1,summary
    if details:
        return table,(joint,order,keys,floor,hlogs,shared)
    return table


def guess(y, solver, physical, terminal):
    fault = solver.decode(y).copy() if y.any() else np.zeros(physical.H.shape[1],dtype=np.uint8)
    residual = y ^ ((physical.H @ fault) % 2)
    data = (physical.F @ fault) % 2
    if residual.any():
        data ^= terminal.predict(residual)
    if not np.array_equal((terminal.h @ data) % 2, terminal.total(y)):
        raise AssertionError("Output data correction disagrees with the measured syndrome")
    return data


def score(period, basis, p, seeds, shots):
    geo = geometry(period)
    circuit, selected, hx, hz = memory(period,basis,p,4,"parallel")
    checks, stabs = (hx,hz) if basis == "X" else (hz,hx)
    pivots = echelon(to_mask(s) for s in stabs)
    scorer = BlockReadout(geo.n,checks,stabs)
    physical = fault_model(circuit,selected,geo.n,basis,pivots)
    terminal = Terminal(geo,checks,basis,p,4,"parallel")
    ids, p0, p1, model = tables(circuit,selected,physical)
    conv = circuit.compile_m2d_converter(skip_reference_sample=True)
    args = dict(error_channel=physical.priors.tolist(),max_iter=15,bp_method="minimum_sum",
                ms_scaling_factor=0.75,schedule="parallel",omp_thread_count=1,input_vector_type="syndrome")
    solvers = [ldpc.BpDecoder(physical.H,**args) for _ in range(3)]
    banks = []
    for seed in seeds:
        raw = circuit.compile_sampler(seed=seed).sample(shots)
        events,_ = conv.convert(measurements=raw,separate_observables=True)
        y_bank = events[:,selected].astype(np.uint8)
        final_bank = raw[:,-geo.n:].astype(np.uint8)
        flags = np.pad(events,((0,0),(0,1)),constant_values=False)
        scores = []
        for i,y in enumerate(y_bank):
            # Neither the terminal data nor the logical residuals are visible here.
            for j,index in enumerate((i,(i+1)%shots), start=1):
                solvers[j].update_channel_probs(np.where(flags[index,ids],p1,p0))
            corrections = [guess(y,solver,physical,terminal) for solver in solvers]
            if not np.array_equal(terminal.total(y), (terminal.h @ final_bank[i]) % 2):
                raise AssertionError("Terminal detector telescope failed")
            wrong = []
            for predicted in corrections:
                error_word = int.from_bytes(np.packbits(predicted ^ final_bank[i],bitorder="little").tobytes(),"little")
                weight = scorer.logical_mask(error_word).bit_count()
                if bool(weight) != bool(reduce_row(error_word,pivots)):
                    raise AssertionError("Complete observable basis differs from stabilizer test")
                wrong.append(weight)
            scores.append(wrong)
        banks.append(dict(seed=seed,shots=shots,detector_sha256=digest(events),terminal_sha256=digest(final_bank),
                          selected_sha256=digest(y_bank),wrong_logicals=scores))
        print(period,basis,p,seed,np.count_nonzero(np.asarray(scores),axis=0).tolist(),flush=True)
    return dict(period=period,basis=basis,p=p,rounds=4,n=geo.n,k=scorer.k,model=model,
                circuit_sha256=sha256(str(circuit).encode()).hexdigest(),
                candidate_information="selected same-sector detectors plus one fixed complementary detector per column",
                columns=["marginal","one_herald","permuted_herald"],banks=banks,
                versions={lib:version(lib) for lib in ("stim","ldpc","numpy","scipy")})


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("period",type=int)
    ap.add_argument("basis",choices=["X","Z"])
    ap.add_argument("p",type=float,choices=[.0015,.008])
    ap.add_argument("output",type=Path)
    ap.add_argument("--smoke",action="store_true")
    a=ap.parse_args()
    if a.smoke:
        if a.period != 1: ap.error("Smoke is reserved for the small control")
        seeds,number=[109251,110293],4
    else:
        if a.period not in (5,6): ap.error("The design specifies periods 5 and 6")
        tag=1000*a.period+100*int(a.basis=="Z")+(1 if a.p==.0015 else 2)
        seeds,number=[b+tag for b in (501000000,603000000)],64 if a.p==.0015 else 16
    result=score(a.period,a.basis,a.p,seeds,number)
    temp=a.output.with_suffix(".tmp")
    temp.write_text(json.dumps(result,indent=2)+"\n")
    temp.replace(a.output)
