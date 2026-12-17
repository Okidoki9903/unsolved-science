"""Decode physical syndrome and flag records in one CSS memory basis."""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import hashlib
from importlib.metadata import version

import ldpc
import numpy as np
from scipy.sparse import csr_matrix

from block_readout import BlockReadout
from flag_memory import echelon, positions, reduce_row
from parallel_circuit import geometry, memory, resource_counts
from physical_dem import odd_probability, physical_signatures, sparse_columns


def to_mask(sites):
    return sum(1<<int(q) for q in sites)


def to_csr(rows,n):
    starts=[0]
    indices=[]
    for row in rows:
        indices.extend(row)
        starts.append(len(indices))
    return csr_matrix((np.ones(len(indices),dtype=np.uint8),indices,starts),shape=(len(rows),n))


@lru_cache(maxsize=20)
def local_modes(word):
    """First-order minimum-reduced-weight correction in chronological data order."""
    slots=[]
    for symbol in word:
        slots.append(sum(q<6 for q in slots) if symbol=="D" else int(symbol[1])+5)
    if len(slots)!=10 or sorted(slots)!=[0,1,2,3,4,5,6,6,7,7]:
        raise ValueError("invalid local gadget")
    mass={f:Counter() for f in (1,2,3)}
    def deposit(at,mask,weight):
        for q in slots[at:]:
            if mask & (1<<8): mask ^= 1<<q
        flags=(mask>>6)&3
        if flags:
            x=mask&63
            canon=min((x,x^63),key=lambda k:(k.bit_count(),k))
            mass[flags][canon]+=weight
    for f in (6,7):
        deposit(0,1<<f,15)
        deposit(len(slots),1<<f,15)
    for at,q in enumerate(slots,1):
        for err in (1<<q,1<<8,(1<<q)^(1<<8)):
            deposit(at,err,4)
        for f in (6,7):
            if f!=q: deposit(at,1<<f,10)
    best={}
    for flag,dist in mass.items():
        def loss(v):
            return sum(k*min((v^u).bit_count(),6-(v^u).bit_count()) for u,k in dist.items())
        best[flag]=min(range(32),key=lambda v:(loss(v),min(v.bit_count(),6-v.bit_count()),v))
    return best


@dataclass
class FaultModel:
    H:object
    F:object
    priors:np.ndarray
    raw:int
    silent:int


def fault_model(circuit,order,n,basis,stabilizers):
    signatures=physical_signatures(circuit,order,n,basis)
    by_det={}
    silent=0
    for (det,sites),p in sorted(signatures.items()):
        mask=to_mask(sites)
        if not det:
            if reduce_row(mask,stabilizers):
                raise ValueError("silent one-event data error outside stabilizer rowspace")
            silent+=1
            continue
        alternatives=by_det.setdefault(det,[])
        for other,_,ps in alternatives:
            if not reduce_row(mask^other,stabilizers):
                ps.append(p)
                break
        else:
            alternatives.append((mask,sites,[p]))
    columns=[(det,sites,odd_probability(ps)) for det,group in by_det.items() for _,sites,ps in group]
    h=sparse_columns((d for d,_,_ in columns),len(order))
    f=sparse_columns((s for _,s,_ in columns),n)
    return FaultModel(h,f,np.asarray([p for _,_,p in columns]),len(signatures),silent)


class Terminal:
    def __init__(self,geo,checks,basis,p,rounds,scheme):
        self.n=geo.n
        self.c=geo.c
        self.rounds=rounds
        self.h=to_csr(checks,geo.n)
        frame="Z" if basis=="X" else "X"
        self.order=geo.ordered[frame]
        self.modes=[local_modes(geo.local_words[frame+str(t)]) for t in range(2)]
        degree=np.array([4]*(4*(geo.n//5))+[8]*(geo.n//5))
        ticks=12 if scheme=="parallel" else 24
        # Fallback prior uses direct data exposure. The physical graph includes propagating ancilla faults.
        prior=(1-(1-2*p)**2*(1-16*p/15)**(rounds*degree)*(1-4*p/3)**(rounds*(ticks-degree)))/2
        self.solver=ldpc.BpOsdDecoder(self.h,error_channel=prior.tolist(),max_iter=30,
                bp_method="minimum_sum",ms_scaling_factor=.75,schedule="parallel",
                omp_thread_count=1,osd_method="OSD_0",osd_order=0)

    def total(self,y):
        return np.bitwise_xor.reduce(y[:(self.rounds+1)*self.c].reshape(self.rounds+1,self.c),axis=0)

    def predict(self,y):
        out=np.zeros(self.n,dtype=np.uint8)
        flags=y[(self.rounds+1)*self.c:].reshape(self.rounds,2,self.c)
        patterns=flags[:,0]+2*flags[:,1]
        m=self.c//2
        for t,modes in enumerate(self.modes):
            for flag,mask in modes.items():
                if mask:
                    active=t*m+np.flatnonzero(np.count_nonzero(patterns[:,t*m:(t+1)*m]==flag,axis=0)%2)
                    for q in positions(mask):
                        np.bitwise_xor.at(out,self.order[active,q],1)
        left=self.total(y)^((self.h@out)%2)
        if left.any(): out^=self.solver.decode(left)
        return out


def digest(bits):
    return hashlib.sha256(np.packbits(bits,axis=1,bitorder="little").tobytes()).hexdigest()


def score_cell(period,basis,p,rounds,schedule,seeds,shots,lsd_prefix=0):
    """Score all physical shots; prediction inputs contain selected detectors only."""
    if not 0<=lsd_prefix<=shots or not seeds or shots<1:
        raise ValueError("invalid fixed bank or LSD prefix")
    circuit,order,hx,hz=memory(period,basis,p,rounds,schedule)
    geo=geometry(period)
    checks,stabs=(hx,hz) if basis=="X" else (hz,hx)
    pivots=echelon(to_mask(s) for s in stabs)
    scorer=BlockReadout(geo.n,checks,stabs)
    model=fault_model(circuit,order,geo.n,basis,pivots)
    terminal=Terminal(geo,checks,basis,p,rounds,schedule)
    params=dict(error_channel=model.priors.tolist(),max_iter=15,bp_method="minimum_sum",
                ms_scaling_factor=.75,schedule="parallel",omp_thread_count=1)
    bp=ldpc.BpDecoder(model.H,**params,input_vector_type="syndrome")
    lsd=(ldpc.BpLsdDecoder(model.H,**params,lsd_method="lsd_0",lsd_order=0,bits_per_step=1)
         if lsd_prefix else None)
    converter=circuit.compile_m2d_converter(skip_reference_sample=True)
    banks=[]
    for seed in seeds:
        raw=circuit.compile_sampler(seed=int(seed)).sample(shots)
        events,_=converter.convert(measurements=raw,separate_observables=True)
        selected=events[:,order].astype(np.uint8)
        finals=raw[:,-geo.n:].astype(np.uint8)
        counts=[];fallback=[]
        for i,y in enumerate(selected):
            fault=bp.decode(y).copy() if y.any() else np.zeros(model.H.shape[1],dtype=np.uint8)
            residual=y^((model.H@fault)%2)
            predicted=(model.F@fault)%2
            fallback.append(bool(residual.any()))
            if residual.any(): predicted^=terminal.predict(residual)
            guesses=[predicted]
            if i<lsd_prefix:
                alt=lsd.decode(y).copy() if y.any() else np.zeros_like(fault)
                if not np.array_equal((model.H@alt)%2,y): raise AssertionError("LSD explanation mismatch")
                guesses.append((model.F@alt)%2)
            # The terminal data and logical basis enter only the evaluator.
            expected=terminal.total(y)
            if not np.array_equal((terminal.h@finals[i])%2,expected):
                raise AssertionError("terminal detector telescope disagrees with raw syndrome")
            one=[]
            for pred in guesses:
                if not np.array_equal((terminal.h@pred)%2,expected): raise AssertionError("unclosed prediction")
                word=int.from_bytes(np.packbits(pred^finals[i],bitorder="little").tobytes(),"little")
                errors=scorer.logical_mask(word).bit_count()
                if bool(errors)!=bool(reduce_row(word,pivots)): raise AssertionError("logical scorer mismatch")
                one.append(errors)
            counts.append(one)
        banks.append(dict(seed=int(seed),shots=shots,lsd_prefix=lsd_prefix,wrong_bits=counts,
                          fallback=fallback,detector_sha256=digest(selected),raw_terminal_sha256=digest(finals)))
    return dict(period=period,basis=basis,p=p,rounds=rounds,schedule=schedule,n=geo.n,k=scorer.k,
                fault_columns=model.H.shape[1],input_detectors=model.H.shape[0],physical_signatures=model.raw,
                silent_stabilizers=model.silent,resources=resource_counts(period,schedule),banks=banks,
                versions={v:version(v) for v in ("stim","ldpc","scipy","numpy")})
