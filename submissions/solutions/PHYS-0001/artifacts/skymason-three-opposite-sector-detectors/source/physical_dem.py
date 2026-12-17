"""Construct a CSS-sector detector error model using a calibrated Clifford circuit.

The physical shots always come from the original circuit. In a second, all-Z
circuit, record the flips of the requested Pauli component of every final data
wire as additional detectors. Calibration removes ideal stabilizer randomness.
For X memory, conjugate the CNOT network by a global Hadamard first.
"""
from dataclasses import dataclass
from collections import defaultdict
import math

import numpy as np
import stim
from scipy.sparse import csc_matrix

from family import check_matrices
from flag_memory import build, echelon, from_sparse, reduce_row


def detector_coordinates(flag, regular, checks, rounds, basis):
    temporal=[regular[:checks]]
    offset=int(basis=="Z")
    for t in range(1,rounds):
        start=(1+2*(t-1)+offset)*checks
        temporal.append(regular[start:start+checks])
    temporal.append(regular[-checks:])
    spreading_side=int(basis=="X")
    flags=flag.reshape(rounds,2,2,checks)[:,spreading_side].reshape(-1)
    order=np.concatenate([*temporal, flags])
    if len(set(order))!=len(order): raise ValueError("Repeated detector index")
    return order


def calibrate(physical, order, n, basis):
    relevant=set(map(int,order))
    translate={int(v):i for i,v in enumerate(order)}
    stored=[]
    output=stim.Circuit()
    index=0
    for op in physical:
        name=op.name
        if name=="DETECTOR":
            if index in relevant:
                output.append(op)
                stored.append(translate[index])
            index+=1
            continue
        if name=="OBSERVABLE_INCLUDE": continue
        targets=op.targets_copy()
        args=op.gate_args_copy()
        if name in ("R","RX"): output.append("R",targets)
        elif name in ("M","MX"): output.append("M",targets,args)
        elif name in ("Z_ERROR","X_ERROR"):
            if name==("Z_ERROR" if basis=="X" else "X_ERROR"):
                output.append("X_ERROR",targets,args)
        elif name=="CX" and basis=="X":
            control_first=[None]*len(targets)
            control_first[::2],control_first[1::2]=targets[1::2],targets[::2]
            output.append("CX",control_first)
        elif name in ("CX","TICK","DEPOLARIZE1","DEPOLARIZE2"):
            output.append(op)
        else:
            raise ValueError("unmodeled circuit operation "+name)
    if len(stored)!=len(order): raise ValueError("Missing projected detector")
    for q in range(n): output.append("DETECTOR",[stim.target_rec(q-n)])
    return output,stored


def odd_probability(values):
    return -math.expm1(sum(math.log1p(-2*p) for p in values))/2


def physical_signatures(circuit, order, n, basis):
    cal, remap=calibrate(circuit,order,n,basis)
    dem=cal.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False)
    if dem.num_detectors != len(order)+n: raise ValueError("incorrect calibration dimension")
    count=len(order)
    by_signature=defaultdict(list)
    for instruction in dem.flattened():
        if instruction.type=="detector": continue
        if instruction.type!="error": raise ValueError("unexpected detector-model instruction")
        detectors=[]; data=[]
        for item in instruction.targets_copy():
            if not item.is_relative_detector_id(): raise ValueError("unexpected detector-model target")
            i=item.val
            if i<count: detectors.append(remap[i])
            else: data.append(i-count)
        by_signature[(tuple(sorted(detectors)),tuple(sorted(data)))].append(instruction.args_copy()[0])
    return {s:odd_probability(prob) for s,prob in by_signature.items()}


def sparse_columns(columns, height):
    starts=[0]; coords=[]
    for column in columns:
        coords.extend(column)
        starts.append(len(coords))
    return csc_matrix((np.ones(len(coords),dtype=np.uint8),np.asarray(coords,dtype=np.int32),
                       np.asarray(starts,dtype=np.int32)),shape=(height,len(starts)-1),dtype=np.uint8).tocsr()


def to_mask(sites):
    return sum(1<<int(q) for q in sites)


@dataclass
class Model:
    n:int
    checks:int
    rows:dict
    geometry:dict
    circuit:stim.Circuit
    order:np.ndarray
    signatures:dict
    H:object
    F:object
    priors:np.ndarray
    stabilizers:dict
    silent_terms:int
    merged_terms:int


def build_model(period,basis,p,rounds=4):
    n,hx,hz=check_matrices(period)
    checks=len(hx)
    rows,geometry=from_sparse(n,hx,hz)
    circuit,flags,regular=build(rows,geometry,[],basis,2,p,rounds=rounds)
    order=detector_coordinates(flags,regular,checks,rounds,basis)
    signatures=physical_signatures(circuit,order,n,basis)
    opposite="X" if basis=="Z" else "Z"
    stabilizers=echelon(rows[opposite])
    equiv={}
    silent=0
    for (det,data),prob in sorted(signatures.items()):
        w=to_mask(data)
        if not det:
            if reduce_row(w,stabilizers): raise ValueError("silent single fault is a nontrivial data class")
            silent+=1
            continue
        group=equiv.setdefault(det,[])
        for other,mask,probs in group:
            if not reduce_row(w^mask,stabilizers):
                probs.append(prob)
                break
        else:
            group.append((data,w,[prob]))
    columns=[(d,sites,odd_probability(ps)) for d,group in equiv.items() for sites,w,ps in group]
    h=sparse_columns((row[0] for row in columns),len(order))
    f=sparse_columns((row[1] for row in columns),n)
    prior=np.array([row[2] for row in columns])
    return Model(n,checks,rows,geometry,circuit,order,signatures,h,f,prior,stabilizers,silent,len(signatures)-silent-len(columns))
