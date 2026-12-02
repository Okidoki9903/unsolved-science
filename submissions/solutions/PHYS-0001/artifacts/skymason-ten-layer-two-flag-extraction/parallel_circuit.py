"""Physical simultaneous and matched serial two-flag CSS memory circuits.

Calendar data entries give ticks for an untranslated neighbor and its translated
neighbor. Flags give the two ticks for each private flag. Both schedules use the
same native matrices, per-meter order, gate set and per-location noise model.
"""
from dataclasses import dataclass
from functools import lru_cache
import json
from pathlib import Path

import numpy as np
import stim

from family import check_matrices

CALENDAR=json.loads(Path(__file__).with_name("calendar.json").read_text())
SCHEMES=("parallel","serial","padded")


@dataclass
class Geometry:
    n:int
    c:int
    hx:list
    hz:list
    ordered:dict
    local_words:dict
    side_layers:dict


def block(label):
    return 4 if label=="V" else 2*int(label[1])+int(label[2])


@lru_cache(maxsize=12)
def geometry(period):
    n,hx,hz=check_matrices(period)
    m=n//5
    c=len(hx)
    ordered={}
    words={}
    layers={s:[[] for _ in range(10)] for s in ("X","Z")}
    for side,checks in (("X",hx),("Z",hz)):
        ordered[side]=[]
        for label in range(2):
            name=f"{side}{label}"
            ticks=[None]*10
            for family,pair in CALENDAR[name].items():
                for which,tick in enumerate(pair):
                    if ticks[tick-1] is not None: raise ValueError("meter has two gates in one layer")
                    ticks[tick-1]=(family,which)
            if any(t is None for t in ticks): raise ValueError("incomplete ten-gate meter word")
            words[name]=tuple(f if f.startswith("F") else "D" for f,_ in ticks)
            for g in range(m):
                r=label*m+g
                sites=checks[r]
                data_by_block={}
                for q in sites:
                    bid=q//m
                    anchor=bid*m+g
                    if q!=anchor: data_by_block[bid]=(anchor,q)
                if len(data_by_block)!=3 or any(a not in sites for a,_ in data_by_block.values()):
                    raise ValueError("unexpected translated neighbors")
                data_order=[]
                for i,(f,which) in enumerate(ticks):
                    if f.startswith("F"):
                        target=n+int(f[1])*c+r
                    else:
                        target=data_by_block[block(f)][which]
                        data_order.append(target)
                    a,b=(n+r,target) if side=="X" else (target,n+r)
                    layers[side][i].append((a,b))
                ordered[side].append(data_order)
        ordered[side]=np.asarray(ordered[side],dtype=np.int32)
    if not (len(hx)==len(hz)==2*m): raise ValueError("wrong number of check rows")
    return Geometry(n,c,hx,hz,ordered,words,layers)


def phase_layers(geo,scheme):
    """Return check types, ancilla base offsets, and the CNOT matchings per phase."""
    if scheme not in SCHEMES: raise ValueError("unknown schedule")
    phases=[("X",),("Z",)] if scheme=="serial" else [("X","Z")]
    for sides in phases:
        offsets={s:(3*geo.c if s=="Z" and len(sides)==2 else 0) for s in sides}
        matchings=[]
        for tick in range(10):
            pairs=[]
            for side in sides:
                offset=offsets[side]
                for a,b in geo.side_layers[side][tick]:
                    pairs.append((a+offset if a>=geo.n else a,b+offset if b>=geo.n else b))
            endpoints=[q for pair in pairs for q in pair]
            if len(set(endpoints))!=len(endpoints):
                raise ValueError("two simultaneous CNOTs share a wire")
            matchings.append((endpoints,set(endpoints)))
        yield sides,offsets,matchings


def memory(period,basis,p,rounds=4,schedule="parallel",*,observables=(),final_flip=()):
    """Return the physical Stim circuit, selected detector IDs and both sparse checks."""
    if basis not in ("X","Z") or rounds<1 or not 0<=p<.5:
        raise ValueError("invalid basis, rounds, or physical probability")
    geo=geometry(period)
    n,c=geo.n,geo.c
    data=list(range(n))
    num_wires=n+c*(3 if schedule=="serial" else 6)
    wires=list(range(num_wires))
    circuit=stim.Circuit()
    regular={}
    flags={}
    previous={}
    count=0
    def prep(w,b):
        circuit.append("RX" if b=="X" else "R",w)
        if p: circuit.append("Z_ERROR" if b=="X" else "X_ERROR",w,p)
    def idle(w):
        if p and w: circuit.append("DEPOLARIZE1",w,p)
    def read(w,b):
        nonlocal count
        circuit.append("MX" if b=="X" else "M",w,p)
        records=list(range(count,count+len(w)))
        count+=len(w)
        return records
    detector_count=0
    def detect(measurements):
        nonlocal detector_count
        circuit.append("DETECTOR",[stim.target_rec(i-count) for i in measurements])
        detector_count+=1
        return detector_count-1
    prep(data,basis)
    circuit.append("TICK")
    phase_plan=list(phase_layers(geo,schedule))
    for t in range(rounds):
        for sides,offsets,matchings in phase_plan:
            regs={}
            for side in sides:
                start=n+offsets[side]
                regs[side]=[list(range(start+j*c,start+(j+1)*c)) for j in range(3)]
                opposite="Z" if side=="X" else "X"
                prep(regs[side][0],side)
                prep(regs[side][1]+regs[side][2],opposite)
            idle(data)
            circuit.append("TICK")
            if schedule=="padded":
                idle(wires)
                circuit.append("TICK")
            for ends,active in matchings:
                circuit.append("CX",ends)
                if p:
                    circuit.append("DEPOLARIZE2",ends,p)
                    idle([q for q in wires if q not in active])
                circuit.append("TICK")
                if schedule=="padded":
                    idle(wires)
                    circuit.append("TICK")
            if schedule=="padded":
                idle(wires)
                circuit.append("TICK")
            for side in sides:
                opposite="Z" if side=="X" else "X"
                syndrome=read(regs[side][0],side)
                ff=read(regs[side][1]+regs[side][2],opposite)
                flags[t,side]=[detect([v]) for v in ff]
                if t:
                    regular[t,side]=[detect([new,old]) for new,old in zip(syndrome,previous[side])]
                elif side==basis:
                    regular[t,side]=[detect([v]) for v in syndrome]
                previous[side]=syndrome
            idle(data)
            circuit.append("TICK")
    if len(final_flip): circuit.append("Z" if basis=="X" else "X",list(final_flip))
    terminal=read(data,basis)
    checks=geo.hx if basis=="X" else geo.hz
    regular[rounds,basis]=[detect([terminal[q] for q in row]+[previous[basis][i]]) for i,row in enumerate(checks)]
    for k,word in enumerate(observables):
        m=int(word)
        support=[]
        while m:
            lo=m & -m
            support.append(stim.target_rec(lo.bit_length()-1-n))
            m^=lo
        circuit.append("OBSERVABLE_INCLUDE",support,k)
    spread="Z" if basis=="X" else "X"
    order=[i for t in range(rounds+1) for i in regular[t,basis]]
    order.extend(i for t in range(rounds) for i in flags[t,spread])
    if len(set(order))!=(3*rounds+1)*c or detector_count!=6*rounds*c:
        raise ValueError("missing detector coordinate")
    if count!=circuit.num_measurements or circuit.num_qubits!=num_wires:
        raise ValueError("inconsistent physical resource count")
    return circuit,np.asarray(order,dtype=np.int32),geo.hx,geo.hz


def resource_counts(period,scheme):
    geo=geometry(period)
    n,c=geo.n,geo.c
    phases=list(phase_layers(geo,scheme))
    cnots=sum(len(ends)//2 for _,_,layers in phases for ends,_ in layers)
    width=n+(3 if scheme=="serial" else 6)*c
    entangling=sum(len(layers) for _,_,layers in phases)
    idle_only=12 if scheme=="padded" else 0
    prep_read=2*len(phases)
    occupied_data=12*c
    return dict(n=n,checks_per_type=c,live_wires=width,cnots_per_round=cnots,cnot_layers=entangling,
                idle_only_ticks=idle_only,prep_read_ticks=prep_read,total_round_ticks=entangling+idle_only+prep_read,
                data_idles_during_cnot_layers=entangling*n-occupied_data,
                data_idles_per_round=(entangling+idle_only+prep_read)*n-occupied_data,
                all_idles_per_round=(entangling+idle_only)*width-2*cnots+prep_read*n)
