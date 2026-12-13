#!/usr/bin/env python3
"""Replay the native static checks and four-round raw logical readout for T=5,6,10.

Usage: python3 verify_matched_sizes.py --repo /path/to/unsolved-science
Requires Python 3.10+, NumPy, SciPy, Stim and a C++20 compiler available as c++.
With --static-only, only Python, c++ and the optional upstream checkout are needed.
The fixed validation shots check scoring correctness; they do not estimate a decoder threshold.
"""
import argparse
import hashlib
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

try:
    import numpy as np
except ImportError:
    np=None

P = 11
H = 5
H_SIZE = 55
BASE = (11, 24)
A_VOLTAGE = (-1,-1)
B_VOLTAGE = (-5,-3)
POWERS = (1,3,9,5,4)
ROUNDS = 4
ORDERS = {
    0: ("D1","D2","D3","D4","D5","D6"),
    1: ("D1","F1","D2","D3","D4","D5","F1","D6"),
    2: ("D1","F1","D2","F2","D3","D4","F1","D5","F2","D6"),
}


def base_product(g,h):
    e,r = divmod(g,P)
    f,s = divmod(h,P)
    return P*((e+f) % H)+(r+POWERS[e]*s) % P

def base_inverse(g):
    e,r=divmod(g,P)
    return P*((-e) % H)+(-POWERS[-e % H]*r) % P

def check_matrices(period, *, a_voltage=None, b_voltage=None):
    """Return (n, H_X, H_Z) with each check stored as sorted qubit indices."""
    if period < 1:
        raise ValueError("period must be a positive integer")
    a_voltage=A_VOLTAGE if a_voltage is None else tuple(a_voltage)
    b_voltage=B_VOLTAGE if b_voltage is None else tuple(b_voltage)
    if len(a_voltage)!=2 or len(b_voltage)!=2:
        raise ValueError("each generator pair needs two voltages")
    group_size=H_SIZE*period
    def site(block,g,t):
        return block*group_size+g*period+t % period
    hx,hz=[],[]
    for j in range(2):
        for g in range(H_SIZE):
            for t in range(period):
                x=[site(4,g,t),site(4,base_product(g,base_inverse(BASE[j])),t-b_voltage[j])]
                z=[site(4,g,t),site(4,base_product(base_inverse(BASE[j]),g),t-a_voltage[j])]
                for i in range(2):
                    x.extend((site(2*i+j,g,t),site(2*i+j,base_product(BASE[i],g),t+a_voltage[i])))
                    z.extend((site(2*j+i,g,t),site(2*j+i,base_product(g,BASE[i]),t+b_voltage[i])))
                hx.append(sorted(x))
                hz.append(sorted(z))
    return 5*group_size,hx,hz

def weight_ten(period, sector, *, a_voltage=None, b_voltage=None):
    """Return a lifted balanced base cycle, known nontrivial by projection."""
    a_voltage=A_VOLTAGE if a_voltage is None else tuple(a_voltage)
    b_voltage=B_VOLTAGE if b_voltage is None else tuple(b_voltage)
    word="aabbaBAAAB"
    g,t=0,0
    support=[]
    for letter in word:
        j="ab".index(letter.lower())
        positive=letter.islower()
        u=BASE[j]
        if sector=="X":
            v=base_product(g,u if positive else base_inverse(u))
            s=(t+(1 if positive else -1)*b_voltage[j]) % period
            block=j
            h,w=(v,s) if positive else (g,t)
        else:
            v=base_product(base_inverse(u) if positive else u,g)
            s=(t+(-1 if positive else 1)*a_voltage[j]) % period
            block=2*j
            h,w=(g,t) if positive else (v,s)
        support.append((block*H_SIZE+h)*period+w)
        g,t=v,s
    if (g,t)!=(0,0) or len(set(support))!=10:
        raise ArithmeticError("balanced cycle did not close in ten distinct qubits")
    return sorted(support)

def emit_native(path,period,distance,*,a_voltage=None,b_voltage=None,study_name="Five-block fixed-voltage family"):
    n,x,z=check_matrices(period,a_voltage=a_voltage,b_voltage=b_voltage)
    with Path(path).open("w") as out:
        out.write('{"name":'+json.dumps(f"{study_name}, period {period}")+
                  ',"max_weight_limit":6,"claimed_distance":'+str(distance))
        for key,rows in (("H_X",x),("H_Z",z)):
            out.write(',"'+key+'":[')
            zero=bytearray(b"[" + b"0,"*(n-1)+b"0]")
            for i,row in enumerate(rows):
                bits=zero.copy()
                for q in row:bits[1+2*q]=ord("1")
                if i:out.write(",")
                out.write(bits.decode("ascii"))
            out.write("]")
        out.write("}\n")

def mask(support):
    n=0
    for q in support:n ^= 1<<q
    return n

def reduce(word,basis):
    while word and word.bit_length() in basis:
        word ^= basis[word.bit_length()]
    return word

def span(rows):
    b={}
    for row in rows:
        x=reduce(mask(row),b)
        if x:b[x.bit_length()]=x
    return b

def cert(t,checker,*,a_voltage=None,b_voltage=None):
    n,x,z=check_matrices(t,a_voltage=a_voltage,b_voltage=b_voltage)
    ranks=[span(r) for r in (x,z)]
    assert len(ranks[0])==len(ranks[1])==110*t-2
    hxs=[mask(r) for r in x]
    zcols=[0]*n
    for i,r in enumerate(z):
        for q in r:zcols[q]^=1<<i
    for r in x:
        syn=0
        for q in r:syn^=zcols[q]
        assert syn==0
    out=dict(T=t,n=n,k=n-len(ranks[0])-len(ranks[1]),rank_HX=len(ranks[0]),rank_HZ=len(ranks[1]),max_weight=max(map(len,x+z)))
    for key,op,own,b in (('X',z,x,ranks[0]),('Z',x,z,ranks[1])):
        table='\n'.join(' '.join(map(str,(len(r),*r))) for r in op+own)+'\n'
        upper=weight_ten(t,key,a_voltage=a_voltage,b_voltage=b_voltage)
        scans=[]
        for d in range(1,10):
            inp=f'{n} {len(op)} {len(own)} {d}\n'+table
            proc=subprocess.run([str(checker.resolve()),str(t)],input=inp,text=True,capture_output=True,check=True)
            nodes,*indices=map(int,proc.stdout.split())
            scans.append([d,nodes])
            if indices:
                assert len(indices)==d
                upper=indices
                break
        w=mask(upper)
        assert all((w&mask(row)).bit_count()%2==0 for row in op) and reduce(w,b)
        out[key]={'d':len(upper),'witness':upper,'searches':scans}
    out['d']=min(out['X']['d'],out['Z']['d'])
    return out

def _bits(word):
    while word:
        low=word & -word
        yield low.bit_length()-1
        word ^= low

def _as_mask(row):
    if isinstance(row,(int,np.integer)):
        return int(row)
    mask=0
    for q in row:
        mask ^= 1<<int(q)
    return mask

def _mask_rows(rows):
    if hasattr(rows,"tocsr"):
        csr=rows.tocsr(copy=True)
        csr.sum_duplicates()
        return [_as_mask(csr.indices[lo:hi][(csr.data[lo:hi].astype(np.int64)&1)!=0])
                for lo,hi in zip(csr.indptr,csr.indptr[1:])]
    return [_as_mask(row) for row in rows]

def _echelon(rows):
    pivots={}
    for row in rows:
        while row and row.bit_length()-1 in pivots:
            row ^= pivots[row.bit_length()-1]
        if row:
            pivots[row.bit_length()-1]=row
    return pivots

def _contains(word,pivots):
    while word and word.bit_length()-1 in pivots:
        word ^= pivots[word.bit_length()-1]
    return word==0

class BlockReadout:
    def __init__(self,n,syndrome_checks,stabilizers):
        self.n=n
        self._checks=_mask_rows(syndrome_checks)
        rows=_mask_rows(stabilizers)
        if any(r<0 or r>>n for r in self._checks+rows):
            raise ValueError("qubit outside code")
        self._check_pivots=_echelon(self._checks)
        self._stabilizers=_echelon(rows)
        all_qubits=(1<<n)-1
        synd_coordinates=sum(1<<q for q in self._check_pivots)
        complement=all_qubits ^ synd_coordinates
        projected=_echelon(r&complement for r in rows)
        if len(projected)!=len(self._stabilizers):
            raise ValueError("stabilizers lose rank after syndrome-column elimination")
        logical_positions=complement ^ sum(1<<q for q in projected)
        physical_to_logical={q:i for i,q in enumerate(_bits(logical_positions))}
        self.k=len(physical_to_logical)
        labels=[0]*n
        for q in range(n):
            if q in physical_to_logical:
                labels[q]=1<<physical_to_logical[q]
            elif q in projected:
                image=0
                for j in _bits(projected[q] ^ (1<<q)):
                    image ^= labels[j]
                labels[q]=image
        self._labels=labels
        self._tables=None
        self._physical_bytes=(n+7)//8
        self._logical_bytes=(self.k+7)//8

    def logical_mask(self,word):
        """Packed k-bit quotient label, including the chosen convention for open syndromes."""
        if word<0 or word>>self.n:
            raise ValueError("invalid physical mask")
        out=0
        for q in _bits(word):
            out ^= self._labels[q]
        return out

    def in_stabilizer(self,word):
        """True exactly when this physical residual is a product of stabilizers."""
        return _contains(word,self._stabilizers)

    def closed(self,word):
        return all((word&r).bit_count()%2==0 for r in self._check_pivots.values())

    def close(self,word):
        """Match the syndrome by flipping only the chosen pivot qubits."""
        for q,row in sorted(self._check_pivots.items()):
            if (row & word).bit_count()%2:
                word ^= 1<<q
        return word

    def obs_masks(self):
        """Optional complete O matrix as k Python integer rows, in Stim observable order."""
        obs=[0]*self.k
        for q,col in enumerate(self._labels):
            bit=1<<q
            for j in _bits(col):
                obs[j] |= bit
        return obs

    def obs_csr(self):
        from scipy.sparse import csr_matrix
        obs=self.obs_masks()
        indices=[]; indptr=[0]
        for row in obs:
            indices.extend(_bits(row))
            indptr.append(len(indices))
        return csr_matrix((np.ones(len(indices),dtype=np.uint8),indices,indptr),
                          shape=(self.k,self.n))

    def _byte_tables(self):
        if self._tables is None:
            tables=[]
            for b in range(self._physical_bytes):
                table=[0]*256
                for byte in range(1,256):
                    low=byte & -byte
                    q=8*b+low.bit_length()-1
                    table[byte]=table[byte^low]^(self._labels[q] if q<self.n else 0)
                tables.append(table)
            self._tables=tables
        return self._tables

    def packed_logicals(self,physical,*,already_packed=False):
        """Map shots×n raw terminal bits or predicted frames to little-endian packed k-bit rows."""
        physical=np.asarray(physical)
        if physical.ndim!=2:
            raise ValueError("expected a shot-by-physical-qubit or packed-byte array")
        if already_packed:
            if physical.shape[1]!=self._physical_bytes or physical.dtype!=np.uint8:
                raise ValueError("packed data must have ceil(n/8) uint8 columns")
            packed=physical
        else:
            if physical.shape[1]!=self.n:
                raise ValueError("wrong physical width")
            packed=np.packbits(physical,axis=1,bitorder="little")
        out=np.empty((len(packed),self._logical_bytes),dtype=np.uint8)
        tables=self._byte_tables()
        for i,row in enumerate(packed):
            value=0
            for t,byte in zip(tables,row):
                value ^= t[byte]
            out[i]=np.frombuffer(value.to_bytes(self._logical_bytes,"little"),dtype=np.uint8)
        return out

    def block_failures(self,raw_terminal,predicted_frame,*,already_packed=False):
        actual=self.packed_logicals(raw_terminal,already_packed=already_packed)
        prediction=self.packed_logicals(predicted_frame,already_packed=already_packed)
        return np.any(actual!=prediction,axis=1)

def from_sparse(n,hx,hz):
    """Build the six data matchings per sector from arbitrary five-block Cayley rows."""
    m=n//5
    if n!=5*m or len(hx)!=len(hz) or len(hx)!=2*m:
        raise ValueError("expected five equal data blocks and two check types per sector")
    jobs={"X":((4,2,0),(3,1,4)),"Z":((1,4,0),(3,2,4))}
    rows={}; layers={}
    for side,raw in (("X",hx),("Z",hz)):
        rows[side]=[];layers[side]=[[] for _ in range(6)]
        for r,sites in enumerate(raw):
            t,g=divmod(r,m)
            assert len(sites)==len(set(sites))==6 and all(0<=q<n for q in sites)
            rows[side].append(sum(1<<q for q in sites))
            ordered=[]
            for b in jobs[side][t]:
                pair={q for q in sites if q//m==b}
                anchor=b*m+g
                assert len(pair)==2 and anchor in pair
                ordered.extend((anchor,(pair-{anchor}).pop()))
            for k,q in enumerate(ordered):
                anc=n+r
                layers[side][k].append((anc,q) if side=="X" else (q,anc))
        for col in layers[side]:
            assert len(col)==2*m and len({q for pair in col for q in pair})==4*m
    return rows,layers

def positions(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def gate_layers(side,number,datalayers):
    checks=len(datalayers[0])
    n=5*(checks//2)
    out=[]
    for label in ORDERS[number]:
        index=int(label[1])-1
        if label[0]=="D":
            gates=datalayers[index]
        else:
            flags=n+(1+index)*checks
            gates=[(n+r,flags+r) if side=="X" else (flags+r,n+r) for r in range(checks)]
        assert len(gates)==checks and len({q for ab in gates for q in ab})==2*checks
        out.append((label,gates))
    return out

def build(rows,geom,observables,basis,nflags,p,*,terminal=(),local_faults=(),rounds=ROUNDS):
    checks=len(rows["X"])
    n=5*(checks//2)
    assert 2*(n//5)==checks==len(rows["Z"])
    c=stim.Circuit()
    data=list(range(n)); syndrome=list(range(n,n+checks))
    fqubits=list(range(n+checks,n+(nflags+1)*checks))
    wires=set(data+syndrome+fqubits)
    prev={};flag_det=[]; regular_det=[];det_count=0
    requested={(s,r,d):pauli for s,r,d,pauli in local_faults}
    used=[];tot=0
    def prep(q,b):
        if q:
            c.append("RX" if b=="X" else "R",q)
            if p:
                c.append("Z_ERROR" if b=="X" else "X_ERROR",q,p)
    def idle(q):
        if p and q:
            c.append("DEPOLARIZE1",q,p)
    def det(indices,sink):
        nonlocal det_count
        sink.append(det_count)
        det_count+=1
        c.append("DETECTOR",[stim.target_rec(i-tot) for i in indices])
    prep(data,basis)
    c.append("TICK")
    for round_id in range(rounds):
        for side in ("X","Z"):
            opposite="Z" if side=="X" else "X"
            prep(syndrome,side)
            prep(fqubits,opposite)
            idle(data)
            c.append("TICK")
            for label,gates in gate_layers(side,nflags,geom[side]):
                ends=[q for pair in gates for q in pair]
                c.append("CX",ends)
                if p:
                    c.append("DEPOLARIZE2",ends,p)
                if requested and round_id==rounds-1 and label[0]=="D":
                    for a,b in gates:
                        anc,d=(a,b) if side=="X" else (b,a)
                        key=(side,anc-n,d)
                        if key in requested:
                            pat=requested[key]
                            assert len(pat)==2
                            for q,pauli in zip((a,b),pat):
                                if pauli!="I":
                                    c.append(pauli,[q])
                            used.append(key)
                idle(sorted(wires-set(ends)))
                c.append("TICK")
            c.append("MX" if side=="X" else "M",syndrome,p)
            synd_indices=list(range(tot,tot+checks));tot+=checks
            if fqubits:
                c.append("M" if side=="X" else "MX",fqubits,p)
                flags=list(range(tot,tot+len(fqubits)));tot+=len(flags)
                for v in flags:
                    det([v],flag_det)
            if round_id:
                for old,new in zip(prev[side],synd_indices):
                    det([new,old],regular_det)
            elif side==basis:
                for new in synd_indices:
                    det([new],regular_det)
            prev[side]=synd_indices
            idle(data)
            c.append("TICK")
    if terminal:
        c.append("Z" if basis=="X" else "X",terminal)
    c.append("MX" if basis=="X" else "M",data,p)
    first=tot;tot+=n
    for r,row in enumerate(rows[basis]):
        det([first+q for q in positions(row)]+[prev[basis][r]],regular_det)
    for j,row in enumerate(observables):
        c.append("OBSERVABLE_INCLUDE",[stim.target_rec(q-n) for q in positions(row)],j)
    assert set(used)==set(requested) and len(used)==len(requested)
    assert tot==c.num_measurements and len(regular_det)==2*rounds*checks
    assert len(flag_det)==(2*rounds*checks*nflags) and c.num_observables==len(observables)
    return c,np.array(flag_det,dtype=np.int64),np.array(regular_det,dtype=np.int64)

def intpack(row):
    return int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little')

def run(t,basis,flag_memory,truth,shots,p=.002):
    n,x,z=check_matrices(t)
    s=BlockReadout(n,x if basis=='X' else z,z if basis=='X' else x)
    obs=s.obs_masks()
    own=[_as_mask(r) for r in (z if basis=='X' else x)]
    checks=[_as_mask(r) for r in (x if basis=='X' else z)]
    assert all(all((o&w).bit_count()%2==0 for w in own) for o in obs)
    assert len(_echelon(obs+checks))-len(_echelon(checks))==s.k==truth['k']
    nseed=640000+100*t+(basis=='X')
    rng=random.Random(nseed)
    response=[]
    testwords=[1<<i for i in rng.sample(range(n),min(n,12))]
    for i in range(32):
        stab=0
        for row in rng.sample(own,11):stab ^= row
        w=stab if i%2==0 else stab^_as_mask(truth['Z' if basis=='X' else 'X']['witness'])
        assert s.closed(w)
        assert (not s.logical_mask(w))==s.in_stabilizer(w)==(i%2==0)
        testwords.append(w);testwords.append(rng.getrandbits(n))
    for w in testwords:
        quotient=s.logical_mask(w)
        direct=sum((((w&o).bit_count()&1)<<i) for i,o in enumerate(obs))
        assert quotient==direct
        closed=s.close(w)
        assert s.closed(closed) and s.logical_mask(closed)==quotient
        assert s.in_stabilizer(closed)==(quotient==0)
        response.append(quotient)
    rows,geom=flag_memory.from_sparse(n,x,z)
    clean,_,_=flag_memory.build(rows,geom,obs,basis,2,0,rounds=4)
    noisy,_,_=flag_memory.build(rows,geom,obs,basis,2,p,rounds=4)
    raw=noisy.compile_sampler(seed=nseed).sample(shots)
    raw_ideal=clean.compile_sampler(seed=nseed+1).sample(shots)
    cv=clean.compile_m2d_converter()
    _,bits=cv.convert(measurements=raw,separate_observables=True)
    _,ideal=cv.convert(measurements=raw_ideal,separate_observables=True)
    packed=s.packed_logicals(raw[:,-n:])
    packed_ideal=s.packed_logicals(raw_ideal[:,-n:])
    assert np.array_equal(np.packbits(bits,axis=1,bitorder='little'),packed)
    assert np.array_equal(np.packbits(ideal,axis=1,bitorder='little'),packed_ideal)
    assert not np.any(packed_ideal)
    injected = raw_ideal[:2].copy()
    witness=truth['Z' if basis=='X' else 'X']['witness']
    own_row=next(iter(z if basis=='X' else x))
    injected[0,-n+np.asarray(witness)] ^= True
    injected[1,-n+np.asarray(own_row)] ^= True
    injected_det,injected_log=cv.convert(measurements=injected,separate_observables=True)
    assert not injected_det.any()
    assert injected_log[0].any() and not injected_log[1].any()
    assert intpack(injected_log[0])==s.logical_mask(_as_mask(witness))
    inject_packed=s.packed_logicals(injected[:,-n:])
    assert np.array_equal(inject_packed,np.packbits(injected_log,axis=1,bitorder='little'))
    assert not s.in_stabilizer(intpack(injected[0,-n:])) and s.in_stabilizer(intpack(injected[1,-n:]))
    # Make two syndrome-consistent physical predictions from each noisy readout.
    # This is a truth-labelled scoring control, never a scientific decoder.
    noisy_terminal=raw[:,-n:].copy()
    good=noisy_terminal.copy()
    good[:,own_row] ^= True
    bad=good.copy()
    bad[:,witness] ^= True
    assert not s.block_failures(noisy_terminal,good).any()
    assert s.block_failures(noisy_terminal,bad).all()
    assert np.array_equal(s.packed_logicals(good),np.packbits(bits,axis=1,bitorder='little'))
    assert np.all(np.any(s.packed_logicals(bad)!=np.packbits(bits,axis=1,bitorder='little'),axis=1))
    for terminal,f_good,f_bad in zip(noisy_terminal,good,bad):
        correct=intpack(terminal)^intpack(f_good)
        wrong=intpack(terminal)^intpack(f_bad)
        assert s.closed(correct) and s.closed(wrong)
        assert s.in_stabilizer(correct) and not s.in_stabilizer(wrong)
    # Simulate prediction from a random frame using both packed and conventional O.
    predictions=np.random.default_rng(nseed).integers(0,2,(shots,n),dtype=np.uint8)
    predicted=(s.obs_csr()@predictions.T).T&1
    assert np.array_equal(s.block_failures(raw[:,-n:],predictions),np.any(predicted!=bits,axis=1))
    for y,yhat in zip(raw[:,-n:],predictions):
        v=intpack(y)^intpack(yhat)
        assert s.in_stabilizer(s.close(v))==(s.logical_mask(v)==0)
    return {'T':t,'basis':basis,'n':n,'k':s.k,'shots_per_noise_condition':shots,
            'p':p,'rounds':4,'seed':nseed,'injected_logical_flipped_bits':int(injected_log[0].sum()),
            'injected_stabilizer_flipped_bits':int(injected_log[1].sum()),'injected_detector_flips':int(injected_det.sum()),
            'logical_bits_compared_at_each_noise_condition':shots*s.k,
            'syndrome_consistent_physical_frame_cases':2*shots,'physical_frame_score_mismatches':0,
            'sparse_observables_nnz':sum(o.bit_count() for o in obs),
            'raw_stim_vs_packed_mismatches':0,'ideal_nonzero_logical_shots':0,
            'noisy_shots_with_nonzero_truth':int(np.any(bits,axis=1).sum()),
            'closed_physical_residual_and_logical_block_mismatches':0,
            'packed_truth_sha256':sha256(packed.tobytes()).hexdigest()}

SUPPORT_SEARCH = r"""
// Enumerate all minimum logical candidates up to a caller-selected weight.
// Input: n, number of check rows, number of stabilizers, limit; then sparse
// rows, each prefixed by its weight. The two CSS sectors are separate calls.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>

using std::uint64_t;
using Row = std::vector<int>;
using Bits = std::vector<uint64_t>;

struct Search {
    int n, blocks, limit, maxdeg = 0, period = 1;
    std::vector<Row> rows, col;
    std::vector<Bits> basis;
    std::vector<int> odd, pos, chosen, output;
    std::vector<bool> blocked;
    std::vector<int> tags;
    int tick = 0;
    uint64_t nodes = 0;

    Search(int width, int height, int depth) : n(width), blocks((n+63)/64), limit(depth),
        rows(height), col(n), basis(n), pos(height,-1), blocked(n,false), tags(n,0) {}

    bool reduce(Bits& word, bool extend) {
        for (int j = blocks-1; j >= 0; --j) {
            while (word[j]) {
                int top = 64*j+63-std::countl_zero(word[j]);
                if (basis[top].empty()) {
                    if (extend) basis[top] = word;
                    return true;
                }
                for (int k=0; k<=j; ++k) word[k]^=basis[top][k];
            }
        }
        return false;
    }

    bool logical() {
        Bits word(blocks,0);
        for (int q: chosen) word[q/64] ^= uint64_t(1) << (q%64);
        if (!reduce(word,false)) return false;
        output=chosen;
        std::sort(output.begin(),output.end());
        return true;
    }

    void flip(int q) {
        for (int r:col[q]) {
            if (pos[r]<0) {
                pos[r]=int(odd.size());
                odd.push_back(r);
            } else {
                odd[pos[r]]=odd.back();
                pos[odd.back()]=pos[r];
                odd.pop_back();
                pos[r]=-1;
            }
        }
    }

    bool visit(int remaining) {
        ++nodes;
        if (odd.empty()) return logical();
        if (int(odd.size())>remaining*maxdeg) return false;
        // Every completion must cover each odd check. Pairwise disjoint
        // candidate sets need different qubits; a greedy packing is a bound.
        ++tick;
        if (tick==1000000000) { std::fill(tags.begin(),tags.end(),0); tick=1; }
        int cover=0, best=-1, best_count=n+1;
        for (int r:odd) {
            int count=0;
            bool separate=true;
            for (int q:rows[r]) {
                if (blocked[q]) continue;
                ++count;
                if (tags[q]==tick) separate=false;
            }
            if (count==0) return false;
            if (separate) {
                if (++cover>remaining) return false;
                for (int q:rows[r]) if (!blocked[q]) tags[q]=tick;
            }
            if (count<best_count) { best=r; best_count=count; }
        }
        // Sibling branches successively forbid previous candidates. This
        // chooses the least untested member of any completed support in the
        // selected odd row.
        std::array<int,6> siblings;
        int visited=0;
        for (int q:rows[best]) {
            if (blocked[q]) continue;
            blocked[q]=true;
            siblings[visited++]=q;
            chosen.push_back(q);
            flip(q);
            bool hit=visit(remaining-1);
            flip(q);
            chosen.pop_back();
            if (hit) return true;
        }
        for (int i=0;i<visited;++i) blocked[siblings[i]]=false;
        return false;
    }

    void run() {
        for (int q=0;q<n;++q) {
            blocked[q]=true;
            if (q % period) continue;
            chosen.push_back(q);
            flip(q);
            if (visit(limit-1)) return;
            flip(q);
            chosen.pop_back();
        }
    }
};

int main(int argc,char** argv) {
    int n,nc,ns,cap;
    if (!(std::cin>>n>>nc>>ns>>cap)) return 1;
    Search search(n,nc,cap);
    if (argc==2) search.period=std::stoi(argv[1]);
    for (int r=0;r<nc;++r) {
        int wt;
        std::cin>>wt;
        if (wt>6) return 2;
        for (int j=0;j<wt;++j) {
            int q;
            std::cin>>q;
            search.rows[r].push_back(q);
            search.col[q].push_back(r);
        }
    }
    for (const Row& c:search.col) search.maxdeg=std::max(search.maxdeg,int(c.size()));
    for (int r=0;r<ns;++r) {
        int wt;
        std::cin>>wt;
        Bits bits(search.blocks,0);
        for (int j=0;j<wt;++j) {
            int q;
            std::cin>>q;
            bits[q/64]^=uint64_t(1)<<(q%64);
        }
        search.reduce(bits,true);
    }
    search.run();
    std::cout<<search.nodes;
    for (int q:search.output) std::cout<<" "<<q;
    std::cout<<"\n";
}
"""



def replay(repo,output,emit_directory,static_only):
    global np,stim
    if not static_only:
        import numpy as np
        import stim
    results={"family":{"group":"(C11 semidirect C5) x C_T","action":3,
                       "A_base":BASE,"B_base":BASE,"A_voltage":A_VOLTAGE,"B_voltage":B_VOLTAGE},
             "periods":[],"readout_controls":[]}
    if repo is not None:
        script=repo/"tools"/"unsolved.py"
        verifier=repo/"verifiers"/"phys-0001-qldpc"/"verify.py"
        results["official_cli"]={"verifier_sha256":sha256(verifier.read_bytes()).hexdigest(),
                                 "command":"python3 tools/unsolved.py verify PHYS-0001 solution.json"}
    if not static_only:
        results["runtime"]={lib:version(lib) for lib in ("stim","numpy","scipy")}
    with TemporaryDirectory(prefix="matched-physical-codes-") as work:
        temp=Path(work)
        source=temp/"distance.cpp"; source.write_text(SUPPORT_SEARCH)
        binary=temp/"distance"
        subprocess.run(["c++","-std=c++20","-O3",str(source),"-o",str(binary)],check=True)
        circuit=SimpleNamespace(from_sparse=from_sparse,build=build)
        for t in (5,6,10):
            true=cert(t,binary)
            assert true["X"]["d"]==true["Z"]["d"]=={5:5,6:8,10:10}[t]
            entry={"period":t,"n":true["n"],"k":true["k"],"rank_HX":true["rank_HX"],
                   "rank_HZ":true["rank_HZ"],"d_X":true["X"]["d"],"d_Z":true["Z"]["d"],
                   "X_witness":true["X"]["witness"],"Z_witness":true["Z"]["witness"],
                   "X_searches":true["X"]["searches"],"Z_searches":true["Z"]["searches"]}
            if repo is not None or emit_directory is not None:
                folder=(emit_directory if emit_directory is not None else temp)/f"T{t:02d}"
                folder.mkdir(parents=True,exist_ok=True)
                data=folder/"solution.json"
                emit_native(data,t,true["d"])
                entry["payload_sha256"]=sha256(data.read_bytes()).hexdigest()
                if repo is not None:
                    result=subprocess.run([sys.executable,str(script),"verify","PHYS-0001",str(data)],
                                          text=True,capture_output=True,check=True)
                    official=json.loads(result.stdout)
                    assert official["verified"] and official["meets_spec_targets"]
                    assert official["n_physical_qubits"]==true["n"] and official["k_logical_qubits"]==true["k"]
                    assert official["rank_HX"]==true["rank_HX"] and official["rank_HZ"]==true["rank_HZ"]
                    assert official["commutation_violations"]==0 and official["max_generator_weight"]==6
                    entry["official"]=official
                    if emit_directory is not None:
                        (folder/"receipt.json").write_text(json.dumps(official,indent=2)+"\n")
            results["periods"].append(entry)
            if not static_only:
                for basis in ("X","Z"):
                    results["readout_controls"].append(run(t,basis,circuit,true,16,0.008))
    rendered=json.dumps(results,indent=2)+"\n"
    if output is None:
        sys.stdout.write(rendered)
    else:
        output.write_text(rendered)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,help="checkout containing the unmodified registered verifier")
    parser.add_argument("--output",type=Path,help="write the JSON receipt here; default is standard output")
    parser.add_argument("--emit-directory",type=Path,help="retain the generated native matrices and CLI receipts")
    parser.add_argument("--static-only",action="store_true",help="skip the raw four-round Stim controls")
    args=parser.parse_args()
    replay(args.repo.resolve() if args.repo else None,args.output,args.emit_directory,args.static_only)
