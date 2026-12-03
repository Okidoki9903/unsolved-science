"""Sequential CSS memory decoder using the complete relevant syndrome time series.

Arrays for predict: history=(5,r) chronological differences, flags=(4,2,r).
Returns a terminal uint8 data frame. The model never receives observable truth.
"""
from collections import Counter
import numpy as np
from scipy.sparse import eye,hstack
import ldpc


def _positions(word):
    while word:
        bit=word&-word
        yield bit.bit_length()-1
        word ^= bit


def _decoder(matrix,priors):
    return ldpc.BpOsdDecoder(matrix,error_channel=priors.tolist(),max_iter=30,
                 bp_method="minimum_sum",ms_scaling_factor=.75,schedule="parallel",
                 omp_thread_count=1,osd_method="OSD_0",osd_order=0)


def _parity_probability(priors,h):
    # All rows have six nonzeros. Each entry is an independent data variable
    # only in this inference model; the physical errors can be correlated.
    rows=len(h.indptr)-1
    return (1-np.prod((1-2*priors)[h.indices.reshape(rows,6)],axis=1))/2


def measurement_sensitivity(h,matching_layers,basis):
    """Exact physical marginal sensitivity of m=y_measured XOR H*data_at_phase_end.

    Data frame uses the relevant Pauli component. Each independent depolarizing
    channel with nonzero Pauli sensitivity flips an individual parity with
    probability 8p/15 (two wires) or 2p/3 (one wire).
    """
    r,n=h.shape
    width=n+3*r
    effects=[0]*width
    for j in range(r):
        for q in h.indices[h.indptr[j]:h.indptr[j+1]]:
            effects[int(q)] |= 1<<j
        effects[n+j]=1<<j
    counts=np.zeros((3,r),dtype=int)
    counts[2]=2  # syndrome preparation and syndrome readout
    def add(channel,mask):
        for j in _positions(mask):
            counts[channel,j]+=1
    for q in range(n):
        add(0,effects[q]) # data idle during ancilla measurement
    for gates in reversed(matching_layers):
        active=set()
        for c,t in gates:
            active.update((c,t))
            add(1,effects[c]|effects[t])
        for q in range(width):
            if q not in active:
                add(0,effects[q])
        for c,t in gates:
            if basis=="Z":
                effects[c]^=effects[t] # physical X component
            else:
                effects[t]^=effects[c] # physical Z component
    assert not any(effects[:n]) and not any(effects[n+r:])
    assert effects[n:n+r]==[1<<j for j in range(r)]
    return counts


class HistoryDecoder:
    """Four noisy syndrome updates plus a closing data-readout update.

    h is a CSR binary relevant-basis check matrix. match_layers contains the
    physical CNOT pairs for the matching ten-tick sector. spanning_order maps a
    check and one of its six ordered positions to the physical data index.
    """
    def __init__(self,h,match_layers,spreading_order,basis,p,degrees,sensitivity=None,lookahead=True):
        self.h=h.astype(np.uint8,copy=False).tocsr()
        self.r,self.n=h.shape
        self.basis=basis
        self.order=np.asarray(spreading_order,dtype=int)
        self.lookahead=lookahead
        assert self.order.shape==(self.r,6) and len(match_layers)==10
        assert np.all(np.diff(self.h.indptr)==6)
        self.aug=hstack((self.h,eye(self.r,format="csr",dtype=np.uint8)),format="csr",dtype=np.uint8)
        self.counts=(measurement_sensitivity(self.h,match_layers,basis) if sensitivity is None else sensitivity)
        idle,two,sp=self.counts
        self.measure_p=(1-(1-4*p/3)**idle*(1-16*p/15)**two*(1-2*p)**sp)/2
        first,last=(1,1) if basis=="X" else (2,0)
        phases=[first,2,2,2,last]
        self.data_p=[]
        degree=np.asarray(degrees)
        for t,num_phases in enumerate(phases):
            cnots=num_phases*degree/2
            idles=12*num_phases-cnots
            prep_read=1 if t in (0,4) else 0
            self.data_p.append((1-(1-16*p/15)**cnots*(1-4*p/3)**idles*(1-2*p)**prep_read)/2)
        # Given next difference y_{t+1} xor y_t, estimate current check error,
        # using the next data syndrome and next check error as independent noise.
        self.mlook=[]
        for t in range(4):
            u=_parity_probability(self.data_p[t+1],self.h)
            if t<3:
                u=u+self.measure_p-2*u*self.measure_p
            m=self.measure_p
            p0=m*u/((1-m)*(1-u)+m*u)
            p1=m*(1-u)/((1-m)*u+m*(1-u))
            self.mlook.append((p0,p1))
        self.pass_decoder=_decoder(self.aug,np.concatenate((self.data_p[0],self.measure_p)))
        self.terminal=_decoder(self.h,self.data_p[4])
        self.empty=np.zeros(self.n,dtype=np.uint8)
        self.total_decodes=0

    def flag_intervals(self,flags):
        hard=np.zeros((5,self.n),dtype=np.uint8)
        shift=int(self.basis=="X")
        for t in range(4):
            double=np.flatnonzero(flags[t,0]&flags[t,1])
            if len(double):
                np.bitwise_xor.at(hard[t+shift],self.order[double,:3].ravel(),1)
        return hard

    def predict(self,history,flags,trace=False):
        y=np.asarray(history,dtype=np.uint8);f=np.asarray(flags,dtype=bool)
        if y.shape!=(5,self.r) or f.shape!=(4,2,self.r):
            raise ValueError("expected (5,checks) differences and (4,2,checks) flags")
        hard=self.flag_intervals(f)
        # Defer flag representatives to the next difference in X memory because
        # the spreading Z checks occur after the matching X readout.
        flag_synd=(self.h@hard.T%2).T
        closed=np.bitwise_xor.reduce(y,axis=0)
        residual_differences=y^flag_synd
        observed=np.zeros(self.r,dtype=np.uint8)
        data=np.zeros(self.n,dtype=np.uint8)
        previous_data=np.zeros_like(data)
        errors=[]; corrected=[]
        for t in range(4):
            observed^=residual_differences[t]
            residual=observed^(self.h@data%2)
            if self.lookahead:
                p0,p1=self.mlook[t]
                qm=np.where(residual_differences[t+1],p1,p0)
            else:
                qm=self.measure_p
            bias=(qm>.5).astype(np.uint8)
            residual^=bias
            if residual.any():
                probabilities=np.concatenate((self.data_p[t],np.minimum(qm,1-qm)))
                self.pass_decoder.update_channel_probs(probabilities)
                word=self.pass_decoder.decode(residual).copy()
                self.total_decodes+=1
                data^=word[:self.n]
                measurement=word[self.n:]^bias
            else:
                measurement=bias
            assert np.array_equal((self.h@data%2)^measurement,observed)
            if trace:
                errors.append(measurement.copy())
                corrected.append((previous_data^data)^hard[t])
                previous_data=data.copy()
        observed^=residual_differences[-1]
        residual=observed^(self.h@data%2)
        increment=self.terminal.decode(residual).copy() if residual.any() else self.empty
        data^=increment
        physical=data^np.bitwise_xor.reduce(hard,axis=0)
        assert np.array_equal(self.h@physical%2,closed)
        if not trace:
            return physical
        corrected.append(increment^hard[-1])
        errs=np.array(errors);incs=np.array(corrected)
        check=(self.h@incs.T%2).T
        check[:4]^=errs
        check[1:]^=errs
        assert np.array_equal(y,check)
        return physical,incs,errs
