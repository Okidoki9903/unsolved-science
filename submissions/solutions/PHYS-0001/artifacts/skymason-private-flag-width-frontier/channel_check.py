"""Compare full physical Pauli signature counts and Stim detector/logical laws across lags."""
import argparse
from collections import defaultdict
import gc
import hashlib
import json
from math import expm1, log1p
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor

import stim
from block_readout import BlockReadout
from family import check_matrices
from recycled_stim import build_memory

HERE=Path(__file__).resolve().parent
FAMILY=json.loads((HERE/'calendar_family.json').read_text())
BLOCKS=('Q00','Q01','Q10','Q11','V')
SHIFT=40
MASK=(1<<SHIFT)-1


def calendar(lag):
    offset=FAMILY['row_offsets'][str(lag)]
    return {row:{k:[t+offset[row] for t in pair] for k,pair in e.items()} for row,e in FAMILY['base_calendar'].items()}


def cut_times(cal):
    cuts=[]
    for block in BLOCKS:
        x=sorted(t for row,entries in cal.items() if row.startswith('X') for t in entries.get(block,()))
        z=sorted(t for row,entries in cal.items() if row.startswith('Z') for t in entries.get(block,()))
        assert x and z and x[-1]<z[0]
        cuts.append((tuple(x),tuple(z)))
    return cuts


def axes(mem):
    # Signals are indexed by the check, flag, group element and round; a change
    # in a physical ancilla slot or the order of destructive reads is immaterial.
    mapping={};description=[]
    for kind,groups in [('syndrome',mem.syndrome),('flag',mem.flags)]:
        for key,ids in sorted(groups.items()):
            description.append((kind,*key,len(ids)))
            for original in ids:
                assert original not in mapping
                mapping[original]=len(mapping)
    assert set(mapping)==set(range(mem.circuit.num_detectors))
    return mapping,description


def literal_interstage(ideal, p, multiplicity, *, before_all_x=False):
    plan=ideal.timeline; n=ideal.resources['data_wires'];m=n//5
    groups=defaultdict(list)
    for i,(x,z) in enumerate(cut_times(plan.calendar)):
        clock=plan.start if before_all_x else x[-1]
        groups[clock].extend(range(i*m,(i+1)*m))
    result=stim.Circuit();clock=-1;introduced=0
    for op in ideal.circuit:
        if op.name=='TICK':
            if clock>=0:
                local=plan.start+clock%len(plan.clocks)
                for _ in range(multiplicity):
                    if local in groups:
                        result.append('DEPOLARIZE1',groups[local],p);introduced+=len(groups[local])
            clock+=1
        result.append(op)
    rounds=clock//len(plan.clocks)
    assert clock==rounds*len(plan.clocks) and introduced==rounds*n*multiplicity
    return result


def measurements(circuit, remap, k):
    result=[0]*circuit.num_measurements
    have=detector=0
    for op in circuit:
        if op.name in ('M','MX'):
            have+=len(op.targets_copy());continue
        if op.name=='DETECTOR':
            mark=1<<(k+remap[detector]);detector+=1
        elif op.name=='OBSERVABLE_INCLUDE':mark=1<<int(op.gate_args_copy()[0])
        else:continue
        for target in op.targets_copy():
            assert target.is_measurement_record_target and have+target.value>=0
            result[have+target.value]^=mark
    assert have==len(result) and detector==len(remap)
    return result


def exact(circuit, mapping, k):
    records=measurements(circuit,mapping,k);at=len(records)
    px=[0]*circuit.num_qubits;pz=px.copy();counts={}
    def add(direction,kind):
        if direction:
            counts[direction]=counts.get(direction,0)+(1<<(SHIFT*kind))
    for op in reversed(list(circuit)):
        g=op.name
        if g in ('DETECTOR','OBSERVABLE_INCLUDE','TICK'):continue
        wires=[target.value for target in op.targets_copy()]
        arg=op.gate_args_copy()
        if g in ('M','MX'):
            for w in reversed(wires):
                at-=1;direction=records[at]
                if arg and arg[0]:add(direction,0)
                if g=='M':px[w]^=direction;pz[w]=0
                else:pz[w]^=direction;px[w]=0
        elif g in ('R','RX'):
            for w in wires:px[w]=pz[w]=0
        elif g in ('X_ERROR','Z_ERROR'):
            if arg[0]:
                for w in wires:add(px[w] if g=='X_ERROR' else pz[w],0)
        elif g=='CX':
            for j in range(len(wires)-2,-1,-2):
                c,t=wires[j:j+2];px[c]^=px[t];pz[t]^=pz[c]
        elif g=='DEPOLARIZE1':
            if arg[0]:
                for w in wires:
                    x,z=px[w],pz[w]
                    for d in (x,z,x^z):add(d,1)
        elif g=='DEPOLARIZE2':
            if arg[0]:
                for i in range(0,len(wires),2):
                    c,t=wires[i:i+2];x,z=px[c],pz[c];u,v=px[t],pz[t]
                    # Enumerate every nonidentity two-qubit Pauli, retaining
                    # multiplicity if distinct physical Paulis have the same image.
                    for left in (0,x,z,x^z):
                        for right in (0,u,v,u^v):add(left^right,2)
        else:raise ValueError('Unsupported physical operation '+g)
    assert at==0
    return counts


def physical_dem(circuit,mapping,k):
    dem=circuit.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False)
    assert dem.num_detectors==len(mapping) and dem.num_observables==k
    values={}
    for op in dem.flattened():
        if op.type in ('detector','logical_observable'):continue
        if op.type!='error':raise ValueError('Unexpected detector model operation '+op.type)
        d=0
        for target in op.targets_copy():
            if target.is_relative_detector_id():d^=1<<(k+mapping[target.val])
            elif target.is_logical_observable_id():d^=1<<target.val
            elif not target.is_separator():raise ValueError('Unknown detector target')
        if d:
            p=op.args_copy()[0];assert 0<=p<.5
            values[d]=values.get(d,0.)+log1p(-2*p)
    return {d:-.5*expm1(bias) for d,bias in values.items()}


def rates(counts,p):
    f=log1p(-2*p);i=log1p(-4*p/3)/2;c=log1p(-16*p/15)/8
    return {d:-.5*expm1((v&MASK)*f+((v>>SHIFT)&MASK)*i+(v>>(2*SHIFT))*c) for d,v in counts.items()}


def check_float(actual,required):
    different=len(set(actual)^set(required))
    err=max((abs(p-required.get(k,0.)) for k,p in actual.items()),default=0.)
    if different or err>1e-12:
        raise ValueError(f'Physical DEM mismatch: {different} unequal supports, max discrepancy {err}')
    return err


def digest(table,naxes):
    h=hashlib.sha256();width=(naxes+7)//8
    for key in sorted(table):
        h.update(key.to_bytes(width,'little'));h.update(table[key].to_bytes(15,'little'))
    return h.hexdigest()


def test(period,basis,rounds,probs):
    n,hx,hz=check_matrices(period);checks,stabs=(hx,hz) if basis=='X' else (hz,hx)
    scorer=BlockReadout(n,checks,stabs);obs=scorer.obs_masks();k=scorer.k
    prev=None;extra=None;desc=None;info={};numeric={str(p):{} for p in probs}
    last_cut=None
    for lag in (6,8,10):
        cal=calendar(lag);cuts=cut_times(cal)
        if last_cut:
            assert all(x==u and tuple(a+2 for a in v)==z for (u,v),(x,z) in zip(last_cut,cuts))
        last_cut=cuts
        sample=build_memory(period,basis,cal,rounds=rounds,observables=obs,p=probs[0]);mapping,description=axes(sample)
        if desc is not None:assert description==desc
        desc=description;total=k+len(mapping)
        table=exact(sample.circuit,mapping,k)
        # The largest possible count of any type is below 2^40, so the packed
        # triple uses no carries between location types during histogram addition.
        assert 15*sum(sample.resources[u] for u in ('all_physical_idle_clocks_per_round','cnots_per_round','ancilla_resets_per_round','ancilla_readouts_per_round'))*rounds+30*n < (1<<SHIFT)
        if extra is None:
            ideal=build_memory(period,basis,cal,rounds=rounds,observables=obs,p=0.)
            imap,idesc=axes(ideal);assert idesc==desc
            one=literal_interstage(ideal,probs[0],1)
            extra=exact(one,imap,k)
            assert all((v&MASK)==0 and v>>(2*SHIFT)==0 for v in extra.values())
        if prev is not None:
            required=dict(prev)
            for d,v in extra.items():required[d]=required.get(d,0)+2*v
            assert table==required,'Integer Pauli multiplicity comparison failed'
            del required
        info[str(lag)]={'physical_wires':sample.resources['physical_wires'],'detectors':len(mapping),'logical_axes':k,
                        'directions':len(table),'counts_sha256':digest(table,total)}
        for pi,p in enumerate(probs):
            trial=sample if pi==0 else build_memory(period,basis,cal,rounds=rounds,observables=obs,p=p)
            cmap,cdesc=axes(trial);assert cdesc==desc
            physical=physical_dem(trial.circuit,cmap,k)
            err=check_float(physical,rates(table,p))
            one=literal_interstage(ideal,p,1)
            ex=physical_dem(one,imap,k)
            err_extra=check_float(ex,rates(extra,p))
            item={'stim_vs_integer_max_abs_error':err,'extra_stim_vs_integer_max_abs_error':err_extra}
            if prev is not None:
                old=numeric[str(p)]['previous'];combined=dict(old)
                for d,v in ex.items():
                    a=combined.get(d,0.)
                    combined[d]=-.5*expm1(log1p(-2*a)+2*log1p(-2*v))
                item['stim_convolution_max_abs_error']=check_float(physical,combined)
            numeric[str(p)][str(lag)]=item;numeric[str(p)]['previous']=physical
            print(period,basis,rounds,lag,p,len(table),item,flush=True)
        prev=table;gc.collect()
    for entry in numeric.values():entry.pop('previous')
    return {'period':period,'basis':basis,'n':n,'rounds':rounds,'k':k,'physical_idle_locations_per_added_clock':n*rounds,
            'extra_directions':len(extra),'extra_counts_sha256':digest(extra,total),'canonical_axis_layout_sha256':hashlib.sha256(json.dumps(desc,separators=(',',':')).encode()).hexdigest(),
            'lag_results':info,'probability_diagnostics':numeric,'exact_matches':[[6,8],[8,10]]}


def negative_control(basis):
    period=1;rounds=2;p=.001
    n,x,z=check_matrices(period);checks,stabs=(x,z) if basis=='X' else (z,x)
    scorer=BlockReadout(n,checks,stabs);obs=scorer.obs_masks();k=scorer.k
    ideal=build_memory(period,basis,calendar(6),rounds=rounds,observables=obs,p=0.)
    mapping,_=axes(ideal)
    mid=literal_interstage(ideal,p,1);early=literal_interstage(ideal,p,1,before_all_x=True)
    good=exact(mid,mapping,k);bad=exact(early,mapping,k)
    different=sum(good.get(d,0)!=bad.get(d,0) for d in set(good)|set(bad))
    assert different>0
    original=build_memory(period,basis,calendar(6),rounds=rounds,observables=obs,p=p)
    circuit=original.circuit;operations=[];detectors=[]
    for op in circuit:
        if op.name=='DETECTOR':detectors.append(op)
        else:operations.append(op)
    # The builder places its annotations after the final raw measurement. Their
    # targets therefore keep their original meaning under declaration reversal.
    reversed_det=stim.Circuit()
    for op in operations:reversed_det.append(op)
    for op in reversed(detectors):reversed_det.append(op)
    correct={len(mapping)-1-old:new for old,new in mapping.items()}
    baseline=physical_dem(circuit,mapping,k);test=physical_dem(reversed_det,correct,k)
    discrepancy=check_float(test,baseline)
    wrong_order=physical_dem(reversed_det,mapping,k)
    unequal=sum(abs(wrong_order.get(d,0.)-baseline.get(d,0.))>1e-12 for d in set(wrong_order)|set(baseline))
    assert unequal>0
    return {'period':period,'rounds':rounds,'basis':basis,'p':p,'same_number_of_extra_data_locations':n*rounds,
            'before_X_instead_of_interstage_changed_integer_directions':different,'remapped_reversed_detectors_max_abs_difference':discrepancy,
            'ignoring_reversed_detector_order_changed_directions_above_1e-12':unequal}


CASES=((1,'X',2),(1,'Z',2),(6,'X',4),(6,'Z',4))
PROBABILITIES=(.001,.008)
ABS_TOL=1e-12


def actual_case(case):
    period,basis,rounds=case
    return test(period,basis,rounds,PROBABILITIES)


def calendar_hash():
    return hashlib.sha256(json.dumps(FAMILY,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def check_receipt(receipt):
    assert receipt['normalized_calendar_family_sha256']==calendar_hash()
    assert receipt['physical_probabilities']==list(PROBABILITIES) and receipt['float_absolute_tolerance']==ABS_TOL
    cases=receipt['cases'];assert [(r['period'],r['basis'],r['rounds']) for r in cases]==list(CASES)
    for r in cases:
        assert r['exact_matches']==[[6,8],[8,10]] and r['physical_idle_locations_per_added_clock']==r['n']*r['rounds']
        assert r['extra_directions']>0 and len(r['extra_counts_sha256'])==64
        for lag,counts in r['lag_results'].items():
            assert counts['logical_axes']==r['k'] and counts['detectors']==12*(r['n']//5)*r['rounds']
            assert counts['directions']>r['extra_directions'] and len(counts['counts_sha256'])==64
            assert counts['physical_wires']==(r['n']//5)*{'6':15,'8':13,'10':11}[lag]
        for p in PROBABILITIES:
            for lag in ('6','8','10'):
                values=r['probability_diagnostics'][str(p)][lag]
                assert set(values)==({'stim_vs_integer_max_abs_error','extra_stim_vs_integer_max_abs_error'}|
                    ({'stim_convolution_max_abs_error'} if lag!='6' else set()))
                assert all(0<=v<=ABS_TOL for v in values.values())
    assert [r['basis'] for r in receipt['negative_controls']]==['X','Z']
    for r in receipt['negative_controls']:
        assert r['before_X_instead_of_interstage_changed_integer_directions']>0
        assert r['ignoring_reversed_detector_order_changed_directions_above_1e-12']>0
        assert 0<=r['remapped_reversed_detectors_max_abs_difference']<=ABS_TOL


def make_receipt(cases,controls):
    return {'normalized_calendar_family_sha256':calendar_hash(),'physical_probabilities':list(PROBABILITIES),
            'float_absolute_tolerance':ABS_TOL,'integer_tolerance':0,'cases':list(cases),'negative_controls':list(controls)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--all',action='store_true',help='Recompute the four physical cases and both negative controls')
    ap.add_argument('--stored',action='store_true',help='Check the stored receipt contents without physical recomputation')
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--receipt',type=Path,default=HERE/'channel_receipt.json')
    ap.add_argument('--period',type=int);ap.add_argument('--basis',choices=list('XZ'))
    ap.add_argument('--rounds',type=int,default=2);ap.add_argument('--probabilities',type=float,nargs='+',default=list(PROBABILITIES));ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    if not __debug__:raise RuntimeError('Run without -O to retain verification assertions')
    if args.all or args.stored:
        receipt=json.loads(args.receipt.read_text());check_receipt(receipt)
        if args.all:
            if args.jobs<1:ap.error('--jobs must be positive')
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:rows=list(pool.map(actual_case,CASES))
            fresh=make_receipt(rows,[negative_control('X'),negative_control('Z')]);check_receipt(fresh)
            for a,b in zip(fresh['cases'],receipt['cases']):
                assert {k:v for k,v in a.items() if k!='probability_diagnostics'}=={k:v for k,v in b.items() if k!='probability_diagnostics'}
            for a,b in zip(fresh['negative_controls'],receipt['negative_controls']):
                assert {k:v for k,v in a.items() if k!='remapped_reversed_detectors_max_abs_difference'}=={k:v for k,v in b.items() if k!='remapped_reversed_detectors_max_abs_difference'}
            print('All integer signature histograms match their stored digests. All independent Stim comparisons pass.')
        else:print('Stored channel receipt is internally consistent for four cases, three lags and two noise levels.')
    else:
        if args.period is None or args.basis is None or args.output is None:ap.error('Use --all, --stored or provide --period, --basis and --output')
        report=test(args.period,args.basis,args.rounds,args.probabilities);args.output.write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()

