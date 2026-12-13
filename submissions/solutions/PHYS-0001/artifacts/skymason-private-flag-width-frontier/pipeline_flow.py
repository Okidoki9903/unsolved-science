"""Exact logical Pauli preservation through the four-round, physically banked instruments.

Reads the same flat bundle files as pipeline_stim.py. The circuit's classical
outcomes are discarded for this check. No shots or tableau sampling are used.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys

from pipeline_stim import build, data_neighbors, physical_plan


def check_flows(circuit, masks, n, kind):
    # Each entry carries one bit for each simultaneously tracked logical Pauli.
    labels = [0] * circuit.num_qubits
    for index, support in enumerate(masks):
        while support:
            bit = support & -support
            labels[bit.bit_length()-1] |= 1 << index
            support ^= bit
    expected = labels.copy()
    operations = list(circuit)
    assert operations[1].name == 'TICK'
    end = max(k for k,op in enumerate(operations) if op.name=='TICK')
    assert operations[end+1].name in ('MX','M')
    assert [q.value for q in operations[end+1].targets_copy()] == list(range(n))
    gates = resets = reads = 0
    for op in reversed(operations[2:end+1]):
        if op.name=='TICK': continue
        qs=[q.value for q in op.targets_copy()]
        if op.name=='CX':
            for k in range(len(qs)-2,-1,-2):
                c,t=qs[k:k+2]
                if kind=='X': labels[t]^=labels[c]
                else: labels[c]^=labels[t]
            gates+=len(qs)//2
        else:
            assert op.name in ('R','RX','M','MX') and min(qs)>=n
            basis='X' if op.name.endswith('X') else 'Z'
            if basis!=kind:
                assert all(labels[q]==0 for q in qs), 'an anticommuting wire Pauli is lost'
            if op.name.startswith('R'):
                # The newly prepared state is the +1 eigenstate of its basis.
                # The adjoint sends its compatible Pauli factor to +identity.
                for q in qs: labels[q]=0
                resets+=len(qs)
            else: reads+=len(qs)
    assert labels==expected and reads==resets
    return gates,resets,reads


def check_pairing(xs,zs):
    pivots={}
    for x in xs:
        row=sum(((x&z).bit_count()%2)<<i for i,z in enumerate(zs))
        while row:
            key=row.bit_length()-1
            if key not in pivots:
                pivots[key]=row;break
            row^=pivots[key]
    assert len(pivots)==len(xs)==len(zs)
    return len(pivots)


def verify(periods,rounds,calendars,models,witnesses):
    sys.path.insert(0,str(models.resolve()))
    from block_readout import BlockReadout
    from family import check_matrices
    native=json.loads(witnesses.read_text());stats={x['period']:x for x in (native['periods'] if isinstance(native,dict) else native)}
    n,hx,hz=check_matrices(10);stat=stats[10]
    assert n==stat['n'] and n==2750
    neighbors=data_neighbors(n,hx,hz)
    x=BlockReadout(n,hx,hz);z=BlockReadout(n,hz,hx)
    xs=x.obs_masks();zs=z.obs_masks();rank=check_pairing(xs,zs)
    # In these CSS memories the X/Z readout masks are X/Z logical operators.
    xm=[sum(1<<q for q in row) for row in hx];zm=[sum(1<<q for q in row) for row in hz]
    assert all((w&h).bit_count()%2==0 for w in xs for h in zm)
    assert all((w&h).bit_count()%2==0 for w in zs for h in xm)
    rows=[]
    for pp in periods:
        spec=json.loads((calendars/f'p{pp}.json').read_text());plan=physical_plan(spec,rounds)
        assert spec['period']==pp
        # The middle extraction instrument is physically identical for either data readout basis.
        circuit,_,_=build(n,hx,neighbors,x,'X',plan,stat['Z_witness'])
        ax=check_flows(circuit,xs,n,'X');az=check_flows(circuit,zs,n,'Z')
        assert ax==az==(40*(n//5)*rounds,12*(n//5)*rounds,12*(n//5)*rounds)
        rows.append(dict(period=pp,rounds=rounds,data=n,physical_wires=circuit.num_qubits,
                         X_logical_generators_preserved_with_positive_sign=len(xs),
                         Z_logical_generators_preserved_with_positive_sign=len(zs),
                         commutation_pairing_rank=rank,conditional_feed_forward_operations=0,
                         traversed_CNOTs=ax[0],traversed_resets=ax[1],traversed_readouts=ax[2]))
        print(f'Checked {len(xs)+len(zs)} full signed physical Pauli flows at period {pp}.',flush=True)
    return rows


if __name__=='__main__':
    p=Path(__file__).resolve().parent
    ap=ArgumentParser(description=__doc__);ap.add_argument('--calendars',type=Path,default=p)
    ap.add_argument('--models',type=Path,default=p);ap.add_argument('--witnesses',type=Path,default=p/'static_native.json')
    ap.add_argument('--periods',type=int,nargs='+',default=[19,20]);ap.add_argument('--rounds',type=int,default=4)
    ap.add_argument('--output',type=Path);ar=ap.parse_args()
    if ar.rounds<3:ap.error('use at least three rounds')
    result=verify(ar.periods,ar.rounds,ar.calendars,ar.models,ar.witnesses)
    if ar.output:ar.output.write_text(json.dumps(result,indent=2)+'\n')
