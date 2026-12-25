"""Independent location-wise dynamic program for the full Pauli transfer of a flag gadget."""
from hashlib import sha256
import json


def count_matrix(order):
    data_weight = len([who for who in order if who.startswith("D")])
    flag_count = len({who for who in order if who.startswith("F")})
    n_states = 1 << (2*data_weight-1+flag_count)
    mask=(1<<data_weight)-1

    def vec(x=0,z=0,f=0):
        if x>>(data_weight-1)&1:
            x=x^mask
        return x|(z<<(data_weight-1))|(f<<(2*data_weight-1))

    def site(who):
        j=int(who[1:])-1
        if who.startswith("D"):
            return [vec(x=1<<j),vec(z=1<<j)]
        return [vec(f=1<<j)]

    def span(generators):
        s={0}
        for g in generators:
            s|={x^g for x in s}
        return tuple(sorted(s-{0}))

    # Every cut has an idle syndrome-X image. A post-gate joint Pauli adds
    # the independent target images. Reversing the list simply allows the
    # suffix to be accumulated without forward symplectic simulation.
    dx=ff=0
    options=[]
    for who in reversed(order):
        syndrome_x=vec(x=dx,f=ff)
        options.append(span([syndrome_x,*site(who)]))
        options.append(span([syndrome_x]))
        j=int(who[1:])-1
        if who.startswith("D"):
            dx ^= 1<<j
        else:
            ff ^= 1<<j
    options.append(span([vec(x=dx,f=ff)]))
    # Idle/preparation/readout errors on one data/flag site have these same
    # final projections at any fault time; their single-gate option sets
    # already include all products on that site.
    for who in dict.fromkeys(order):
        options.append(span(site(who)))
    # Identical nonidentity image groups represent identical single-fault
    # choices and are closed under multiplication with the identity adjoined;
    # no minimum-cost realization can need to use such a group twice.
    options=list(dict.fromkeys(group for group in options if group))

    costs=[100]*n_states
    costs[0]=0
    for choices in options:
        after=costs.copy()
        for state,prev in enumerate(costs):
            if prev==100:
                continue
            for g in choices:
                dest=state^g
                if prev+1<after[dest]:
                    after[dest]=prev+1
        costs=after
    assert 100 not in costs
    violations=0
    conditional={}
    for state in range(n_states>>flag_count):
        x=state&((1<<(data_weight-1))-1)
        z=state>>(data_weight-1)&mask
        joint=min((x|z).bit_count(),((x^mask)|z).bit_count())
        faults=costs[state]
        violations+=joint>faults
        conditional[faults]=max(joint,conditional.get(faults,0))
    return dict(distance_table_sha256=sha256(bytes(costs)).hexdigest(),
                full_pauli_violations=violations,maximum_hidden_full_weight=conditional,
                states=n_states,zero_flag_states=n_states>>flag_count)


if __name__=="__main__":
    base="D1 F1 D2 F2 D3 D4 F1 D5 F2 D6".split()
    trial=base[:4]+["F3"]+base[4:6]+["F3"]+base[6:]
    print(json.dumps([{"order":order,**count_matrix(order)} for order in (base,trial)],indent=2))
