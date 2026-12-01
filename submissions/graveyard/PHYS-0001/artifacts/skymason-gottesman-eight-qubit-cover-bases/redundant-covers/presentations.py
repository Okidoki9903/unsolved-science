"""Canonical representatives of the six-check presentations, under local Clifford/permutation equivalence."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

SEED = ("XYYXZIIZ", "ZXIZXIZZ", "XZZIIXZZ", "YIYZIZXZ", "YZXIZZIY")
LETTERS = "IXZY"


def coefficient_table(independent_rows):
    table = [0]
    for row in independent_rows:
        table += [v ^ row for v in table]
    return table


def local_checks():
    rows = [sum(LETTERS.index(s) << (2*j) for j,s in enumerate(row)) for row in SEED]
    return {i: [(word >> (2*j)) & 3 for j in range(8)]
            for i,word in enumerate(coefficient_table(rows))
            if sum(bool((word >> (2*j)) & 3) for j in range(8)) == 6}


def syndrome_lines():
    return tuple(frozenset(sum((s[j] not in ("I",p)) << i for i,s in enumerate(SEED)) for p in "XZY")
                 for j in range(8))


def rank(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)


def group():
    lines = syndrome_lines()
    lineset = set(lines)
    first = sorted(lines[0])[:2] + sorted(lines[1])[:2]
    assert rank(first) == 4
    first += [next(x for x in range(1,32) if x not in coefficient_table(first))]
    old_basis = coefficient_table(first)
    inverses = [old_basis.index(i) for i in range(32)]
    result = set()
    for u,v in permutations(lines,2):
        for aa,bb in product(permutations(u,2), permutations(v,2)):
            span = coefficient_table(aa+bb)
            for last in set(range(1,32))-set(span):
                table = span + [s ^ last for s in span]
                transform = [table[x] for x in inverses]
                if any(frozenset(transform[j] for j in w) not in lineset for w in lines):
                    continue
                # The contragredient sends one row-label to its physical image.
                dual = [sum(((r & transform[1<<i]).bit_count()%2)<<i for i in range(5)) for r in range(32)]
                result.add(tuple(dual.index(i) for i in range(32)))
    return sorted(result)


def generating_set(group):
    identity = tuple(range(32))
    generated = {identity}
    generators = []
    for element in group:
        if element in generated:
            continue
        generators.append(element)
        queue = list(generated)
        while queue:
            element = queue.pop()
            for gen in generators:
                composition = tuple(gen[j] for j in element)
                if composition not in generated:
                    generated.add(composition)
                    queue.append(composition)
    assert len(generated) == len(group)
    return generators


def census():
    labels = tuple(local_checks())
    automorphisms = group()
    generators=generating_set(automorphisms)
    unseen = set(combinations(labels,6))
    representatives = []
    for rep in combinations(labels,6):
        if rep not in unseen:
            continue
        orbit={rep}
        stack = [rep]
        while stack:
            word=stack.pop()
            for gen in generators:
                new=tuple(sorted(gen[k] for k in word))
                if new not in orbit:
                    orbit.add(new)
                    stack.append(new)
        unseen.difference_update(orbit)
        if rank(rep)==5:
            representatives.append((rep,len(orbit)))
    assert sum(n for rep,n in representatives)==299264
    return {'seed':SEED, 'group_order':len(automorphisms),
            'group_generators':generators, 'orbit_count':len(representatives),
            'spanning_count':sum(n for rep,n in representatives), 'orbits':representatives}


if __name__=='__main__':
    data=census()
    dest=Path(__file__).with_name('presentations.json')
    dest.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print({k:v for k,v in data.items() if k not in ('orbits','group_generators')},flush=True)
