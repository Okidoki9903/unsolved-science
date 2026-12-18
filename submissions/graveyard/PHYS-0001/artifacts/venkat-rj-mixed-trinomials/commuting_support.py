"""Exact local kernel certificates for a commuting three-term support."""

from collections import Counter
import json
from pathlib import Path


def reduce_vector(value, pivots):
    while value and value.bit_length() in pivots:
        value ^= pivots[value.bit_length()]
    return value


def kernel(columns):
    pivots, vectors = {}, []
    for i, column in enumerate(columns):
        word = 1 << i
        syndrome = column
        while syndrome and syndrome.bit_length() in pivots:
            previous, combination = pivots[syndrome.bit_length()]
            syndrome ^= previous
            word ^= combination
        if syndrome:
            pivots[syndrome.bit_length()] = syndrome, word
        else:
            vectors.append(word)
    return vectors


def words(basis):
    result = [0]
    for word in basis:
        result += [w ^ word for w in result]
    return result


def columns(a, b, c):
    # (a,0) and (b,c) generate the relation lattice.
    def index(i, j):
        wraps, j = divmod(j, c)
        return (i - wraps * b) % a + a * j
    if len({index(0, 0), index(1, 0), index(0, 1)}) != 3:
        return None
    return [(1 << index(i, j)) ^ (1 << index(i + 1, j)) ^ (1 << index(i, j + 1))
            for j in range(c) for i in range(a)]


def spectrum(checks):
    basis = kernel(checks)
    h, k = len(checks), len(basis)
    if 20*k < 3*h:
        return None
    # Greedy minimum-weight basis. Store its weights and the actual bit vectors.
    span = {}
    chosen = []
    for w in sorted(words(basis)[1:], key=lambda w: (w.bit_count(), w)):
        residual = reduce_vector(w, span)
        if residual:
            span[residual.bit_length()] = residual
            chosen.append(w)
        if len(chosen) == k:
            break
    # For target distance D only kernel dimensions not already spanned below D
    # can contribute to the one-block logical quotient.
    target_dimension = (3*h + 19)//20
    cutoff = chosen[k-target_dimension].bit_count()
    return dict(h=h, nullity=k, basis_weights=[v.bit_count() for v in chosen],
                basis=[hex(v) for v in chosen], rate_distance_ceiling=cutoff)


def search():
    result = []
    tested = 0
    for h in range(1, 60):
        for a in range(1, h+1):
            if h % a:
                continue
            c = h//a
            for b in range(a):
                checks = columns(a,b,c)
                if checks is None:
                    continue
                tested += 1
                info = spectrum(checks)
                if info:
                    result.append(dict(a=a, b=b, c=c, **info))
    return dict(max_order=59, distinct_support_lattices=tested,
                passing_lattices=len(result),
                histogram=dict(sorted(Counter(r['rate_distance_ceiling'] for r in result).items())),
                records=result)


if __name__ == '__main__':
    results=search()
    Path(__file__).with_name('local-kernels.json').write_text(json.dumps(results,indent=2)+'\n')
    print({k:v for k,v in results.items() if k != 'records'})
    for r in results['records']:
        if r['rate_distance_ceiling']==max(s['rate_distance_ceiling'] for s in results['records']):
            print(r)
