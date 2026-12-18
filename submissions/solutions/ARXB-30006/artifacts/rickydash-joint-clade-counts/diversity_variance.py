"""Certified finite diversity variance and variance from local changes of tree shape."""

import json

from flint import arb, ctx

from gap_limit import harmonics, void_engine
from growing_counts import decimal_bounds


HOSTS = (64, 128, 256)


def clean_host_probability(n, v, h):
    """Exactly one v-clade and no (v-1)-clade outside it, per tree of size n."""
    # Constant and linear coefficients of a marker for a stopped v-clade.
    avoid = [arb(0)] + [arb(1)/i for i in range(1, v-1)] + [arb(0), arb(0)]
    marked = [arb(0) for _ in range(v)] + [arb(1)/v]
    for s in range(v+1, n+1):
        avoid.append(sum((avoid[i]*avoid[s-i] for i in range(1, s)), arb(0))/(2*h[s-1]))
        marked.append(sum((marked[i]*avoid[s-i] for i in range(v, s)), arb(0))/h[s-1])
    return n*marked[n]


def switch_bound(n, h):
    bound = arb(0)
    for v in range(6, n+1, 2):
        # Unordered branches (2,v-2), or (1,v-1) with a further single leaf.
        pair = v/(2*(v-2)*h[v-1])
        chain = v/((v-2)*h[v-1]*h[v-2])
        bound += clean_host_probability(n, v, h)*pair*chain/(pair+chain)
    return bound


def calculate(n):
    h = harmonics(n)
    void = void_engine(n, h)
    # The cherry and the root are deterministic. They contribute zero variance.
    sizes = range(3, n)
    single = {j:void((j,)) for j in sizes}
    diagonal = sum((p*(1-p) for p in single.values()), arb(0))
    adjacent = arb(0)
    separated = arb(0)
    for j in sizes:
        for k in range(j+1, n):
            pair = 2*(void((j,k))-single[j]*single[k])
            if k == j+1:
                adjacent += pair
            else:
                separated += pair
    variance = diagonal + adjacent + separated
    local = switch_bound(n, h)
    assert 0 < local < variance
    quantities = {
        "expected_distinct_sizes": 2+sum((1-p for p in single.values()), arb(0)),
        "variance": variance,
        "standard_deviation": variance.sqrt(),
        "diagonal_bernoulli_variance": diagonal,
        "twice_adjacent_covariances": adjacent,
        "twice_other_covariances": separated,
        "unique_switch_variance_lower_bound": local
    }
    return {"leaves": n, "nonconstant_size_pairs": len(sizes)*(len(sizes)-1)//2,
            **{key:decimal_bounds(value, digits=9) for key,value in quantities.items()}}


if __name__ == "__main__":
    ctx.prec = 160
    print(json.dumps({"model":"discrete critical beta-splitting",
                      "finite":[calculate(n) for n in HOSTS]}, indent=2))
