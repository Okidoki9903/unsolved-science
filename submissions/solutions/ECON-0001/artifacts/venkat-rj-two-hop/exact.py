"""Exact checks of the edge-sampling identity and the treatment identity on four units."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

edges=list(combinations(range(4),2))
prob={e: (F(4,5) if k%2 else F(1,2)) for k,e in enumerate(edges)}


def score(i,j,seen):
    if i==j: return F(1)
    def ratio(a,b):
        edge=tuple(sorted((a,b)))
        return 1/prob[edge] if edge in seen else F(0)
    return 1-(1-ratio(i,j))*prod(1-ratio(i,k)*ratio(k,j) for k in range(4) if k not in (i,j))


def main():
    for graph_bits in product((0,1),repeat=6):
        graph=[e for bit,e in zip(graph_bits,edges) if bit]
        expectation={(i,j):F(0) for i in range(4) for j in range(4)}
        for bits in product((0,1),repeat=len(graph)):
            seen={e for bit,e in zip(bits,graph) if bit}
            wt=prod(prob[e] if e in seen else 1-prob[e] for e in graph)
            for i,j in expectation: expectation[i,j]+=wt*score(i,j,seen)
        for i in range(4):
            nbr={v for u,v in graph if u==i}|{u for u,v in graph if v==i}
            active={i}|nbr|{v for u,v in graph if u in nbr}|{u for u,v in graph if v in nbr}
            assert all(expectation[i,j]==int(j in active) for j in range(4))
            for degree in (0,1,2):
                for support in combinations(sorted(active),degree):
                    observed=F(0)
                    for signs in product((-1,1),repeat=4):
                        y=prod(signs[j] for j in support)
                        observed+=F(2,16)*y*sum(signs[j] for j in active)
                    assert observed == 1-(-1)**degree
    print("Exact identities pass on 64 true graphs, every thinning and all four-node assignments.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
