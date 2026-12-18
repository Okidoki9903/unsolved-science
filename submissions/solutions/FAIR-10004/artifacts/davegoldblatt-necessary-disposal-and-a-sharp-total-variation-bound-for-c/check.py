from fractions import Fraction as F
d, n = F(1, 40), 4
segs = [('X1', F(9, 40)), ('W1', d), ('X2', F(9, 40)), ('W2', d),
        ('X3', F(9, 40)), ('W3', d), ('X4', F(9, 40)), ('W4', d)]
mu = dict(segs)  # common reference measure: length
def val(i):  # density 10/9 on own interval, 1 on other allocated intervals, 3/4 on gaps
    return {s: l * (F(10, 9) if s == f'X{i}' else 1 if s[0] == 'X' else F(3, 4)) for s, l in segs}
V = {i: val(i) for i in range(1, n + 1)}
alloc = {i: f'X{i}' for i in V}
waste = [s for s in mu if s[0] == 'W']
cuts, x = [], F(0)
for s, l in segs[:-1]:
    x += l; cuts.append(x)
for i in V:
    own = V[i][alloc[i]]
    assert sum(V[i].values()) == 1 and own >= F(1, n)          # proportional (whole cake)
    assert all(own >= V[i][alloc[j]] for j in V)                # envy-free among agents
    assert sum(max(V[i][s] - mu[s], 0) for s in mu) == d        # total-variation distance to mu
    assert sum(V[i][s] for s in waste) > 0                      # discarded cake has value to i
mw = sum(mu[s] for s in waste)
assert mw == n * d                                              # bound mu(waste) <= n*delta is attained
print(len(cuts), 'cuts', [str(c) for c in cuts], 'mu(waste) =', mw)
