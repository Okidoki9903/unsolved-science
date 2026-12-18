from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil

n = 4
own = Fraction(1, 4)
other = Fraction(1, 5)
residue = Fraction(3, 20)
denominator = 12

assert own + (n - 1) * other + residue == 1
assert own >= Fraction(1, n) and own > other >= 0 and residue > 0

def envy_free(shares):
    return all(
        own + residue * shares[i] >= other + residue * shares[j]
        for i in range(n)
        for j in range(n)
        if i != j
    )

support_counts = Counter()
total_splits = 0
for prefix in product(range(denominator + 1), repeat=n - 1):
    last = denominator - sum(prefix)
    if last < 0:
        continue
    units = (*prefix, last)
    shares = tuple(Fraction(value, denominator) for value in units)
    total_splits += 1
    if envy_free(shares):
        support_counts[sum(value > 0 for value in units)] += 1

assert total_splits == 455
assert support_counts == {3: 4, 4: 89}
minimum_recipients = ceil(residue / (own - other))
assert minimum_recipients == min(support_counts) == 3

endpoints = (Fraction(4, 5), Fraction(13, 15), Fraction(14, 15), Fraction(1))
shares = tuple(
    (right - left) / (endpoints[-1] - endpoints[0])
    for left, right in zip(endpoints, endpoints[1:])
)
assert shares == (Fraction(1, 3),) * 3
assert envy_free((*shares, Fraction(0)))
assert len(endpoints) - 2 == minimum_recipients - 1 == 2
assert n**3 * (n**2)**n == 4_194_304

print('Envy-free grid splits by recipient count', dict(sorted(support_counts.items())))
print('Minimum additional cuts', minimum_recipients - 1)
