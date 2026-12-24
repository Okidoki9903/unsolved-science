# A small-sample upper bound for rare signatures in a Cetus-sized survey

The source bases its conclusions on detailed abundances for 22 Cetus stream stars. It lists a lack of carbon-enhanced metal-poor stars among the points needing robust confirmation and says more stream members must be observed. That makes the question of how strongly a 22-star sample can constrain a rare class material to this source.

If none of 22 independently and representatively drawn stars shows the class, the one-sided 95 percent upper limit on its fraction is about 13 percent, and a true fraction of 5 percent would give an empty sample about one time in three. The abstract does not establish the zero count, the carbon coverage or the representativeness, and the stream contains two wraps that may differ, so the numbers describe sample-size sensitivity, not the Cetus progenitor.

## Reproduce

Run with Python 3.

```python
n = 22        # stars with detailed abundances in the source
alpha = 0.05  # one-sided 95 percent level
# CONDITIONAL: assumes 0 of n stars are CEMP and all n have usable carbon data (not stated in the abstract)
ub = 1 - alpha ** (1 / n)
print('upper bound on CEMP fraction if 0/%d: %.4f' % (n, ub))
# SYNTHETIC true fractions, not measurements
for f in (0.05, 0.10, 0.20):
    print('P(zero in %d | true fraction %.2f) = %.4f' % (n, f, (1 - f) ** n))
```

Output:

```text
upper bound on CEMP fraction if 0/22: 0.1273
P(zero in 22 | true fraction 0.05) = 0.3235
P(zero in 22 | true fraction 0.10) = 0.0985
P(zero in 22 | true fraction 0.20) = 0.0074
```

[Abundance analysis of the Cetus stellar stream: open questions for further studies](https://doi.org/10.1017/s1743921325001723)
