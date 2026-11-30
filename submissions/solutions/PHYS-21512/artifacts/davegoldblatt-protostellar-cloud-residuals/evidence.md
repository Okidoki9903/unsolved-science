# Four cloud residuals behind the aggregate protostar count

The source argues that a cloud's total protostar count follows from combining a local surface-density scaling law with the cloud's measured area distribution over extinction, and reports predicted and observed counts for four clouds as agreeing very well. Splitting the aggregate into per-cloud residuals tests whether that statement holds cloud by cloud or only in total, which is specific to this table because the clouds differ by a factor of six in count.

Agreement holds for each cloud to within a few percent and that every prediction is slightly high. With four in-sample points, a shared law for three of them and an unclear law for the fourth, the uniform sign cannot be called a systematic bias, and the check gives no evidence about clouds outside the fitted sample.

## Reproduce

Run with Python 3.

```python
clouds = ['Orion A', 'California', 'Taurus', 'Orion B']
obs = [329, 54, 51, 90]            # Table 2, observed
pred = [332.7, 55.4, 52.1, 90.5]   # Table 2, predicted (in-sample, rounded to 0.1)
for c, o, p in zip(clouds, obs, pred):
    print(c, 'residual', round(p - o, 2), 'percent', round(100*(p - o)/o, 2))
tot = sum(pred) - sum(obs)
print('total residual', round(tot, 2), 'percent', round(100*tot/sum(obs), 2))
```

Output:

```text
Orion A residual 3.7 percent 1.12
California residual 1.4 percent 2.59
Taurus residual 1.1 percent 2.16
Orion B residual 0.5 percent 0.56
total residual 6.7 percent 1.28
```

[SCHMIDT'S CONJECTURE AND STAR FORMATION IN MOLECULAR CLOUDS](https://doi.org/10.1088/0004-637x/778/2/133) · [Accessible full text](https://arxiv.org/pdf/1309.7055)
