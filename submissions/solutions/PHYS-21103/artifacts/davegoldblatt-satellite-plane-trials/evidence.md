# Simulation size for rare satellite-plane analogues

The review states that full phase-space analogues of the observed satellite planes are rare in the simulations it surveys. It quotes about 0.2 per cent for the Milky Way case, as a share of 4800 mock-observed realisations, and 0.04 to 0.17 per cent for the Andromeda plane in one simulation. Higher figures in the article apply to spatial flattening alone or to an analysis the review reports as criticised for looser matching. These rarity levels are what make sample size material here.

The calculation converts each quoted frequency into a host count under independence and a fixed, pre-specified analogue definition. It shows that a sample of 100 would more likely than not contain no analogue even at the 0.5 per cent reference. It says nothing about the true frequency or about any proposed explanation, and correlated realisations or criteria chosen after seeing the data would invalidate the counts.

## Reproduce

Run with Python 3.

```python
import math
def n_needed(p, conf=0.95):
    return math.ceil(math.log(1 - conf) / math.log1p(-p))
p = 0.005   # abstract's reference frequency; relation symbol lost in extraction
print('P(no analogue in 100 independent hosts):', round((1 - p) ** 100, 4))
for label, q in [('0.5% reference', 0.005), ('0.2% MW case', 0.002), ('0.17% GPoA', 0.0017), ('0.04% GPoA', 0.0004)]:
    print(label, n_needed(q))   # HYPOTHETICAL independent-host counts
```

Output:

```text
P(no analogue in 100 independent hosts): 0.6058
0.5% reference 598
0.2% MW case 1497
0.17% GPoA 1761
0.04% GPoA 7488
```

[The planes of satellite galaxies problem, suggested solutions, and open questions](https://doi.org/10.1142/s0217732318300045) · [Accessible full text](https://arxiv.org/pdf/1802.02579)
