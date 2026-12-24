# What the mining sector's common 30% target conceals

The review tabulates short-term Scope 1 and 2 targets for twenty companies with the baseline year in brackets, and its roadmap discussion treats a 30% reduction by 2030 as a common industry target. Agnico Eagle and Barrick Gold both show 30%, measured from 2021 and 2018. The same nominal percentage therefore spans 9 and 12 years.

If the reduction were spread evenly from each baseline year, the required average pace would differ by about a third between the two. This is a conditional illustration of why the bracketed baseline year matters when equal percentages are read side by side. It says nothing about actual trajectories, about emissions already cut or added since the baseline, or about which company's target is harder, and it presumes both targets are of the same absolute or intensity type.

## Reproduce

Run with Python 3.

```python
# Table 4, Scope 1 & 2 short-term targets as extracted: 30 % by 2030, baseline year in brackets
targets = {'Agnico Eagle Mines': 2021, 'Barrick Gold': 2018}
CUT, TARGET_YEAR = 0.30, 2030
# SYNTHETIC assumption: reduction spread evenly from the baseline year; not a reported pathway
for name, base in targets.items():
    n = TARGET_YEAR - base
    compound = 1 - (1 - CUT) ** (1 / n)
    linear = CUT / n
    print('%s: %d yr, compound %.2f %%/yr, linear %.2f pct-pt of baseline/yr' % (name, n, 100 * compound, 100 * linear))
```

Output:

```text
Agnico Eagle Mines: 9 yr, compound 3.89 %/yr, linear 3.33 pct-pt of baseline/yr
Barrick Gold: 12 yr, compound 2.93 %/yr, linear 2.50 pct-pt of baseline/yr
```

[Three open questions on Net Zero in the mining and metals industries](https://doi.org/10.1007/s13563-025-00554-2) · [Accessible full text](https://link.springer.com/content/pdf/10.1007/s13563-025-00554-2.pdf)
