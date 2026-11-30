# Dollar estimates for digital wind interventions require a production baseline

The article gives wake steering as an example of a data-dependent service and reports an estimate that adopting it could add between 0.5% and 2% to annual energy production on US wind farms. It also says the cost of such services is unclear, so net savings are unknown, and that this uncertainty is likely to slow adoption. Because the source gives only a percentage, any money figure depends on a production baseline and an energy price that the source does not supply, which is the specific gap this case audits.

The test supports a narrow inference: for the stated hypothetical plant and flat price, the cited range corresponds to the printed energy and gross revenue ranges, and other baselines or prices scale the result proportionally. It does not estimate net benefit or lifetime value, and it does not test whether a given plant would achieve a gain inside the cited range. The operations-and-maintenance percentage in the same passage concerns a different service and a different cost base and is not used.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC plant: baseline and price are hypothetical, not from the paper.
BASELINE_MWH = 100000   # 100 GWh/yr hypothetical baseline annual energy production
PRICE_USD_PER_MWH = 50  # hypothetical flat energy price
for p in (.005, .02):   # AEP gain range the paper cites for wake steering
    print(p, BASELINE_MWH * p, 'MWh/yr', BASELINE_MWH * p * PRICE_USD_PER_MWH, 'USD/yr gross, service cost not deducted')
```

Output:

```text
0.005 500.0 MWh/yr 25000.0 USD/yr gross, service cost not deducted
0.02 2000.0 MWh/yr 100000.0 USD/yr gross, service cost not deducted
```

[Grand challenges in the digitalisation of wind energy](https://doi.org/10.5194/wes-8-947-2023) · [Accessible full text](https://wes.copernicus.org/articles/8/947/2023/wes-8-947-2023.pdf)
