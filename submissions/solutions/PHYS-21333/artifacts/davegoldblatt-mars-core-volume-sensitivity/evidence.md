# Core volume in two InSight interior models

In the model comparison reported in the 2023 Nature article, the solution including a basal molten silicate layer yields radius 1,650 km and density 6,470 kg/m³; the solution without that layer gives 1,820 km and 6,130 kg/m³. These central values come from two competing structural interpretations of the observations. The spherical volume ratio is (1650/1820)³; multiplying by 6470/6130 gives the implied ratio of metallic core masses. The planetary mass includes the surrounding layers and does not undergo that change. This is a calculation on reported central values, not a propagation of their correlated uncertainties.

## Reproduce

Run with Python 3.

```python
r=(1650/1820)**3
print(r,1-r,6470/6130,r*6470/6130)
```

Output:

```text
0.7451396417855782 0.25486035821442177 1.0554649265905383 0.7864687573169153
```

[Mars' enigmatic interior —recent findings from InSight and open questions](https://doi.org/10.1038/s41467-026-72080-w) · [Samuel et al., model comparison](https://www.nature.com/articles/s41586-023-06601-8)
