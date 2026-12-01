# A volume-weighting check for saturation grain sizes

The review reports minimum grain sizes in the range 50–500 nm for severe plastic deformation of single-phase materials. Use these endpoints to construct a distribution with one geometrically similar grain of each size. Volume scales with diameter cubed, so the larger grain contributes 1,000 times the volume. The calculation is a convention test based on the reported scale, not a claim that the paper observed a bimodal two-grain sample or used the wrong estimator.

## Reproduce

Run with Python 3.

```python
d = (50, 500)
print(sum(d)/len(d), sum(x**4 for x in d)/sum(x**3 for x in d))
```

Output:

```text
275.0 499.55044955044957
```

[Saturation of Grain Refinement during Severe Plastic Deformation of Single Phase Materials: Reconsiderations, Current Status and Open Questions](https://doi.org/10.2320/matertrans.mf201918)
