# Linear versus volumetric shrinkage in aerogel solvent exchange

The source is a commentary on processing biopolymer aerogels by supercritical CO2 drying. Its abstract explains that water-gelled biopolymers usually need an intermediate exchange into an organic solvent before drying, that little information exists on this step, and that the paper aims to introduce several aspects of gel shrinkage during processing and to raise open questions about solvent selection. Because shrinkage is the quantity on which solvents and steps are to be compared, whether a reported percentage is linear or volumetric changes its size by nearly a factor of three at small values.

The inference is limited to that conversion. The abstract supplies no measured shrinkage, sample geometry or evidence about directional behaviour, so the 10% input and both axial assumptions are illustrative. The two outputs bracket what a diameter-only measurement would allow under those stated assumptions. They do not describe any gel, solvent or protocol, and they say nothing about porosity or density.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC: the 10% linear shrinkage is illustrative, not a value from the source
s = 0.10                      # fractional shrinkage measured on diameter only
radial = (1 - s) ** 2         # cross-section factor, exponent written explicitly
cases = [('isotropic: axial shrinkage equals radial', 1 - s),
         ('hypothetical bound: no axial shrinkage', 1.0)]
for label, axial in cases:
    print(label, 'envelope volume loss fraction =', round(1 - radial * axial, 4))
```

Output:

```text
isotropic: axial shrinkage equals radial envelope volume loss fraction = 0.271
hypothetical bound: no axial shrinkage envelope volume loss fraction = 0.19
```

[110th Anniversary: Solvent Exchange in the Processing of Biopolymer Aerogels: Current Status and Open Questions](https://doi.org/10.1021/acs.iecr.9b02967)
