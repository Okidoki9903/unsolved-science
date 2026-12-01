# Equal-rigidity cosmic rays with different energies

The source quotes deflection estimates for protons above stated energies, describes magnetic time delays as depending on energy and charge, and notes that one magnetic-field constraint assumes a pure proton composition. It also describes a model of identical sources with rigidity-dependent acceleration that fits the spectrum and composition above the ankle when the maximum rigidity is about 10^18.8 V and intermediate-mass nuclei dominate. Charge therefore enters both the propagation and the source-cut-off parts of the source's argument.

The limited inference is that, at the quoted rigidity scale, the corresponding energy differs by the charge number while the leading-order deflection in a given field does not, so an energy measurement constrains deflection only together with composition. The quoted rigidity is a model-fit parameter, not a measured ceiling. The calculation ignores energy losses during propagation, which the source says matter at high energies, and makes no statement about actual sources.

## Reproduce

Run with Python 3.

```python
# Source value: maximum rigidity about 10^18.8 V (extracted text shows '1018.8 V'; superscript lost).
R_max = 10 ** 18.8   # volts, model-fit cut-off scale quoted by the source
assert R_max > 1e18, 'superscript lost: 1018.8 V is not the intended value'
# Species are ILLUSTRATIVE, not an observed composition. Ultrarelativistic: E = Z * e * R.
for name, Z in (('proton', 1), ('iron', 26)):
    E = Z * R_max     # eV
    print('%s Z=%d E=%.1f EeV rigidity=%.2f EV' % (name, Z, E / 1e18, E / Z / 1e18))
```

Output:

```text
proton Z=1 E=6.3 EeV rigidity=6.31 EV
iron Z=26 E=164.0 EeV rigidity=6.31 EV
```

[Open Questions in Cosmic-Ray Research at Ultrahigh Energies](https://doi.org/10.3389/fspas.2019.00023) · [Accessible full text](https://www.frontiersin.org/articles/10.3389/fspas.2019.00023/pdf)
