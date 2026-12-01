# Signed calcite faces have distinguishable equilibrium support distances

The table lists relaxed surface energies for positive and negative calcite forms with a percentage-difference column. In the extracted text the positive-form values carry fused reference numbers. The running text independently states 750 and 718 erg/cm² and 4.3% for the steep rhombohedron pair, which anchors the three-digit decode. Applying the same decode elsewhere reproduces the printed differences for the {01.8} and {21.4} pairs but not for the cleavage rhombohedron pair. For that pair the printed figure looks like an integer-rounded or differently sourced value.

The source computes an athermal equilibrium shape from these energies and states that the large energy gap excludes the negative {10.4} form. That is why a support-distance ratio is material here. The proportionality of distance to surface energy is the defining relation of the equilibrium Wulff construction. It supports only a ratio of plane distances near 2.04, conditional on the decode. It does not give a face area or an observed morphology.

## Reproduce

Run with Python 3.

```python
# Table 2, doi:10.1039/c3ce40203g. Extraction fused reference superscripts onto gamma (erg/cm^2).
rows = [('10.4', '53430', 1087, 104.0), ('01.8', '70235', 810, 15.4), ('21.4', '78335', 958, 22.3), ('01.2', '75018', 718, -4.3)]
for form, raw, neg, printed in rows:
    pos, ref = int(raw[:3]), raw[3:]  # decode: 3-digit gamma + 2-digit reference number
    d = 100 * (neg - pos) / pos
    print(form, pos, 'ref', ref, 'computed %', round(d, 2), 'printed', printed, 'OK' if abs(d - printed) <= 0.0501 else 'MISMATCH')
fits = [p for p in range(500, 571) if abs(100 * (1087 - p) / p - 104.0) < 0.05]
print('integer gamma(10.4) values reproducing +104.0:', fits)
print('gamma ratio 1087/534 =', round(1087 / 534, 4), '(equals a Wulff support-distance ratio only under the labelled assumption)')
```

Output:

```text
10.4 534 ref 30 computed % 103.56 printed 104.0 MISMATCH
01.8 702 ref 35 computed % 15.38 printed 15.4 OK
21.4 783 ref 35 computed % 22.35 printed 22.3 OK
01.2 750 ref 18 computed % -4.27 printed -4.3 OK
integer gamma(10.4) values reproducing +104.0: []
gamma ratio 1087/534 = 2.0356 (equals a Wulff support-distance ratio only under the labelled assumption)
```

[Positive {hk.l} and negative {hk.l̄} forms of calcite (CaCO3) crystal. New open questions from the evaluation of their surface energies](https://doi.org/10.1039/c3ce40203g) · [Accessible full text](https://iris.unito.it/bitstream/2318/134067/3/Aquilano_et_al_2013_OA.pdf)
