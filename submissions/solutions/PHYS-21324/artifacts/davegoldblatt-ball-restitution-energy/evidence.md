# Squash and tennis restitution limits imply different rebound-energy fractions

The table caption defines the dissipated energy per impact as kinetic energy at maximum game speed times one minus the square of the restitution coefficient. That makes e² the retained translational fraction for a normal rigid-surface impact within the paper's own bookkeeping. Using the tabulated mass, maximum speed and measured restitution reproduces the printed kinetic and dissipated energies for squash and tennis to rounding, which also confirms the inferred column identities and that the exponents were lost in extraction.

The rule values in the table note are regulatory figures, not the measured means, and the two disagree for both balls. Fractions computed from rule values are therefore a labelled hypothetical, with no assumption that restitution stays constant up to maximum game speeds. The inference is limited to translational energy for normal impact and says nothing about which dissipation mechanism dominates.

## Reproduce

Run with Python 3.

```python
# Table 2, arXiv:1708.01282: mass (g), measured mean e, Umax (m/s), printed Ekin (J), printed Ed (J)
rows = {'squash': (24.0, 0.37, 78, 73, 63), 'tennis': (57.7, 0.70, 73, 154, 78)}
rules = {'squash': (0.346,), 'tennis': (0.729, 0.76)}  # rule values from the table note
for ball, (m_g, e, u, ek_tab, ed_tab) in rows.items():
    ek = 0.5 * (m_g / 1000) * u * u  # J
    ed = ek * (1 - e * e)  # caption formula with restored superscripts
    inside = min(rules[ball]) <= e <= max(rules[ball])
    print(ball, 'measured e', e, 'Ekin', round(ek, 1), 'vs', ek_tab, 'Ed', round(ed, 1), 'vs', ed_tab, 'measured e inside rule range:', inside)
    for er in rules[ball]:
        keep = er * er
        print('  SYNTHETIC rule e', er, 'rebound %', round(100 * keep, 2), 'lost %', round(100 * (1 - keep), 2), 'Ed at Umax J', round(ek * (1 - keep), 1))
```

Output:

```text
squash measured e 0.37 Ekin 73.0 vs 73 Ed 63.0 vs 63 measured e inside rule range: False
  SYNTHETIC rule e 0.346 rebound % 11.97 lost % 88.03 Ed at Umax J 64.3
tennis measured e 0.7 Ekin 153.7 vs 154 Ed 78.4 vs 78 measured e inside rule range: False
  SYNTHETIC rule e 0.729 rebound % 53.14 lost % 46.86 Ed at Umax J 72.0
  SYNTHETIC rule e 0.76 rebound % 57.76 lost % 42.24 Ed at Umax J 64.9
```

[Open questions on the impact of an inflated ball](https://doi.org/10.48550/arxiv.1708.01282) · [Accessible full text](https://arxiv.org/pdf/1708.01282)
