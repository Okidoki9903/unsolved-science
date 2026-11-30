# How equal areal mass changes a comparison of window flexural stiffness

The source sizes alternative panes by requiring the same deflection or stress safety factor as the existing fused-silica pane, using plate scalings in which deflection goes as the inverse of modulus times thickness cubed, and it stresses that launch mass is costly. That makes a mass-normalised stiffness comparison relevant here: at fixed areal mass, thickness scales inversely with the tabulated density, so the low density of PMMA is rewarded cubically.

The tabulated density advantage recovers roughly a factor of nine but leaves PMMA below soda-lime in plate stiffness at both modulus endpoints, with or without the Poisson correction. It says nothing about strength, static fatigue, service temperature or impact, which the source treats as separate requirements, and nothing about the fused-silica baseline the source actually uses.

## Reproduce

Run with Python 3.

```python
E_g, rho_g, nu_g = 72.0, 2500.0, 0.23   # soda-lime: GPa, kg/m^3, Table 1
rho_p, nu_p = 1190.0, 0.37              # PMMA, Table 1
mass = (rho_g/rho_p)**3                 # SYNTHETIC equal areal mass: t_p/t_g = rho_g/rho_p
nu = (1 - nu_g**2)/(1 - nu_p**2)        # textbook plate term, not in the source's Eq. (1)
for E_p in (2.7, 3.3):                  # GPa, tabulated PMMA range
    r = E_p/E_g*nu
    print('E_p', E_p, 'equal thickness', round(r, 4), 'equal mass', round(r*mass, 4))
print('break-even E_p (GPa) with nu:', round(E_g/(mass*nu), 2), 'without nu:', round(E_g/mass, 2))
```

Output:

```text
E_p 2.7 equal thickness 0.0411 equal mass 0.3815
E_p 3.3 equal thickness 0.0503 equal mass 0.4663
break-even E_p (GPa) with nu: 7.08 without nu: 7.77
```

[High performance windows for applications in space. Open problems and challenges](https://doi.org/10.1007/s40940-025-00309-z) · [Accessible full text](https://link.springer.com/content/pdf/10.1007/s40940-025-00309-z.pdf)
