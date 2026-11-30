# Two radio sources with the same two-epoch light curve

The paper asks whether two-epoch radio variability identifies polar broad-absorption-line quasars. For a uniform emitting patch Sν=IνΩ, and at fixed observing frequency the Rayleigh–Jeans brightness temperature is proportional to Iν. Take initial Iν=Ω=1 in normalized units. The two alternatives at the second epoch below give the same measured light curve but respective brightness-temperature ratios 1 and 2. Additional information about angular size, such as resolved imaging, can distinguish them; this example supplies no measured angle or brightness for an actual quasar.

## Reproduce

Run with Python 3.

```python
for intensity, solid_angle in [(1, 2), (2, 1)]:
    print((1, intensity*solid_angle), intensity)
```

Output:

```text
(1, 2) 1
(1, 2) 2
```

[Polar Broad Absorption Line Quasars: An Open Question](https://doi.org/10.48550/arxiv.1105.1689)
