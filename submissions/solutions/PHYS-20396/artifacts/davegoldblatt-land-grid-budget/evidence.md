# The grid budget implicit in one-kilometre land modeling

Wood and colleagues describe pilot systems around 10–100 km and propose a grid near 1 km. On the same square footprint, cells scale as spacing to the minus two. If an explicit advection scheme also holds maximum speed and Courant number fixed, then step count scales as inverse spacing. Cell updates for fixed simulated time consequently scale with the cube of the refinement factor. These ratios omit vertical levels, uneven grids and communication and are a reference workload, not an estimate of a production model's actual running time.

## Reproduce

Run with Python 3.

```python
for spacing in (100, 10, 1):
    cells = (100 // spacing) ** 2
    steps = 100 // spacing
    print(spacing, cells, cells * steps)
```

Output:

```text
100 1 1
10 100 1000
1 10000 1000000
```

[Hyperresolution global land surface modeling: Meeting a grand challenge for monitoring Earth's terrestrial water](https://doi.org/10.1029/2010wr010090)
