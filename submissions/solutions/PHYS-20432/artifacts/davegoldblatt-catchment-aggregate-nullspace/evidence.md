# An unresolved rainfall contrast at arbitrarily fine numerical resolution

The comment on hyperresolution emphasizes uncertainty in input and boundary conditions and in process representation. Hold the local process fixed: instantaneous excess in cell i is max(0,rain_i−capacity_i). Both equal-area fields satisfy the same observed mean. Swapping their spatial allocation gives different mean runoff even with perfect arithmetic and known capacities. More cells nested within each half would leave this unresolved if the inputs are copied. The numbers are a counterexample, not observed basin data.

## Reproduce

Run with Python 3.

```python
capacity = (1, 3)
for rain in ((2, 0), (0, 2)):
    excess = [max(0, r-c) for r, c in zip(rain, capacity)]
    print(sum(rain)/2, sum(excess)/2)
```

Output:

```text
1.0 0.5
1.0 0.0
```

[Comment on “Hyperresolution global land surface modeling: Meeting a grand challenge for monitoring Earth's terrestrial water” by Eric F. Wood et al.](https://doi.org/10.1029/2011wr010982)
