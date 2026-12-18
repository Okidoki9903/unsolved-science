# A passing MEQ time/space profile can have three time ratings of one out of five

The source paper identifies three time-related questions on the MEQ30 time/space factor. Barrett, Johnson and Griffiths’ instrument validation describes the six-item factor, a 0–5 scale and the 60% per-factor criterion. Three items concern time and three concern space. Thus this factor reaches its threshold at a sum of 18 out of 30.

Enumerate all 6⁶ response vectors. Since the three space items sum to at most 15, a pass requires the time items to sum to at least 3. All three can take rating 1 while the three space ratings take 5. Swapping the time and space triples leaves the score at the same boundary and changes the time sum from 3 to 15. A factor pass therefore leaves a wide range of temporal endorsements compatible with the publication’s decision rule.

This is a scoring property, not an empirical distribution over people. The enumeration treats possible item patterns as patterns and gives no diagnostic interpretation. Classification on the full instrument also depends on the other three factors.

Run `python3 verify.py` in this directory. The reproducible output is

```text
enumerated 46656 passing 13035 minimum passing time sum 3
time 3 space 15 factor 18
time 15 space 3 factor 18
```

[Source 1](https://findresearcher.sdu.dk/ws/files/283212352/The_Phenomenology_of_Psychedelic_Temporality_Pre-Print_.pdf) · [Source 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5203697/) · [Source 3](https://doi.org/10.1177/0269881115609019) · [Source 4](https://doi.org/10.1080/09515089.2024.2433522)
