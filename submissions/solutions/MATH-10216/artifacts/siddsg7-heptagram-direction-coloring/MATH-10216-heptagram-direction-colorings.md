# Periodic colorings for heptagram unit-distance graphs

The 449-vertex Heule–Przybocki graph uses 49 antipodal unit directions. Exactly 1,680 linear colorings modulo five work for those directions. The same directions account for every unit edge in the published heptagram growth through **stage 200**, which has **19,454 vertices and 219,247 edges**. One periodic template five-colors the entire tested sequence. Since stage 200 contains the published 5-chromatic graph, its chromatic number is exactly five. [Heule–Przybocki construction](https://arxiv.org/abs/2611.28518) · [Source coordinates](https://github.com/bprzybocki/G449/tree/125bfda97ed1d336f84694de04dedcfb349c5164)

## Periodic templates and direction coverage

Write a point as (49^{-1}\sum_{j=0}^{11} a_j \xi^j\) with (\xi=e^{i\pi/21}\). Color it by (\sum_j a_j w_j\) modulo (q\). Every allowed edge is properly colored if its direction vector has a nonzero dot product with (w\) modulo (q\). A template for the 49 directions at (q=5\) is

```text
1 1 1 1 2 1 1 3 3 4 4 3
```

The exact seed reconstruction uses Haugland's 21-vertex coordinates. The full construction repertoire consists of its unit directions and their reflections, for 63 antipodal directions. Out of the 14 absent from the 449-vertex graph, at least nine are needed to obstruct every linear five-coloring that works for the original directions. There are 84 minimum-size obstruction sets. The full 63-direction repertoire admits 8,568 linear six-colorings. One is

```text
1 1 1 1 2 1 4 3 3 3 2 5
```

Every one of the six-color templates uses all nonzero color differences on the full repertoire. Hence merging any pair of its color classes would identify an edge. The template counts come from exact enumeration of both halves of the twelve coefficients, intersecting bit sets of permissible residues. [Haugland's seed](https://arxiv.org/html/2608.04542v1#S2)

## A barrier for two-coordinate quotients

The full repertoire admits no proper linear coloring modulo five. Suppose a quotient to (\mathbb F_5^2\) has no zero step. Every line must contain a projected step. Otherwise, the linear functional annihilating that line would produce a one-coordinate five-coloring. A signed pair from each of the six lines already rules out an independent set of size five in (\mathbb F_5^2\). The exact check enumerates the 64 minimally sufficient step sets and all 10,626 five-sets containing the origin. Thus the full repertoire has no five-coloring obtained by projecting to two linear coordinates modulo five, even with an arbitrary nonlinear assignment of colors to the 25 residues.

This restriction leaves other periods open. The searches for linear lifts through periods nine and ten that avoid residue differences (0,\pm1\) both reached their time budgets without a verdict. Finite tests also show why the periodic obstruction is limited. The union of the published graph and its reflection contains all 63 directions, and its 827 vertices have a verified proper five-coloring. The corresponding 897-vertex union with a rotation by (\pi/21\) also contains all 63 directions and has a verified proper five-coloring.

## Exact unit edges through stage 200

In (K=\mathbb Q(\xi)\) there are two primes above seven with ramification index six. A unit-length direction (d\) satisfies (d\bar d=1\), giving opposite valuations at these two primes. The source data contain a direction (g\) of valuations (1,-1\), verified in PARI. Every unit direction integral away from seven is (\xi^j g^k\) for an integer (k\). Dividing out (g^k\) yields an algebraic integer all of whose conjugates have modulus one, so Kronecker's theorem makes it a root of unity. This field has exactly the 42 powers of (\xi\) as roots of unity. Unit differences between coordinates with denominator 49 therefore have \(|k|\le12\). Enumerating these 525 antipodal possibilities gives a complete exact edge test for the growth sequence.

| Stage | Vertices | Exact unit edges | Antipodal directions used |
| ---: | ---: | ---: | ---: |
| 17 | 806 | 4,480 | 49 |
| 27 | 1,233 | 7,973 | 49 |
| 70 | 4,278 | 36,708 | 49 |
| 100 | 7,120 | 67,571 | 49 |
| 150 | 14,827 | 158,809 | 49 |
| 200 | 19,454 | 219,247 | 49 |

The point sets are nested, so checking the complete stage-200 graph checks every earlier stage for this coloring. These findings give five- and six-color upper bounds for specified direction graphs or constructions. They leave the explicit construction of a finite 6-chromatic unit-distance graph open. The published lower bound of six for the plane yields a finite graph by compactness without specifying its coordinates. [Reported plane lower bound](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026)

## Reproduction

Use Python 3.12 with `numpy==2.2.6`, `networkx==3.7`, `sympy==1.14.0`, `python-sat==1.9.dev25`, and PARI/GP. The optional cyclic period search uses `ortools==9.14.6206`. Download the two coordinate and abstract graph files from the pinned repository before running the commands. Their SHA-256 values are `58a45c4e653ff63e0218e1dec988e0a532905969dda3fc7bf84a3c83874a3848` for `G449.k21` and `0db89dfb231a2722cb54a5bc3ce9e27afc672e73bd1230c41e08845b449e1b21` for `G449.s6`.

```sh
python periodic.py G449.k21 G449.s6 geometry-replay.json
cmp periodic-G449.json geometry-replay.json
gp -q -f valuations.gp > valuations-replay.csv
cmp valuations.csv valuations-replay.csv
python prime_orbit.py geometry-replay.json valuations-replay.csv > orbit-replay.json
python heptagon.py geometry-replay.json > full-directions-replay.json
python growth.py geometry-replay.json valuations-replay.csv G449.k21 growth-replay \
  --stages 0 17 27 45 70 100 150 200
cmp growth-results.json growth-replay/results.json
```
