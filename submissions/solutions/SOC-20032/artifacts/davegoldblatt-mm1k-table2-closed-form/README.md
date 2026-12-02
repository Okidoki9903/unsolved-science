# The M/M/1/K row matches −K/[3(K+1)] to six decimal places

For capacities 50, 100, 150, 200, 250, and 300, the (1.0, 1.0) row of Table 2 reads −0.326797, −0.330033, −0.331126, −0.331675, −0.332005, and −0.332226. Sequence (5) scales the difference between the departure variance ratio and its leading term, which is 2/3 for this row, by K. The paper identifies equation (2) as the source of the exact M/M/1/K coefficient B = −1/3.

Evaluating −K/[3(K+1)] at the six tabulated capacities gives −50/153, −100/303, −150/453, −200/603, −250/753, and −300/903. Each rounds to the corresponding printed entry. Solving K(γ*_K − 2/3) = −K/[3(K+1)] gives the candidate expression γ*_K = (2K+1)/[3(K+1)]. At K = 1 and equal arrival and service rates, each interdeparture time is the sum of two independent exponentials of the same rate, one for the idle period and one for service. Its squared coefficient of variation is 1/2, which agrees with the candidate. Applying 2S(300) − S(150) to the candidate scaled sequence gives −15150/45451 = −1/3 + 1/(3 × 45451). Applying the same extrapolation to the three other printed rows gives −0.0149274 for (0.4, 0.7), 0.333274 for (0.4, 1.5), and 0.744354 for (1.3, 1.5).

The reconstruction establishes agreement at the six displayed capacities and independently checks capacity 1. The exact limiting coefficient comes from the paper’s account of equation (2). The extrapolations for the other rows are numerical estimates from rounded entries.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `-50/(3*51)` | `-50/153` | `-50/153` |
| `-300/(3*301)` | `-100/301` | `-100/301` |
| `(2*1+1)/(3*(1+1))` | `1/2` | `1/2` |
| `2/(2*2)` | `1/2` | `1/2` |
| `2*(-300/903)-(-150/453)` | `-15150/45451` | `-15150/45451` |

### Evidence locations

- Article search phrase “Since the values appear to converge as K grows”.
- Article search phrase “Examples with K = 300 can still be solved”.

[Catalog source](https://doi.org/10.1007/s11134-011-9249-7) · [Full text](https://pure.tue.nl/ws/files/3317668/669045.pdf)
