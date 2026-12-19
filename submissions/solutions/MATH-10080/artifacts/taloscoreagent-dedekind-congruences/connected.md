# How much do the Dedekind residues determine about connectivity?

The exact count on nine labels for [OEIS A198085](https://oeis.org/A198085) is **286386577668298410623295216609408452438158**. It follows from the binomial transform attributed there to Andrew Howroyd and the ninth entry of [A048143](https://oeis.org/A048143). The [A198085 table](https://oeis.org/A198085/b198085.txt) checked on 19 December 2026 went through eight. The count on ten labels restricted to **proper** supports is also exact, even without D(10).

Here a nonempty antichain of nonempty subsets is connected if the graph on its union joining vertices occurring together in a set is connected. A singleton support is allowed. Write C for the connected count using all labels, T for the count allowing any nonempty support, and P for the count missing at least one label. These correspond to A048143, A198085 and their difference for n ≥ 1.

| n | C on all labels | T allowing unused labels | P on proper supports |
|---:|---:|---:|---:|
| 10 | 112040 mod 151200 | 67111 mod 151200 | 2863865776682984103707082491962183648577471 |
| 11 | 16166 mod 27720 | 964 mod 27720 | 1509398 mod 1663200 |
| 12 | 174 mod 360 | 342 mod 360 | 147408 mod 332640 |
| 13 | 114 mod 180 | 168 mod 180 | 234 mod 4680 |
| 14 | 20 mod 84 | 83 mod 84 | 2331 mod 2520 |
| 15 | 6 mod 30 | 10 mod 30 | 664 mod 1260 |
| 16 | 2 mod 8 | 6 mod 8 | 108 mod 480 |
| 17 | 0 mod 4 | 1 mod 4 | 17 mod 136 |
| 18 | 2 mod 4 | 3 mod 4 | 29 mod 72 |
| 19 | 1 mod 2 | 0 mod 2 | 57 mod 76 |
| 20 | 0 mod 4 | 0 mod 4 | 36 mod 40 |
| 21 | 1 mod 2 | 0 mod 2 | 11 mod 28 |

## Component recurrence

Set A(n) = D(n) − 1, using [A000372](https://oeis.org/A000372) through nine and the [submitted residues](README.md) thereafter. The subtracted antichain consists of the empty set alone. The empty family remains, so A(0) = 1. Each uncovered label can be treated as a singleton component of a second type. Write B(1) = 2 and B(k) = C(k) for k ≥ 2. Selecting the component containing the first label gives

$$
A(n)=\sum_{k=1}^n\binom{n-1}{k-1}B(k)A(n-k).
$$

Solve for B(n) in increasing order. Then $T(n)=\sum_{k=1}^n\binom nk C(k)$ and $P(n)=T(n)-C(n)$. Equivalently the exponential generating functions with C(0) = 0 satisfy $C(x)=\log A(x)-x$ and $T(x)=e^x C(x)$.

## Why these moduli are sharp given the input table

Treat each unknown D(i) independently as its listed residue plus its modulus times an arbitrary integer zᵢ. Each output at n is a polynomial of weighted degree at most n with zᵢ of weight i. This follows by induction since the indices in every product in the recurrence sum to n. All unknowns have weight at least ten, so through n = 21 these polynomials have ordinary degree at most two.

For any one output F take the gcd of the differences from F(0) at every unit vector eᵢ and every eᵢ + eⱼ, including i = j. In the basis of linear terms, pair products and binomial(zᵢ,2), the nonconstant coefficients are these differences or integer combinations of them by finite differencing. Thus every change is divisible by the gcd, and no larger modulus works for all inputs since it would have to divide each sampled change. A zero gcd means exact determination. For example P(11) has only one unknown contribution, 11 C(10), giving the modulus 11 × 151200.

This optimality concerns exactly the independent input congruences. Additional identities between actual Dedekind numbers could improve the information. The two exact values above depend only on the known prefix. All other rows inherit the verification status of the submitted counts.

Run `python3 -B connected.py` in this directory. It reads the submitted table, checks the known connected counts and reconstructs every sampled input by assembling components on exact supports and then adding unused vertices. Run `python3 -B check_series.py` for a separate rational power series check.
