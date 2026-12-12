# Exact finite values of the Erdős minimum-overlap function

**The three direct finite proofs give $M(34)=14$, $M(42)=17$ and $M(63)=25$.** Together with the six values in the second table, these give nine exact finite values. Eight of the nine orders lie between 34 and 53 inclusive.

For a balanced partition $A\sqcup B=\{1,\ldots,2n\}$, let $D(k)$ count the ordered pairs $(a,b)\in A\times B$ satisfying $a-b=k$. Define $M(n)$ as the least possible $\max_k D(k)$. Each of the three proofs below supplies a partition attaining the stated maximum and rules out every balanced partition with a smaller one.

| $n$ | $M(n)$ | How the proof excludes a smaller maximum |
|---:|---:|---|
| 34 | 14 | Four rational quadratic bounds reduce cap 13 to two intervals for the first moment of the word. An exhaustive parity search excludes both. [Parity proof, word and replay](order34/README.md) · [Independent proof using triangular matrices](residual/order34/README.md) |
| 42 | 17 | Two rational quadratic bounds exclude cap 16 on one moment interval and constrain the signed counts on the other. The surviving parity systems yield no cap-16 word. [Proof, word and replay](order42/README.md) |
| 63 | 25 | Two rational quadratic bounds exclude cap 24 on one interval. On the other, integer triangular matrices bound the cost of a partial word, making it possible to enumerate the remaining mirror pairs and check every balanced candidate. [Proof, word and replay](residual/order63/README.md) |

White’s published lower bound gives the matching lower bounds for the next six orders. The last column records the upper bounds obtained from the first 33 OEIS entries before using the six explicit words. [Six upper witnesses](certificates.json)

| $n$ | $M(n)$ | Upper bound obtained from entries 1–33 using dilation and extension |
|---:|---:|---:|
| 35 | 14 | 15 |
| 37 | 15 | 16 |
| 38 | 15 | 16 |
| 43 | 17 | 19 |
| 48 | 19 | 20 |
| 53 | 21 | 23 |

The comparison uses the March 2026 version of OEIS A393584, which lists $n$ through 33 and credits Bert Dobbelaere with the terms at 31–33 and the propagation rules $M(tn)\le tM(n)$ and $M(n+1)\le M(n)+1$. For each subsequent order in increasing order, take the least of the one-step extension bound and the dilation bounds from proper divisors. Two other values, $M(40)=16$ and $M(45)=18$, already follow by dilating the cases $20$ and $15$ respectively and applying the lower bound below. [OEIS A393584, definition, contributors and formulas](https://oeis.org/A393584)

## The six lower bounds from White’s theorem

Let $c=\lim_{s\to\infty}M(s)/s$. White's Theorem 1 gives $c\ge0.379005$. To apply it at a specified finite $n$, replace each letter of any balanced binary word by $t$ identical letters. Write a signed shift as $tk+j$ with $0\le j<t$. Its directed overlap in the expanded word is

$$
(t-j)D(k)+jD(k+1).
$$

Indeed, each original pair with difference $k$ contributes $t-j$ pairs of replicas and one with difference $k+1$ contributes $j$ pairs. This proves $M(tn)\le tM(n)$ for all $t$. Taking the limit along multiples of $n$ now gives $M(n)\ge nc$. Since $M(n)$ is an integer,

$$
M(n)\ge \left\lceil \frac{379005n}{1000000}\right\rceil .
$$

For each row of the second table that ceiling equals the stated value. In the accompanying word, position $i$ belongs to $A$ if its letter is one and to $B$ otherwise. The word has exactly $n$ letters of each kind. Counting its $n^2$ ordered pairs gives the matching upper bound. For orders 34, 42 and 63, the ceiling gives 13, 16 and 24 respectively. The direct finite proofs raise each lower bound by one. The limiting constant remains open. [Ethan Patrick White, *Erdős’ minimum overlap problem*, Theorem 1](https://arxiv.org/abs/2201.05704) · [Jan Kristian Haugland, *The minimum overlap problem revisited*](https://arxiv.org/abs/1609.08000)

## Verification

Run `python -I -B verify_finite.py` from this directory with Python 3.10 or later to check the six White rows. The program counts every ordered pair, computes all positive and negative shifts a second time with integer bit masks, and checks the ceiling using integer arithmetic. It reports all shifts attaining the maximum. Each of the three direct proofs links its own replay instructions in the first table.

Lean 4.36.0 and its standard library check all nine upper witnesses. The theorem `pair_spec` characterizes a counted pair by its two labels and signed difference, and `distinct_pairs` proves that each such pair occurs once. The unconditional results are `upper_34`, `upper_42`, `upper_63` and the six cases in `upper_table`. The theorem `exact_table` proves the six minima assuming `WhiteFloor`, the finite consequence of White's theorem derived above. Python and C# check the three direct finite lower bounds. [Lean source](FiniteOverlap.lean)

From the repository root, run the catalog checker to compile the proof, replay its declarations through Lean's kernel and audit their axioms.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck --json submissions/solutions/MATH-10332/artifacts/flash631-finite-values/FiniteOverlap.lean
```
