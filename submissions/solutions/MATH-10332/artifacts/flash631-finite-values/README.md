# Exact finite values of the Erdős minimum-overlap function

**The value at 42 is 17.** An explicit partition attains 17. Two integer matrix certificates and an exhaustive check of the remaining sign patterns exclude every partition attaining 16. This argument works directly on the 84 positions. Lean checks the upper witness. Python and C# check the finite lower bound. The other six values below use White’s published lower bound. [Proof and reproduction for order 42](order42/README.md)

For a balanced partition $A\sqcup B=\{1,\ldots,2n\}$, let $D(k)$ count the ordered pairs $(a,b)\in A\times B$ satisfying $a-b=k$. Define $M(n)$ as the least possible $\max_k D(k)$. The witnesses in [certificates.json](certificates.json) give the following exact finite values. Entries past the end of a published list can still follow from earlier entries. The third column gives that comparison explicitly.

| $n$ | $M(n)$ | Upper bound obtained from entries 1–33 using dilation and extension |
|---:|---:|---:|
| 35 | 14 | 15 |
| 37 | 15 | 16 |
| 38 | 15 | 16 |
| 43 | 17 | 19 |
| 48 | 19 | 20 |
| 53 | 21 | 23 |

The published OEIS table reaches $n=33$, with values at 31–33 contributed by Bert Dobbelaere. Its two propagation rules are $M(tn)\le tM(n)$ and $M(n+1)\le M(n)+1$. To compute the comparison column, start with the 33 tabulated values and use the better of the one-step extension bound and all bounds obtained from proper divisors, in increasing order. For comparison, $M(40)=16$ and $M(45)=18$ already follow by dilating the cases $20$ and $15$ respectively and applying the lower bound below. The table makes no claim about the first historical appearance of an individual word. [OEIS A393584, definition, contributors and formulas](https://oeis.org/A393584)

## Why each finite value is exact

Let $c=\lim_{s\to\infty}M(s)/s$. White's Theorem 1 gives $c\ge0.379005$. To apply it at a specified finite $n$, replace each letter of any balanced binary word by $t$ identical letters. Write a signed shift as $tk+j$ with $0\le j<t$. Its directed overlap in the expanded word is

$$
(t-j)D(k)+jD(k+1).
$$

Indeed, each original pair with difference $k$ contributes $t-j$ pairs of replicas and one with difference $k+1$ contributes $j$ pairs. This proves $M(tn)\le tM(n)$ for all $t$. Taking the limit along multiples of $n$ now gives $M(n)\ge nc$. Since $M(n)$ is an integer,

$$
M(n)\ge \left\lceil \frac{379005n}{1000000}\right\rceil .
$$

For each row that ceiling equals the stated value. In the accompanying word, position $i$ belongs to $A$ if its letter is one and to $B$ otherwise. The word has exactly $n$ letters of each kind. Explicit enumeration of its $n^2$ ordered pairs gives the matching upper bound. The optimization used to find the words plays no role in the proof. These values determine the finite minimization problems at the listed orders. They leave the limiting constant undetermined. [Ethan Patrick White, *Erdős’ minimum overlap problem*, Theorem 1](https://arxiv.org/abs/2201.05704) · [Jan Kristian Haugland, *The minimum overlap problem revisited*](https://arxiv.org/abs/1609.08000)

## Verification

Run `python -I -B verify_finite.py` from this directory with Python 3.10 or later. The program counts every ordered pair, computes all positive and negative shifts a second time with integer bit masks, and checks the ceiling using integer arithmetic. It reports all shifts attaining the maximum. The lower bound theorem is the external mathematical input. No optimization software or graph database is required.

[FiniteOverlap.lean](FiniteOverlap.lean) gives a second certificate using Lean 4.36.0 and its standard library. The theorem `pair_spec` characterizes list membership by the two vertex labels and their signed difference, and `distinct_pairs` proves that each ordered pair occurs once. The unconditional theorem `upper_table` checks all six balanced words. The theorem `exact_table` proves the minima given `WhiteFloor`, the finite implication of White's bound established above by dilation. There is no assertion in the Lean file that White's analytical theorem itself has been formalized.

The catalog checker compiled this file and independently replayed the kernel proof. Its audit of 40 declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. The local run used the checker without its optional sandbox.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck --json path/to/FiniteOverlap.lean
```
