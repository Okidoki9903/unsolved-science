# Independent MATH-10390.M1 census: no primitive Beal solutions with \(C^z \le 10^{18}\)

This is an **independent replication** of the already-merged MATH-10390.M1 height census by NOELOO6 ([PR #653](https://github.com/Okidoki9903/unsolved-science/pull/653)). The code was written from scratch and is not a copy of that implementation. It reproduces the same bound, the same 1,787 triples, and the same SHA-256 digest.

**This does not extend the merged bound.** It does not claim a new record.

## Result

For positive integers \(A,B,C\) and exponents \(x,y,z \ge 3\), every solution of \(A^x + B^y = C^z \le 10^{18}\) has \(\gcd(A,B,C) > 1\). There are **zero primitive counterexamples** in this range.

| Quantity | Count |
| --- | ---: |
| Distinct power values (exponent \(\ge 3\)), including 1 | 1,036,002 |
| Cubes | 1,000,000 |
| Other powers | 36,002 |
| Additive triples with \(a \le b\) and \(a+b=c\) | 1,787 |
| with exactly one non-cube | 1,603 |
| with exactly two non-cubes | 93 |
| with three non-cubes | 91 |
| Primitive triples | 0 |
| Runtime (this box, Python 3.13.5, 8-core Xeon) | 382.6 s |

SHA-256 of the lexicographically sorted triples, each encoded as the ASCII line `a,b,c\n`:

```
072213a06df36027ba498780c4a2eccefcfca9adda92cd090d46f1bf4b8741e0
```

This digest matches the merged census byte-for-byte. The triple list is in [triples.txt](triples.txt); machine-readable counts and timings are in [result.json](result.json); the full command log is in [run.log](run.log).

Known non-primitive identities used as sanity checks (gcd-filtering off must find them; gcd-filtering on must report zero primitives):

- \(2^3 + 2^3 = 2^4\) \(\to\) `8,8,16`
- \(3^3 + 6^3 = 3^5\) \(\to\) `27,216,243`

## Bound, honestly compared with earlier searches

The declared bound is a **height** bound: every term is at most \(10^{18}\). For bases \(\ge 2\) this allows exponents up to 59 (\(2^{59} \le 10^{18} < 2^{60}\)). The value 1 is a cube.

This is the **same height** as the merged M1 census, not a larger one.

It is **smaller, as a height, than Durango Bill Butler's** published tables, which go far beyond \(10^{18}\) (Butler reports searches up to \(C^z \le 10^{28}\), and a restricted search with at least one of \(x,y \ge 5\) up to \(10^{30}\)). Butler also counts *representations* (the same integer with several exponents is several "XY terms"), so his solution counts are not directly comparable to this unique-value census. At height \(10^{18}\) he lists 1,037,553 XY terms and 2,850 solutions; this census lists 1,036,002 distinct values and 1,787 unique additive triples.

It is also **not a substitute for the Norvig / Jarnicki–Konerding base–exponent boxes**:

- Norvig (2015/2017): no counterexample with each of \(x,y,z \le 7\) and each of \(A,B,C \le 250{,}000\), or with each of \(x,y,z \le 100\) and each of \(A,B,C \le 10{,}000\). ([norvig.com/beal.html](https://norvig.com/beal.html))
- Jarnicki and Konerding, as reported by Norvig: no counterexample with \(A,B \le 200{,}000\) and \(x,y \le 5{,}000\).

Those boxes include numbers with \(C^z \gg 10^{18}\) (for example \(2^{5000}\)). This search does **not** cover that region. In the other direction, this search covers **all bases** whose powers fit under \(10^{18}\), including bases larger than 200,000, which those boxes exclude.

The AMS Beal Prize remains a prize for a proof or a counterexample of the unrestricted conjecture. A finite census is not a proof.

## Algorithm (complete for \(C^z \le H\))

1. Enumerate the set \(P\) of all perfect powers with exponent at least 3 and value at most \(H\), using only integer roots. Each integer is stored once.
2. **Three cubes.** There are none, by Fermat's Last Theorem for exponent 3. Validation runs at \(H = 10^6\) and \(H = 10^9\) also re-check this with a direct all-pairs sweep of every element of \(P\), not only cubes.
3. **Exactly one non-cube** \(v\). Recover every writing of \(v\) as a sum or difference of two positive cubes from the divisor identity \((s-r)^2 = (4(v/d)-d^2)/3\) or \((s+r)^2 = (4(v/d)-d^2)/3\).
4. **Two or three non-cubes.** Every pair of non-cubes \(u \le v\) is tested for \(u+v \in P\) and for \(v-u \in P\). Membership uses modular hashing over five primes (\(2^{61}-1\), \(2^{31}-1\), \(10^9+7\), \(998244353\), \(10^9+9\)), and every modular hit is confirmed with exact Python integers. In the production run there were 1,251,022,363 lookups, 342 modular hits, 342 exact confirmations, and **zero false positives**.

Primitivity: a prime divides a power \(A^x\) if and only if it divides the base \(A\). Since \(c=a+b\), the three bases share a prime if and only if \(\gcd(a,b)>1\). Every recorded identity is checked.

## Reproduction

Python 3.10+ , standard library only.

```sh
python3 beal_search.py --self-test-only
python3 beal_search.py 1000000000000000000 --no-self-test --result-json result.json --triples-out triples.txt
```

Self-tests (must pass before the production height is trusted):

- At \(H=10^3, 10^6, 10^9\), the known identities above are present and the primitive count is 0.
- At \(H=10^6\) and \(H=10^9\), the case-split search equals a direct all-pairs sweep of \(P\). At \(10^9\) both methods find 68 triples, which also matches the counts published with the merged census.

## References

- Merged MATH-10390.M1 census: [PR #653](https://github.com/Okidoki9903/unsolved-science/pull/653), handle NOELOO6
- Peter Norvig, [Beal's Conjecture Revisited](https://norvig.com/beal.html)
- Bill Butler (Durango Bill), [Beal's Conjecture](http://www.durangobill.com/BealsConjecture.html)
- AMS, [Beal Prize](https://www.ams.org/profession/prizes-awards/ams-supported/beal-conjecture)
