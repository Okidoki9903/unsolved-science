# Equal sums of the first three powers for four integers

Take two ordered quadruples x and y, with integer entries in [1,N]. Count the ordered pairs for which the sums of powers 1, 2 and 3 agree. Repeated entries are allowed. A pair is called diagonal when the two quadruples describe the same multiset. A quartet is symmetric about its mean if its least and greatest entries sum to the same value as its two middle entries.

## Finite results

Both programs give identical counts for every N from 1 through 256. At N=256 the count of non-diagonal ordered pairs is 857,901,312, including 247,320,000 whose quartets are asymmetric about their common mean. The primitive table contains 5,015 symmetric and 2,246 asymmetric pairs of width at most 255 after translation, positive integer dilation and interchange of sides are removed. Reflection is kept distinct when it gives a different normalized pair.

The first non-diagonal solution occurs at N=8. All solutions through N=22 have symmetric quartets. At N=23, the pair (1,10,12,23) and (3,5,16,22) has first three power sums (46,774,14896). The two mirror primitive pairs of width 22 contribute 2,304 ordered solutions at N=23. The finite table is a computational benchmark. Wooley's paper already established the cubic main conjecture. https://doi.org/10.1016/j.aim.2016.02.033

## Exact reduction

1. Sort each quartet and translate its minimum to zero. Every normalized shape is (0,a,b,c) with 0 <= a <= b <= c < N. Write s, p2 and p3 for its first three power sums. Shifting all entries by an integer preserves V=4p2-s², T=8p3-6s p2+s³ and s modulo 4. Conversely, if two shapes agree in these three keys, match their sums by a unique integer shift. At equal sums, equal V forces equal p2, and equal T then forces equal p3.
2. Two distinct quartets with equal moments cannot share an entry. Cancel a shared entry and apply Newton's identities to the first three power sums of the remaining triples. Their elementary symmetric polynomials coincide, so their monic cubics and multisets coincide. Thus exactly one side of a non-diagonal pair contains its global minimum. Translate this minimum to zero and divide by the greatest common divisor of all eight entries. There is a unique primitive pair with that orientation.
3. If the primitive width is w, a dilation d fits in [1,N] after exactly N-dw translations, for 1 <= d <= floor((N-1)/w). Count ordered solutions by multiplying each such placement by two for exchanging the sides and by the number of distinct permutations of each side, 4! divided by its repeated-entry factorials.
4. In centered coordinates with fourth entry -a-b-c, the cubic sum is -3(a+b)(a+c)(b+c). It vanishes precisely when the four values comprise two opposite pairs. Therefore T=0 detects symmetry exactly. The diagonal count follows by sorting multiplicity patterns 4, 3+1, 2+2, 2+1+1 and 1+1+1+1 and squaring the number of permutations of each multiset.

## Independent computation

`templates.cpp` examined 2,829,056 normalized shapes. `direct_count.cpp` independently examined all 183,181,376 nondecreasing quartets in [1,256], without translating or dividing by a gcd. For a fixed first sum it groups directly by the uncentered second and third sums. A pair contributes to each bound at least as large as its greatest entry. Both programs use integer arithmetic throughout.

`results/counts.csv` gives all 256 bounds, including diagonal and asymmetric counts. `results/independent_counts.csv` gives the direct tally. `results/primitive_templates.csv` gives the complete primitive pairs, multiplicities and widths. `verify.py` checks every pair, recomputes its contribution at every bound and directly enumerates all ordered quadruples for each N through 16.

Compile with any C++17 compiler. The commands below write outputs to a new or empty directory of your choice.

```sh
c++ -O2 -std=c++17 templates.cpp -o /tmp/cubic_templates
c++ -O2 -std=c++17 direct_count.cpp -o /tmp/cubic_direct
/tmp/cubic_templates 256 /tmp/counts.csv /tmp/primitive_templates.csv
/tmp/cubic_direct 256 /tmp/independent_counts.csv
python3 verify.py /tmp
```
