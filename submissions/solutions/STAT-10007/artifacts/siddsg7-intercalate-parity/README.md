# Intercalate counts and parity in small Latin squares

This contribution computes the exact joint distribution of the number of intercalates and the numbers of odd rows, columns, and symbols for uniform labeled Latin squares of orders 3 through 8. An intercalate is a 2×2 Latin subsquare. Each row, column, or symbol induces a permutation of the other two coordinate sets. Its parity is the sign of that permutation.

Recent work shows that the unconditional joint parity-count law converges in total variation to independent fair binomials conditioned on the compulsory parity identity. This enumeration measures how filtering squares by intercalate count affects that approximation at these orders. It gives a benchmark for experimental-design randomization procedures that restrict available 2×2 trades. [Kwan, Petrova and Sawhney, Theorem 1.3](https://arxiv.org/abs/2509.13125), [Greenhill et al. on prescribed parities](https://arxiv.org/abs/2610.13487)

## Exact results

Here $I$ is the number of intercalates and $X=(R,C,S)$ counts odd rows, columns, and symbols. The reference law is three independent $\operatorname{Bin}(n,1/2)$ variables conditioned on $R+C+S\equiv\binom{n}{2}\pmod 2$.

| Order | Reduced squares represented | TV from reference law | TV between joint $(I,X)$ law and product of its marginals | Probability of all even rows |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 0.984375 | 0 | 1/2 |
| 4 | 4 | 0.892578 | 0.375000 | 1/8 |
| 5 | 56 | 0.969238 | 0.191327 | 3/56 |
| 6 | 9,408 | 0.352145 | 0.770724 | 13/784 |
| 7 | 16,942,080 | 0.080309 | 0.354915 | 1,061/141,184 |
| 8 | 535,281,401,856 | 0.009569 | 0.031319 | 694,367/174,245,248 |

- At order 8 the reference law is close unconditionally. In the $I=0$ stratum its total variation distance from the conditional law is **902,801/1,048,576 = 0.860978**. The conditional support is $(4,4,4)$ and the six distinct permutations of $(2,4,4)$ and $(6,4,4)$. All even rows are impossible there. The stratum constitutes **1,365/348,490,496** of order-8 squares.
- At order 7, an odd intercalate count occurs with probability **21,021/88,240**. In that event, every one of the three coordinate sets has both odd and even permutations. The probability of all even rows is **25/148** when $I=0$ and **1,061/141,184** unconditionally.
- The full table gives exact integer weights. For an order $n$, divide a weight by four times the corresponding reduced-square count to get its probability. For a fixed intercalate count, divide by the sum of weights for that count. The diagnostics file gives exact rational distances and probabilities for every nonempty stratum.

## Checks from row-pair cycle types

The relative permutation of two rows is a derangement. Its 2-cycles are exactly the intercalates in that row pair, and its sign is the product of the two row signs. The same reasoning applies with the roles of rows, columns, and symbols permuted. [Cavenagh, Greenhill and Wanless on relative row cycles](https://doi.org/10.1002/rsa.20216)

- At order 4, the relative permutation is either a 4-cycle with odd sign and no intercalates or two 2-cycles with even sign and two intercalates. Consequently $I=2[6-R(4-R)]$.
- At order 5, the relative permutation is either a 5-cycle with even sign and no intercalates or a 3-cycle and a 2-cycle with odd sign and one intercalate. Consequently $I=R(5-R)$.
- At order 7, the even derangements have cycle lengths $7$ or $3,2,2$. If all the row signs agree, every row pair contributes zero or two intercalates and $I$ is even. Thus an odd $I$ excludes homogeneous parity in each coordinate set.

## Restoring the uniform labeled distribution

For orders 3 through 7 the published reduced catalog can be counted directly. Every reduced square has the same $n!(n-1)!$ labeled extensions if the column labels and first row index are kept fixed while the symbols and the remaining rows are relabeled. To see uniqueness, normalize a labeled square by relabeling its symbols so that row 0 is the identity and then putting rows 1 through $n-1$ in first-column order. For $n\ge 3$, the two normalizing permutations each have even and odd parity equally often. Their effect on $(R,C,S)$ is to complement no counts or one of the three pairs of counts, each with weight $1/4$. The intercalate count is unchanged. The same four-way average applies to an isotopy representative, since uniform row, column, and symbol relabeling produces all labeled members of that orbit with equal multiplicity.

For orders 7 and 8 we also count by published isotopy representatives. The orbit of a square with $a$ autotopisms has $(n!)^3/a$ labeled squares. Its mass in reduced-square units is $n\,n!/a$. Write $L_r$ for the symbol permutation in row $r$. Choose two anchor rows $r,t$ and enumerate their possible images $r',t'$. A symbol map $\gamma$ must conjugate $L_t L_r^{-1}$ to $L_{t'}L_{r'}^{-1}$. The program lists all such maps by matching equal-length cycles and trying each rotation. The image of the first anchor row fixes the column map $\beta=L_{r'}^{-1}\gamma L_r$. Column zero forces the image of every row. Checking the remaining cells determines which candidates are autotopisms. Candidate filters use invariants of relative row cycle types. [McKay's datasets](https://users.cecs.anu.edu.au/~bdm/data/latin.html), [McKay and Wanless on enumeration](https://doi.org/10.1007/s00026-005-0261-7)

The two order-7 methods agree for every joint cell after restoring the labeled measure. At order 8, the 1,676,267 representatives give the known total of 535,281,401,856 reduced squares. The stabilizer histogram in the full catalog, with the trivial groups removed, also agrees exactly with that from McKay's separate list of 31,833 nontrivial classes. Independently, direct enumeration of row permutations and one column image across all six coordinate permutations of the three intercalate-free order-8 main-class representatives gives autoparatopism orders 3, 2, and 4. Their reduced weights are 645,120, 967,680, and 483,840. The first two representatives have parity-count triple $(4,4,4)$. The third has $(4,4,2)$ after permuting axes. This independently gives the reported order-8 $I=0$ stratum. [Intercalate-free order-8 representatives](https://users.cecs.anu.edu.au/~bdm/data/latinN2_mc8.txt)

## Reproduction

Run these commands in the artifact directory with C++17, Python 3, curl, gzip, and a shell supporting pipefail. The compressed inputs require about 123 MB of download.

~~~sh
set -o pipefail
mkdir -p raw replay
c++ -O3 -std=c++17 count.cpp -o raw/count
for name in reduced3.txt reduced4.txt reduced5.txt reduced6.txt \
            reduced7a.txt.gz reduced7b.txt.gz reduced7c.txt.gz \
            latin_is7.txt latin_is8.txt.gz; do
    curl -fLsS "https://users.cecs.anu.edu.au/~bdm/data/$name" -o "raw/$name"
done
(cd raw && shasum -a 256 -c ../source-sha256.txt)
for n in 3 4 5 6; do
    raw/count "$n" reduced < "raw/reduced$n.txt" > "raw/reduced$n.csv"
done
gzip -dc raw/reduced7a.txt.gz raw/reduced7b.txt.gz raw/reduced7c.txt.gz \
    | raw/count 7 reduced > raw/reduced7.csv
raw/count 7 isotopy < raw/latin_is7.txt > raw/iso7.csv
gzip -dc raw/latin_is8.txt.gz | raw/count 8 isotopy > raw/iso8.csv
python3 summarize.py raw replay
diff -u joint-distribution.csv replay/joint-distribution.csv
diff -u diagnostics.json replay/diagnostics.json
~~~

The enumeration and weighting are exact at the six tested orders. The conditional distances describe finite-order behavior.
