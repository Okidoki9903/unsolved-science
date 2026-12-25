# Most likely unordered critical beta-splitting trees

Let $M_n$ be the largest probability of any rooted binary tree shape with $n$ leaves under critical beta-splitting. Leaf labels, edge lengths and left–right order are forgotten. The exponential rate exists and satisfies

$$0.48584\ \le\ \lim_{n\to\infty}M_n^{1/n}\ \le\ 0.48610.$$

A finite recursion produces a maximizing shape, with its exact probability, at any specified number of leaves. The accompanying certificate lists one such shape for each $1\le n\le64$ and verifies the exponential bracket using integer inequalities through 6,000 leaves. At seven leaves a maximizer joins a three-leaf tree to the four-leaf caterpillar. At eight leaves it joins a three-leaf tree to the five-leaf caterpillar.

Brandenberger, Chin and Mossel identify the most likely *ordered* shape and the least likely unordered shape. They leave the most likely unordered shape undescribed. Their Lemma 2.3 bounds its exponential scale using the ordered extremum and the number of orientations. Here we optimize the actual probability of an unordered shape. This is distinct from the probability that two independent trees match, which sums the squared probabilities of all shapes. [Primary extremal question and Lemmas 2.1–2.4](https://arxiv.org/html/2609.24973v1#S2) · [Model and original fringe questions](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Independent-tree collision PR](https://github.com/Okidoki9903/unsolved-science/pull/2311)

## Exact finite algorithm

Write $H_k=\sum_{j=1}^k1/j$ and $q(n,i)=n/[2H_{n-1}i(n-i)]$. If a root joins unordered child shapes $s,t$ of sizes $i,j$ with $i+j=n$, its probability is

$$q(n,i)\,p_i(s)p_j(t)\,(2-\mathbf1_{s=t}).$$

This follows by summing the two possible orientations of different children, with one orientation when the children coincide. Even when $i=j$, distinct child shapes can be better than joining the highest-probability shape to itself.

Fix a maximum requested size $B$. At each $n\le B$ keep the $K_n=1+\lfloor\log_2(B/n)\rfloor$ highest-probability **distinct shapes**, or all shapes if there are fewer. Among ties keep any needed number of distinct witnesses. Start at the one leaf and process sizes in increasing order. Enumerate each split $i\le j$ and all pairs in the two stored child lists. For an equal size split use pairs of indices $a\le b$, including the diagonal. Apply the root formula and retain the best $K_n$.

To prove sufficiency, consider the best $k$ parents at a fixed split. For unequal sizes, an excluded child ranked beyond $k$ can be replaced by each of the best $k$ children of that size. These are $k$ distinct parents with probability at least as large when the other child is fixed. If both children are excluded, fix a best child on one side and use the first $k$ on the other. Thus $k$ children per size suffice. For an equal split, children of ranks $1,\ldots,k+1$ suffice. The $k$ distinct off-diagonal pairs $(1,2),\ldots,(1,k+1)$ all match or exceed the probability of any pair containing a rank above $k+1$, even a diagonal pair at that rank. If fewer child shapes exist the list is exhaustive. Splits with different sizes cannot duplicate a parent shape. Finally $K_i,K_j\ge K_n$ and $K_{n/2}\ge K_n+1$ when $n$ is even, so induction gives the desired top list at every size. The loops construct at most $O(B^2(1+\log B)^2)$ candidate pairs across all sizes, apart from the cost of representing trees, exact arithmetic and ordering candidates. Full shape enumeration grows exponentially.

The certificate stores one maximizing tree in parenthesized binary notation with the leaf denoted by x. For example at $n=4$ the caterpillar has probability $8/11$. The file contains one witness per size, without a claim of uniqueness.

## Existence of the rate

For every $i+j=n$, joining maximizing children gives $M_n\ge q(n,i)M_iM_j$. Since $q(n,i)\ge1/(2nH_{n-1})$, $-\log M_n$ satisfies a near-subadditive inequality with error $\phi(n)=\log(2nH_{n-1})$ for $n\ge2$. Its nondecreasing error has $\sum_{n\ge2}\phi(n)/n^2<\infty$. The de Bruijn–Erdős theorem gives the limit of $(-\log M_n)/n$ as in the earlier collision argument. The all-size bounds below put the resulting rate strictly between zero and one. [Near-subadditivity theorem](https://arxiv.org/abs/1810.11723) · [Use of the theorem for the separate collision statistic](https://github.com/rpinho/unsolved-science/blob/7418a175ba7f634db9b97fe13236d500403caa59/submissions/solutions/ARXB-30006/artifacts/rpinho-same-shape-probability/proof.md)

## Upper certificate

For a trial rate $r>0$ set $b_n=M_n/(n r^n)$. All these numbers are positive. The root formula gives

$$
\max_{1\le i<n/2} b_i b_{n-i}
\ \le H_{n-1}b_n\ \le
\max_{1\le i\le n/2} b_i b_{n-i}
\qquad(n\ge3).
$$

The lower bound uses only unequal sizes. The upper bound uses $2q(n,i)$ for *every* pair, including equal shapes. Let $N=6000$ and $r=0.48610$. Exact prefix values followed by outward integer recursion yield an $A<8.143$ with $\max_{i\le N} b_i\le A$ and $H_{N-1}-A>1.134$. If all smaller $b_i\le A$, the displayed upper bound gives $H_{n-1}b_n\le A^2\le H_{n-1}A$ for $n>N$. Strong induction bounds every $b_n$. Thus $M_n\le A n r^n$ and the rate is at most $r$.

## Lower certificate

For $r=0.48584$, the lower recursion gives $b_N-4(H_{N-1}+1)>1.691$. To see why this one size suffices, join two copies of any maximizing $k$-leaf tree. Its doubled tree has probability at least $M_k^2/[k H_{2k-1}]$. Put $k=2^{j-1}N$ and iterate. Pairing each newly added harmonic block with its smallest index gives $H_{2t-1}\le H_{t-1}+1$, so

$$2^{j-1}N H_{2^j N-1}\le 4^{j-1}N(H_{N-1}+1),\qquad j\ge1.$$

Taking $2^jN$th roots in the iterated lower bound and passing to the limit gives
$\lim M_n^{1/n}\ge[M_N/(4N(H_{N-1}+1))]^{1/N}$. Indeed the geometric weights obey $\sum_{j\ge1}2^{-j}=\sum_{j\ge1}(j-1)2^{-j}=1$. The certified inequality $b_N>4(H_{N-1}+1)$ proves the lower rate bound.

## Reproduce and limitations

Run the following commands from the artifact directory with standard-library Python.

~~~sh
python certify.py > replay.json
cmp replay.json certificate.json
~~~

To request an exact maximizing witness at another size, use the same script with the option --leaves followed by the desired number. Exact rational arithmetic and tree storage limit practical sizes. The default certificate checks every retained prefix witness against the exact root formula. Through fourteen leaves it independently enumerates both orientations and groups them by the unordered shape, then compares every retained rank. For larger sizes, it seeds both recurrences through 64 with exact rational values. On a grid $10^{-16}$, an upper step rounds both positive factors up and the harmonic denominator down, then rounds division up. The lower step reverses those choices and discards equal-size splits. Integer maxima preserve the comparisons. The exact margins accompany the finite witnesses in the JSON.

From the repository root with Lean 4.36.0 on PATH, run

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-most-likely-unordered/Maximum.lean
~~~

Lean proves the upper propagation from a bounded prefix and a valid splitting bound. The identification of the recursion with shape probabilities, lower doubling argument and finite arithmetic receive separate checks in the text and code. An intrinsic all-size structural description of the maximizing topology and the exact value of its rate remain open here.
