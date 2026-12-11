# A bound through the last iterated logarithm

The estimates for each fixed number of logarithms can be combined into a single bound. Let $L_0(x)=x$ and $L_{i+1}(x)=\log_2 L_i(x)$. For $x\ge1$ stop at the first $m=m(x)$ with $L_m(x)\le2$. Define

$$
P(x)=\prod_{i=0}^{m(x)}L_i(x).
$$

Let $r$ be any bounded-below, unbounded-above integer sequence realized by a sequentially differential distributive lattice of unbounded rank. Let $a$ be the particular sequence in the [slow construction](slow.md). There are constants $c_r>0$ and $C>0$ such that for all sufficiently large integers $n$,

$$
\min(r_n,\Delta r_n)\ge \frac{c_r\,2^n}{128^{m(n)}P(n)},
\qquad
a_n\le \frac{C\,512^{m(n)}2^n}{P(n)}.
$$

In particular every such sequence satisfies

$$
\log_2 r_n\ge n-\sum_{i=1}^{m(n)+1}L_i(n)-7m(n)-O_r(1).
$$

For the constructed sequence the absolute error about the same centre is at most $9m(n)+O(1)$. The threshold and constant in the lower estimate can depend on the sequence. These bounds leave a factor exponential in the number of logarithms taken.

## Controlling a change of argument

The product is $P(x)=x$ on $[1,2]$ and $P(x)=xP(\log_2 x)$ above 2. It is continuous and increasing. At 2 this uses $P(1)=1$ and continuity then propagates to each subsequent breakpoint. Away from the breakpoints let $E(x)=xP'(x)/P(x)$. It is 1 on $(1,2)$ and above 2 satisfies

$$
E(x)=1+\frac{E(\log_2 x)}{\ln x}.
$$

On $(2,4)$ this is at most $1+1/\ln2<4$. For $x\ge4$ the induction step uses $1+4/\ln4<4$. Integrating on the finitely many smooth intervals between positive arguments gives $P(2x)\le16P(x)$ for $x\ge1$.

Consider any descent of integer indices in which each step from a sufficiently large $x$ goes to an index at most $2\log_2 x$. Stop upon reaching a fixed initial interval $[1,N]$, with $N\ge16$. This takes at most $m(n)$ steps from $n$. In fact, after $i$ steps the index, if reached, is at most $4L_i(n)$ as long as $L_i(n)\ge2$. For the induction step use $2\log_2(4L_i)=4+2L_{i+1}\le4L_{i+1}$ when $L_{i+1}\ge2$. At $i=m(n)-1$ one has $2<L_i(n)\le4$ whenever $n>2$. Thus this last index is already at most 16.

## Lower estimate

Put $e(n)=2^{-n}\min(r_n,\Delta r_n)$. By [the lower-bound proof, Section 4](growth.md), both terms inside the minimum are eventually positive and at least $2^{n-O(\sqrt n)}$. For a large $n$ take the first $s$ on this positive tail with $\Delta r_s\ge n$. Then $s\to\infty$, $s-1\le2\log_2 n$ eventually and $\Delta r_{s-1}<n$. Equation (6) of that proof gives

$$
e(n)\ge2^{-s-2}\ge\frac{e(s-1)}{8n}.
$$

Since $P(s-1)\le16P(\log_2 n)$, it follows that $e(n)P(n)\ge e(s-1)P(s-1)/128$. Choose the stopping threshold sufficiently large that the step is valid above it and any step lands within the positive tail. The minimum of $e(v)P(v)$ on the finite positive stopping interval is strictly positive. Iteration proves the first estimate.

## Upper estimate

Write $p(n)=2^{-n}a_n$. Take the least $s$ with $a_s+2s\ge n/8$. The slow construction gives $a_s\le2^s$, and the preceding lower estimate, or already the square-root estimate, applies since this is a strictly increasing realizable sequence. Consequently

$$
\tfrac12\log_2 n\le s\le 2\log_2 n,\qquad a_s\ge n/16
$$

for sufficiently large $n$. Indeed the defining inequality implies $2^s+2s\ge n/8$, and the square-root estimate at $\lfloor2\log_2 n\rfloor$ ensures this index suffices. Now use [the stopped-walk estimate (3)](slow.md). The exponentially small error is at most $2^{-s}$ eventually, giving

$$
p(n)\le2\cdot 2^{-s}\le \frac{32p(s)}{n}.
$$

Since $P(\log_2 n)\le16P(s)$, this yields $p(n)P(n)\le512p(s)P(s)$. Iteration proves the second estimate. Finally $\log_2 P(n)=\sum_{i=1}^{m(n)+1}L_i(n)$, which gives the logarithmic statements.
