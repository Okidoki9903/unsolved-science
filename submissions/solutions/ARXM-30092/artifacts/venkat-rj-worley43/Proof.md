# Which intervals can repeat in a Young–Fibonacci lattice?

Problem 43 of Dale Worley’s notebook asks whether the interval translation used by Liang and Sagan in Young’s lattice extends to the colored Young–Fibonacci lattices. In their construction, for each fixed gap $k$, shifting both endpoints by $n$ preserves the interval as a poset. We use this meaning of translation throughout. Comparing intervals for different gaps would already compare different heights in their example. [Problem 43](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-43) · [Liang and Sagan, Theorem 3.1](https://arxiv.org/abs/2408.02782)

**Theorem.** Fix a positive number $r$ of colors. Suppose $p_0<p_1<\cdots$ in the Young–Fibonacci lattice $Z(r)$ and, for every $n,k\ge0$, the intervals $[p_n,p_{n+k}]$ and $[p_0,p_k]$ are isomorphic. Then every one of these intervals is a chain. In fact, there is an integer $d\ge1$ such that every interval of gap $k$ contains exactly $dk+1$ elements. Every positive $d$ occurs.

Thus stationary intervals do exist, and their sizes are strictly log-concave. Branching cannot occur anywhere in such a family. The result concerns the infinite sequences in Problem 43. A finite run of isomorphic intervals may branch.

## The word model

The letters are a double $2$ and $r$ colored singletons. The rank is the sum of the letter weights. A downward cover deletes the leftmost singleton, or changes any double to the left of the first singleton into a singleton of any color. If there is no singleton, every double is eligible. These are Stanley’s rules for $Z(r)$. [Stanley, Differential Posets, Section 6](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf)

Write $t(w)$ for the number of doubles in $w$ and $h(w)$ for its number of *leading* doubles. Two observations will be used.

1. Moving down cannot increase $t$. If two comparable words have the same $t$, every step between them deletes the leftmost singleton. There is only one possible next deletion. Their interval is a chain.
2. A word with at least $s$ doubles dominates every word with at most $s$ letters. First delete all its singletons. Remove any excess doubles by converting the first double to a singleton and deleting it. To make a target of length $b\le s$, start with its $b$ remaining doubles. Create the target’s singletons, with their assigned colors, from right to left. Each conversion is legal because all letters farther left are still doubles.

## A rooted upper neighborhood detects a shift in rank

The number of upward covers of $w$ is
$$
u(w)=r(h(w)+1)+\mathbf{1}_{\{w\text{ has a singleton}\}}.
$$
One may insert any color into any of the $h(w)+1$ positions in or immediately after the initial run of doubles. One may also convert the leftmost singleton to a double if it exists. These choices give distinct words and exhaust the upward covers.

Let $G(q)$ be the greatest upward degree among all words at absolute rank $q$. For $m\ge0$,
$$
G(2m)=r(m+1),\qquad G(2m+1)=r(m+1)+1.
$$
At even rank the pure word of $m$ doubles attains the bound. A word with a singleton has at most $m-1$ leading doubles at that rank. At odd rank a word of $m$ doubles followed by one singleton attains the bound, and no word has more leading doubles.

Fix a root $w$ of rank $a$. Let $M_w(j)$ be the largest upward degree of any word at distance $j$ above $w$, where distance is the rank difference along increasing paths. For all sufficiently large $j$,
$$
M_w(j)=G(a+j).
$$
Indeed the maximizers just exhibited have $\lfloor(a+j)/2\rfloor$ doubles, eventually at least the number of letters of $w$. Observation 2 puts them above $w$. This statistic can be read from the rooted upper neighborhood through level $j+1$.

## Proof of the theorem

The nondecreasing integers $t(p_n)$ are either bounded or unbounded.

If they are bounded, they are eventually constant. Fix $k$ and take $n$ in the constant tail. Observation 1 makes $[p_n,p_{n+k}]$ a chain. The assumed isomorphism gives the same conclusion for $[p_0,p_k]$ and then for every shift.

Suppose instead that $t(p_n)$ is unbounded. By observation 2, every finite set of words lies below some $p_k$. Fix $j$. The upper neighborhoods of $p_0$ and $p_1$ through level $j+1$ are finite. Choose $k$ large enough that $p_k$ lies above every word in both neighborhoods. The gap-$k$ intervals $[p_0,p_k]$ and $[p_1,p_{k+1}]$ therefore contain the full respective neighborhoods through level $j+1$. An interval isomorphism preserves relative ranks and cover relations. It follows that $M_{p_0}(j)=M_{p_1}(j)$ for every $j$.

Write $a$ and $a+d$ for the ranks of $p_0$ and $p_1$, with $d>0$. The equality just proved would give $G(q)=G(q+d)$ for every sufficiently large integer $q$. That would make $G$ eventually periodic and bounded. Its displayed formula grows without bound. This rules out the unbounded case.

Every one-step interval has height $d$ by stationarity. Every gap-$k$ interval is a chain of height $dk$, hence has $dk+1$ elements. For existence choose one singleton color and let $p_n$ consist of $dn$ copies of it. Its lower covers simply delete one letter. For $k\ge1$, the log-concavity difference is exactly
$$
(dk+1)^2-(d(k-1)+1)(d(k+1)+1)=d^2.
$$
If repetitions are allowed in an increasing sequence, a single repeated adjacent term forces every adjacent interval to be a singleton. This gives the constant sequence separately.

## What this says about semidistributivity

The stationary families supply chain examples of the Liang–Sagan inequality. The ambient lattice fails both standard semidistributive laws. At any color count, the words $122,212,221$ (using the same singleton color) each cover $22$ and are each covered by $222$. Any two of these three have meet $22$ and join $222$ by their ranks. These five elements form a diamond sublattice and directly violate the two laws. For example, if $x,y,z$ are the three middle words then $x\vee y=x\vee z=222$ while $x\vee(y\wedge z)=x$. Other possible meanings of a weaker distributivity property would need a separate definition.

The argument uses Stanley’s word covers. The claim submitted for review is the rigidity of the infinite stationary families and its exact counting consequence. The accompanying finite replay builds edges directly from the downward covers and checks the ingredients on small colored words.
