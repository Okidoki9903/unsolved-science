# The optimal covering radius for rank doubling in the Young–Fibonacci graph

Dale Worley’s Problem 7 proposes a map that doubles ranks and places every word near an image word in the Hasse diagram. How near can the image come? On rank $2n$, some words are at least $(2/3-o(1))n$ steps from the image of **any** rank-doubling map. One explicit injection matches the bound within a constant number of moves at every rank and sends each cover to two upward steps. Even if one asks only about a uniformly random word, the fraction within $n/100$ steps of the image tends to zero exponentially. [Problem 7](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-7)

Fix a positive integer $r$. A word in $Z(r)$ consists of a double letter of weight two and $r$ singleton letters of weight one. Write $|w|$ for its rank, the total weight. Let $D$ be any function on words satisfying $|D(w)|=2|w|$. Distances below are shortest-path lengths in the undirected Hasse graph. The image includes words from **all** source ranks. We impose neither injectivity nor a condition on the distortion of distances.

## A suffix survives a limited number of moves

A downward step deletes the leftmost singleton or changes a double lying before all singletons into a singleton of any color. In reverse, a step inserts a singleton before the first singleton (including anywhere in the initial run of doubles), or changes the first singleton to a double. With no singletons, insertion is also possible at the end. [Stanley, *Differential Posets*, Section 6](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf)

Choose one singleton color $a$. Start at $a^{R+1}v$, with the occurrences in the displayed prefix marked. As long as a marked singleton remains, no step can edit a letter of the original suffix $v$ or insert a letter after its beginning. In fact every edit is at or before the first surviving marked singleton. A step can delete or convert at most one marked singleton. Thus every word at distance at most $R$ ends in $v$. This also holds for paths that leave the starting rank.

Let $A_j$ be the number of rank-$j$ words. Distinct suffixes of the same rank cannot both be suffixes of one word, since a proper suffix has smaller rank. For $R+1\le 2n$, the $A_{2n-R-1}$ rank-$2n$ words of the form $a^{R+1}v$ therefore have pairwise disjoint radius-$R$ balls. Any image word meeting one of these balls must have rank at most $2n+R$. Its source has rank at most $n+\lfloor R/2\rfloor$. Consequently the explicit inequality
$$
 A_{2n-R-1}>\sum_{j=0}^{n+\lfloor R/2\rfloor}A_j
$$
guarantees a target at distance greater than $R$ from the entire image. Indeed the difference of the two sides lower-bounds the number of uncovered targets in this particular collection.

Splitting words by first letter gives $A_0=1$, $A_1=r$ and $A_j=rA_{j-1}+A_{j-2}$. Set $\lambda=(r+\sqrt{r^2+4})/2>1$. The two characteristic roots are $\lambda$ and $-1/\lambda$, so $A_j=\Theta_r(\lambda^j)$ and $\sum_{j\le m} A_j=O_r(\lambda^m)$. Fix $0<c<2/3$ and choose $R=\lfloor cn\rfloor$. The exponents on the two sides differ by $(1-3c/2)n+O(1)$. The inequality holds for all sufficiently large $n$, uniformly over $D$. In particular,
$$
 \liminf_{n\to\infty} \frac{1}{n}
 \max_{|x|=2n} d(x,\operatorname{im}D)\ \ge\ \frac23.
$$
The coefficient is measured relative to the source rank $n$, or one third relative to the target rank $2n$.

## A single map attains the optimal constant

In fact the exponent count above gives a lower bound with constant additive error, uniformly in $r$. The recurrence and monotonicity give $A_{j+2}\ge2A_j$. Grouping the sum in pairs from its upper end yields $\sum_{j=0}^m A_j<4A_m$. Take $R=\lfloor2n/3\rfloor-3$ when this is nonnegative. The suffix rank $2n-R-1$ exceeds $m=n+\lfloor R/2\rfloor$ by at least four. Hence $A_{2n-R-1}\ge4A_m$, and the disjoint-ball test applies.

For an upper bound, fix a singleton color $a$. Represent the double letter by $B$. For every word $w$ of rank $k$ define
$$
 D_*(w)=a^{k\bmod 2} B^{\lfloor k/2\rfloor} w.
$$
This is a single injective map on all ranks. The added prefix has weight $k$. At fixed input rank it is identical for all words, and distinct input ranks have distinct output ranks.

For any rank-$2n$ target $x$, read from the right until the suffix $w$ first reaches weight $k\ge\lceil4n/3\rceil$. For $n=0$ take the empty suffix. Each letter weighs at most two, so $k\le\lceil4n/3\rceil+1$. Write $x=pw$. The number of letters of $p$ is at most its weight $2n-k$, which is at most $\lfloor k/2\rfloor$.

There is a downward path from $D_*(w)$ to $x$ that preserves $w$. Delete the initial $a$ if present. From the double prefix, remove any surplus doubles by converting the first to a singleton and deleting it. With exactly as many doubles as letters of $p$ left, form $p$ from right to left by converting the required doubles to the prescribed singleton colors. Every conversion is legal because all letters to its left are still doubles. The path is monotone, so its length is exactly $2k-2n$. In particular every target lies within $2\lceil4n/3\rceil+2-2n$ moves of this image.

Let $H_D(2n)=\max_{|x|=2n} d(x,\operatorname{im}D)$. The two constructions give
$$
 \lfloor2n/3\rfloor-2\ \le\ \inf_D H_D(2n)\ \le\ H_{D_*}(2n)
 \ \le\ 2\lceil4n/3\rceil+2-2n.
$$
The left inequality follows from integrality, and is trivial when its left side is nonpositive. Thus the optimal covering radius is $2n/3+O(1)$, with a single map attaining this order and coefficient simultaneously at every rank and for every color count. Relative to target rank, the exact asymptotic fraction is **one third**.

This map also sends every cover to an upward path of exactly two steps. If $u$ is covered by $v$ and $|u|=2m$, perform the original upward move under the prefix $B^m$, then insert $a$ at the front. For $|u|=2m+1$, first convert the leading $a$ to a double, then perform the original upward move under $B^{m+1}$. A prefix consisting only of doubles allows either upward move on the suffix. Consequently $D_*$ is 2-Lipschitz for the undirected graph distance. This statement alone supplies no inverse distance bound.

## A random target also misses the image

Now let $R=\lfloor n/100\rfloor$. An eligible center has at most $2n+R\le 3n$ letters. Each Hasse step is one insertion, deletion or substitution. On a path of at most $R$ steps, at most $R$ original letters are lost or changed and at most $R$ final letters are new or changed. The untouched original letters occur in the same order at the end. To specify an endpoint, delete $i\le R$ positions from the center, then insert $j\le R$ letters. Choose their positions in the final word and give their colors or double-letter symbol. Its length is determined by $i,j$, and a rank-$2n$ endpoint has at most $2n$ letters.

Writing $q=r+1$ for the alphabet size, one center can therefore cover at most
$$
 (R+1)^2\binom{3n}{R}^2 q^R
$$
rank-$2n$ words. This overcounts endpoints, which suffices for an upper bound. For positive $R$, use $\binom{3n}{R}\le(3en/R)^R$. The majorant is increasing for $0<R\le n/100$, so it is at most $(300e)^{n/100}<2^{n/10}$. The zero-radius case satisfies the same bound directly.

There are $O_r(\lambda^{n+R/2})$ eligible centers as above. Since $q\le\lambda^2$ and $\lambda\ge(1+\sqrt5)/2>\sqrt2$, the total covered is at most
$$
 O_r\!\left((n+1)^2\lambda^{(1+1/200+2/100+2/5)n}\right)
 = O_r\!\left((n+1)^2\lambda^{57n/40}\right).
$$
Dividing by $A_{2n}=\Theta_r(\lambda^{2n})$ gives a covered fraction at most $O_r((n+1)^2\lambda^{-23n/40})$. This applies to the uniform distribution on shapes. The notebook also proposes measures weighted by tableau counts, which this estimate does not address.

These obstructions rule out both bounded and sublinear covering distance for exact rank doubling in the proposed graph metric. Limit shapes under another scaling or metric remain open. The worst-case coefficient is sharp. The constant in the uniform-word estimate is only a sufficient radius.

The proof uses the word rules and counting. The accompanying finite check builds Hasse edges from the downward rules, traverses undirected neighborhoods across ranks, and checks the protected suffix and counting inequalities. Run `python3 check.py` in this directory.
