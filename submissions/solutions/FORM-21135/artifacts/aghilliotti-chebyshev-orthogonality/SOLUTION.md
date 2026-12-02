# FORM-21135 · Problem 5.3

Problem 5.3 asks whether every norm on the complex polynomial space has a compactly supported probability measure making its monic Chebyshev polynomials orthogonal. A Chebyshev polynomial of degree $n$ minimizes the norm among monic polynomials of that degree. [Baran et al., §5, p. 165](https://drna.padovauniversitypress.it/system/files/papers/BaranCiezEgginkKowalskaNagyPierzcha%25C5%2582a_DRNA2017.pdf)

The answer is negative. On $\mathbb C[z]$, set

$$
 q\Bigl(\sum_{j\ge0}a_j z^j\Bigr)=|a_0+a_1+a_2|+\sum_{j\ge1}|a_j|.
$$

This is the coefficient $\ell^1$ norm in the monic basis $T_0=1$, $T_1=z-1$, $T_2=z^2-1$ and $T_n=z^n$ for $n\ge3$. In degree $n$, the coefficient of $T_n$ in a monic polynomial is $1$. The sum of the moduli of its remaining coefficients vanishes precisely for $T_n$. Thus every degree has a unique minimizer and $t(q)=1$.

Suppose a compactly supported probability measure $\mu$ made the positive-degree minimizers pairwise orthogonal for the inner product $\int P\overline Q\,d\mu$. Choose $R>0$ large enough that $|z|\le R$ on its support and write $t=|z|^2/R^2$. For any fixed $k\ge1$, orthogonality of the monomials $T_{k+j}$ and $T_j$ gives $\int z^k t^j\,d\mu=0$ for every $j\ge3$.

We can descend in the exponent $j$. If $\int z^k t^j\,d\mu=0$ for all $j>m$, the binomial theorem gives

$$
 \int z^k t^m (1-t)^N\,d\mu=\int z^k t^m\,d\mu
$$

for every $N\ge0$. The integrand tends pointwise to zero. At $z=0$ the initial factor vanishes, and at each remaining point $0<t\le1$. Its absolute value is bounded by $R^k$. Dominated convergence then gives $\int z^k t^m\,d\mu=0$. Applying this argument for $m=2,1,0$ proves that all these moments vanish.

In particular, $\int z\,d\mu=\int z^2\,d\mu=\int z|z|^2\,d\mu=0$. As $\mu$ is a probability measure, this gives

$$
 \int T_2\overline{T_1}\,d\mu
 = \int (z|z|^2-z^2-\overline z+1)\,d\mu
 = 1 .
$$

This contradicts orthogonality of $T_2$ and $T_1$.

The example also satisfies the V.Markov inequality in §5 with exponent $1$. Write $\|P\|_1=\sum_j|a_j|$. Both $q(P)\le2\|P\|_1$ and $\|P\|_1\le2q(P)$ follow from the triangle inequality. For $\deg P\le n$ and $1\le k\le n$, differentiation in the monomial basis gives

$$
 \frac{q(P^{(k)})}{k!}
 \le4\binom nkq(P)
 \le4^k\frac{n^k}{k!}q(P).
$$

The Lean artifact verifies the norm axioms, all unique monic minimizers and the measure obstruction. It uses a recurrence for the integrals of $z^kt^m(1-t)^N$ to formalize the descent.
