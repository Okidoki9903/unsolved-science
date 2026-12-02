# The De Koninck–Kátai diagonal question has a negative answer

**Source.** J.-M. De Koninck and I. Kátai, *On an open question regarding generalized number systems in Euclidean spaces*, Annales Univ. Sci. Budapest., Sect. Comp. 52 (2021) 93–96, doi:10.71352/ac.52.093. We read the full text (four pages).

**Update (after an internal referee pass).** The answer is negative for *every* diagonal $M$ with $k\ge 2$, not only for matrices that fail the escape condition (E) of §5. *Fibred digit sets* give this: pick $i$, an integer $g\ge 2$ coprime to $m_i$, a complete residue system $B\ni 0$ modulo $M'=\mathrm{diag}(m_l: l\ne i)$ with (GCD), and offsets $x_b\in m_i\mathbb Z$ with $x_0=0$ and $\gcd(g,x_b)=1$, and put $A=\{\iota(x_b+gj,\,b): b\in B,\ 0\le j<|m_i|\}$. Then $A$ is a complete residue system containing $0$ that satisfies (GCD), every fibre of $H$ over $H(B,M')$ is a translate of $g\cdot H(\{0,\dots,|m_i|-1\},m_i)$ (an interval of length $g$), and so $\lambda(H)=g\,\lambda(H(B,M'))\ge g$. Under (E) such $A$ are even primitive. Example: $M=\mathrm{diag}(2,3)$, $A=\{(0,0),(0,2),(0,4),(1,3),(1,5),(1,7)\}$ has $\lambda(H)=2$. Hence, for diagonal $M$ as in the paper, (GCD) is sufficient **if and only if $k=1$**. Full proofs: `preprint/main.pdf`, Theorem 1.2, Section 7 and Corollary 7.3. `preprint/verify.py` checks the fibred examples too. **§5's description of the escape case as open is superseded.** The diag(2,5) example and everything else below are unchanged.

**Answer: No.** Take
$$M=\mathrm{diag}(2,5),\qquad A=\{(b,b):\ 0\le b\le 9\}.$$
This pair satisfies every hypothesis of the paper and the coordinate-gcd condition, but it is not a just touching covering system (JTCS). More precisely, $\lambda(H)=3$. Every point of $\mathbb R^2$ lies in at least three of the translates $H+n$, $n\in\mathbb Z^2$, and almost every point lies in exactly three.

**Files** (all in ``):
* `solution.md`: this note;
* `DeKoninckKatai.lean`: a Lean 4 proof (core only) of the arithmetic in Section 2;
* `verify.py`: a standard-library Python script, with its output in `verify_output.txt`.

---

## 1. The question, as posed in the paper

**Standing hypotheses (paper, §2).** Quoted verbatim:

> Fix $k$ and let $M$ be a $k\times k$ matrix with integer elements. Assume that $M$ has $k$ distinct eigenvalues $\lambda_1,\lambda_2,\dots,\lambda_k$ such that $|\lambda_1|>|\lambda_2|>\dots>|\lambda_k|>1$. Let $L:=M\mathbb Z^k$. […] Let $t$ stand for the order of $\mathbb Z^k/L$, so that $t=|\det M|$. […] choose an arbitrary element $a_j\in A_j$ such that the vector $a_0$ is the zero vector […] $A:=\{a_0,a_1,\dots,a_{t-1}\}$, so that $A$ is a $k$-dimensional complete residue system modulo $M$.

The paper then defines
$$H:=\Big\{\sum_{\nu\ge1}M^{-\nu}c_\nu:\ c_\nu\in A\Big\},\qquad \Gamma_\ell:=\Big\{\sum_{\nu=0}^{\ell}M^{\nu}d_\nu:\ d_\nu\in A\Big\},\qquad \Gamma:=\bigcup_{\ell\ge0}\Gamma_\ell .$$

> We will say that $(A,M)$ is just touching covering system (JTCS) if $\lambda(H+n_1\cap H+n_2)=0$ for all $n_1,n_2\in\mathbb Z^k$, $n_1\ne n_2$.
>
> In [3], it was proved that $(A,M)$ is a JTCS if and only if $\Gamma-\Gamma=\mathbb Z^k$, that is if every $n\in\mathbb Z^k$ can be written as $n=\sum_{j=0}^{h}M^jd_j$ (2.1), where the $d_j$'s belong to the set $B=A-A$.

Here $\lambda$ is Lebesgue measure, and [3] is K.-H. Indlekofer, I. Kátai and P. Racskó, *Some remarks on generalized number systems*, Acta Sci. Math. (Szeged) 57 (1993) 543–553. We call this criterion **(IKR)**.

**The diagonal question (paper, §2).**

> Let us consider the special case where $M=\mathrm{diag}(m_1,\dots,m_k)$ […]. Let $t=|m_1\cdots m_k|$ and assume that $|m_j|>1$ for $j=1,\dots,k$. Let $A=\{a_0=0,a_1,\dots,a_{t-1}\}$ be the complete residue system modulo $t$. If $(A,M)$ is a JTCS, […] then
> $$\mathrm{GCD}\big(a^{(j)}_1,\dots,a^{(j)}_{t-1}\big)=1\qquad\text{for each } j=1,\dots,k.$$
> The question is: Is this condition sufficient?

We call the displayed condition **(GCD)**. Three remarks on reading the question:

* The eigenvalues of $\mathrm{diag}(m_1,\dots,m_k)$ are $m_1,\dots,m_k$. So the standing hypothesis requires $|m_1|,\dots,|m_k|$ to be **pairwise distinct** and $>1$. Scalar matrices $mI_k$ ($k\ge2$) are excluded.
* We read "complete residue system modulo $t$" as "modulo $M$", as in the general setting, since a residue system of $\mathbb Z^k/M\mathbb Z^k$ has $t$ elements. Our example fits a literal reading as well. Its digits are $b\cdot(1,1)$ with $b$ running over the complete residue system $\{0,\dots,9\}$ modulo $t=10$.
* Notation. The paper uses $L$ for $M\mathbb Z^k$, so in this note the auxiliary sublattice is called $\Lambda$. The Lean file and `verify.py` call it `L`.

The abstract promises "a partial answer". In the text, this is the necessity argument quoted above. The paper states no sufficient condition and gives no example.

---

## 2. The counterexample and its proof via the paper's own criterion

**Main Theorem.** Let $M=\mathrm{diag}(2,5)$ and $A=\{(b,b):0\le b\le9\}$.

1. $M$ has the eigenvalues $5$ and $2$, with $|5|>|2|>1$, and $t=|\det M|=10$.
2. $A$ is a complete residue system (CRS) modulo $M$, and it contains $a_0=(0,0)$.
3. (GCD) holds.
4. $(1,0)$ is not of the form $\sum_{j=0}^{h}M^jd_j$ with $d_j\in A-A$. Hence $\Gamma-\Gamma\ne\mathbb Z^2$, and by (IKR), $(A,M)$ is **not** a JTCS.

*Proof.*
(2) We have $(b,b)-(b',b')\in M\mathbb Z^2$ iff $2\mid b-b'$ and $5\mid b-b'$, iff $10\mid b-b'$, iff $b=b'$ (for $0\le b,b'\le9$). So the ten digits are pairwise incongruent, and $\mathbb Z^2/M\mathbb Z^2$ has exactly $|\det M|=10$ classes.

(3) The digit $(1,1)$ belongs to $A\setminus\{0\}$, so each coordinate gcd divides $1$.

(4) Let $\Lambda=\{(x,y)\in\mathbb Z^2:\ x\equiv y \pmod 3\}$. The proof takes two lines:
* $A-A=\{(c,c):|c|\le9\}\subset\Lambda$.
* $M\Lambda\subset\Lambda$: if $x\equiv y$, then $2x-5y=2(x-y)-3y\equiv0 \pmod 3$. This is exactly where $2\equiv5 \pmod 3$ is used.

$\Lambda$ is a group, so in Horner form $d_0+M(d_1+M(d_2+\cdots))$ every sum $\sum_{j=0}^hM^jd_j$ with $d_j\in A-A$ lies in $\Lambda$. But $(1,0)\notin\Lambda$. $\square$

**Remarks.**
* Since $0\in A$, shorter expansions can be padded with zeros. So $\Gamma-\Gamma$ is exactly the set of expansions (2.1). It lies in $\Lambda$, a subgroup of index $3$.
* $\Lambda$ is the smallest $M$-invariant lattice containing $A$. Indeed, any such lattice contains $(1,1)$ and $M(1,1)=(2,5)$, and these two vectors span a lattice of determinant $5-2=3=[\mathbb Z^2:\Lambda]$. In the notation of Lagarias–Wang, $\mathbb Z[M,A]=\Lambda\ne\mathbb Z^2$: the digit set is not *primitive*.
* Parts 2–4 are formalized in Lean (§6.1). The only step not formalized is the implication from 4 to "not a JTCS", which is the quoted theorem (IKR). Section 3 proves "not a JTCS" directly from the definition, without (IKR).

---

## 3. An independent measure-theoretic proof (and $\lambda(H)=3$)

In this section, $M$ is any integer $k\times k$ matrix whose eigenvalues all have modulus $>1$, $t=|\det M|$, and $A$ is a CRS modulo $M\mathbb Z^k$ with $0\in A$. We write:
* $D_n=\{\sum_{j=0}^{n-1}M^jb_j:\ b_j\in A\}$, with $D_0=\{0\}$;
* for a lattice $\Lambda$, $N_\Lambda(x)=\#\{\gamma\in\Lambda:\ x\in H+\gamma\}$, and $N=N_{\mathbb Z^k}$.

### 3.1 General facts

**Lemma 3.1.**
1. The series defining $H$ converge, and $H$ is nonempty and compact.
2. $MH=A+H$, i.e. $H=\bigcup_{a\in A}M^{-1}(H+a)$.
3. The sets $H+a$, $a\in A$, are pairwise measure-disjoint. Equivalently, so are the pieces $M^{-1}(H+a)$.

*Proof.*
(1) $M^{-1}$ has spectral radius $<1$, so $\|M^{-j}\|\le C\rho^j$ for some $\rho<1$. (For diagonal $M$ with $|m_l|\ge2$, simply $\|M^{-j}\|_\infty\le2^{-j}$.) So the series converge absolutely and uniformly on $A^{\mathbb N}$, and $H$ is the continuous image of the compact space $A^{\mathbb N}$.
(2) $M\sum_{j\ge1}M^{-j}b_j=b_1+\sum_{j\ge1}M^{-j}b_{j+1}$, and every element of $A+H$ arises in this way.
(3) $\lambda(MH)=t\lambda(H)<\infty$. By (2), $\lambda\big(\bigcup_a(H+a)\big)=t\lambda(H)=\sum_a\lambda(H+a)$. For finitely many sets of finite measure, this equality forces the pairwise intersections to be null. $\square$

**Lemma 3.2 (counting identity).** Let $\Lambda\subset\mathbb R^k$ be a full-rank lattice with measurable fundamental domain $F$. Then $N_\Lambda$ is finite everywhere and $\int_FN_\Lambda\,dx=\lambda(H)$.

*Proof.* $H$ is bounded and $\Lambda$ is discrete, so $N_\Lambda$ is finite. By Tonelli,
$$\int_F\sum_{\gamma\in\Lambda}\mathbf 1_{H+\gamma}=\sum_\gamma\lambda\big((F-\gamma)\cap H\big)=\lambda(H),$$
since $\{F-\gamma\}_{\gamma\in\Lambda}$ partitions $\mathbb R^k$. $\square$

**Theorem 3.3 (lattice obstruction).** Let $\Lambda\subseteq\mathbb Z^k$ be a full-rank sublattice with $M\Lambda\subseteq\Lambda$ and $A\subseteq\Lambda$, and put $s=[\mathbb Z^k:\Lambda]$. Then:
1. $A$ is a CRS of $\Lambda/M\Lambda$.
2. $D_n+M^n\Lambda=\Lambda$ for all $n\ge0$.
3. $M^{-n}\Lambda\subseteq H+\Lambda$ for all $n\ge0$.
4. $H+\Lambda=\mathbb R^k$.
5. $N(x)\ge s$ for **every** $x\in\mathbb R^k$, and $\lambda(H)\ge s$.
6. If $s\ge2$, then some $(H+\gamma_1)\cap(H+\gamma_2)$ with $\gamma_1\ne\gamma_2$ in $\mathbb Z^k$ has positive measure, so $(A,M)$ is not a JTCS.

*Proof.*
(1) Let $\Lambda=B\mathbb Z^k$ with $B$ an integer basis matrix. Then $MB=BM'$ for an integer matrix $M'$ with $\det M'=\det M$, so $[\Lambda:M\Lambda]=[\mathbb Z^k:M'\mathbb Z^k]=t$. Distinct $a,a'\in A$ satisfy $a-a'\notin M\mathbb Z^k\supseteq M\Lambda$. So $A$ gives $t$ distinct classes of the group $\Lambda/M\Lambda$, which has order $t$.

(2) Induction on $n$, using $D_{n+1}=A+MD_n$ and (1): $D_{n+1}+M^{n+1}\Lambda=A+M(D_n+M^n\Lambda)=A+M\Lambda=\Lambda$.

(3) By (2), any $\ell\in\Lambda$ can be written $\ell=\sum_{j=0}^{n-1}M^jb_j+M^n\ell'$ with $b_j\in A$ and $\ell'\in\Lambda$. Then $M^{-n}\ell=\sum_{i=1}^nM^{-i}b_{n-i}+\ell'$. The finite sum lies in $H$: use the digits $b_{n-1},\dots,b_0$ followed by zeros, which is allowed since $0\in A$.

(4) $H+\Lambda$ is closed, because $H$ is compact and $\Lambda$ is discrete. By Lagrange, $\Lambda\supseteq s\mathbb Z^k$, so $M^{-n}\Lambda\supseteq sM^{-n}\mathbb Z^k$. Every point of $\mathbb R^k$ lies within $s\sqrt k\,\|M^{-n}\|\to0$ of that lattice. So $\bigcup_nM^{-n}\Lambda$ is dense, and (3) gives $H+\Lambda=\mathbb R^k$.

(5) Let $c_1,\dots,c_s$ represent the cosets of $\Lambda$ in $\mathbb Z^k$. By (4), $x-c_r\in H+\Lambda$, so $x\in H+\gamma_r$ for some $\gamma_r\in c_r+\Lambda$. The $\gamma_r$ are distinct, so $N(x)\ge s$. Lemma 3.2 with $F=[0,1)^k$ then gives $\lambda(H)\ge s$.

(6) If $s\ge2$, then $\mathbb R^k=\bigcup_{\gamma_1\ne\gamma_2}(H+\gamma_1)\cap(H+\gamma_2)$, a countable union. So one of these sets has positive measure. $\square$

**Corollary 3.4.** $(A,M)$ is a JTCS iff $\lambda(H)=1$.

*Proof.* Theorem 3.3 with $\Lambda=\mathbb Z^k$ gives $N\ge1$ everywhere.
* If $(A,M)$ is a JTCS, then $\{N\ge2\}$ is a countable union of null sets. So $N=1$ a.e., and $\lambda(H)=\int_{[0,1)^k}N=1$.
* Conversely, if $\lambda(H)=1$, then $\int_{[0,1)^k}(N-1)=0$ with $N-1\ge0$. So $N=1$ a.e. on $[0,1)^k$, hence a.e. on $\mathbb R^k$ by periodicity. Therefore every $(H+n_1)\cap(H+n_2)$ with $n_1\ne n_2$ is null. $\square$

**Remark 3.5.** Theorem 3.3 also recovers the paper's necessity of (GCD) for diagonal $M$. If $g\ge2$ divides every $j$-th coordinate of $A$, then $\Lambda=\{x:\ g\mid x_j\}$ is $M$-invariant, contains $A$, and has index $g$. So $\lambda(H)\ge g$.

**Corollary 3.6 (the example).** For $M=\mathrm{diag}(2,5)$, $A=\{(b,b)\}$ and $\Lambda=\{x\equiv y \pmod 3\}$, Section 2 checked $A\subseteq\Lambda$ and $M\Lambda\subseteq\Lambda$, and $[\mathbb Z^2:\Lambda]=3$. So:
* every $x\in\mathbb R^2$ lies in at least three translates $H+\gamma$, $\gamma\in\mathbb Z^2$;
* $\lambda(H)\ge3$;
* there are $n_1\ne n_2$ with $\lambda\big((H+n_1)\cap(H+n_2)\big)>0$.

This proves the negative answer directly from the paper's definition of a JTCS, without using (IKR).

### 3.2 The exact value $\lambda(H)=3$ (proof by hand)

Fix a lattice $\Lambda$ as in Theorem 3.3 and put $f(\gamma)=\lambda\big(H\cap(H+\gamma)\big)$. Note that $f(0)=\lambda(H)$ and $f(-\gamma)=f(\gamma)$.

**Lemma 3.7.**
(a) *(Recursion.)* For every $\gamma\in\mathbb Z^k$, $\;t\,f(\gamma)=\sum_{d,d'\in A}f(M\gamma+d'-d)$.
(b) *(Support.)* Let $\Gamma=\{\gamma\in\Lambda:\ H\cap(H+\gamma)\ne\emptyset\}$, which contains the support of $f|_\Lambda$. Then:
* $\Gamma\subseteq(H-H)\cap\Lambda$;
* every $\gamma\in\Gamma$ has a successor $M\gamma+d'-d\in\Gamma$.

*Proof.*
(a) By Lemma 3.1(2),
$$H\cap(H+\gamma)=\bigcup_{d,d'}M^{-1}\big[(H+d)\cap(H+d'+M\gamma)\big].$$
By Lemma 3.1(3), any two pieces with $(d_1,d_1')\ne(d_2,d_2')$ meet in a null set. Taking measures gives the formula, since $\lambda(M^{-1}E)=\lambda(E)/t$.

(b) Take $x\in H\cap(H+\gamma)$ and write $x=M^{-1}(h_1+d)=M^{-1}(h_2+d')+\gamma$ with $h_1,h_2\in H$. Then $h_1=h_2+(M\gamma+d'-d)$, so $M\gamma+d'-d\in\Gamma$. This vector lies in $\Lambda$ because $M\Lambda\subseteq\Lambda$ and $A-A\subseteq\Lambda$. $\square$

**Lemma 3.8.** If $f\equiv0$ on $\Lambda\setminus\{0\}$, then $\lambda(H)=\operatorname{covol}(\Lambda)$, and $N_\Lambda=1$ a.e.

*Proof.* By Theorem 3.3(4), $N_\Lambda\ge1$ everywhere. The set $\{N_\Lambda\ge2\}$ lies in the countable union of the sets $(H+\gamma_1)\cap(H+\gamma_2)$, $\gamma_1\ne\gamma_2$ in $\Lambda$, each a translate of $H\cap(H+(\gamma_2-\gamma_1))$, which is null. So $N_\Lambda=1$ a.e., and Lemma 3.2 gives $\lambda(H)=\lambda(F)=\operatorname{covol}(\Lambda)$. $\square$

**Theorem 3.9.** For $M=\mathrm{diag}(2,5)$, $A=\{(b,b):0\le b\le9\}$ and $\Lambda=\{x\equiv y \pmod 3\}$:
1. $\lambda(H)=3$ exactly, and $H+\Lambda$ is a lattice tiling.
2. $N\ge3$ everywhere and $N=3$ a.e. So $H+\mathbb Z^2$ is an exact 3-fold covering.
3. For every $\gamma_0\in\mathbb Z^2\setminus\Lambda$, $\;\sum_{\gamma\in\gamma_0+\Lambda}\lambda\big(H\cap(H+\gamma)\big)=3$. In particular, $H$ overlaps some translate $H+\gamma$ with $\gamma\in(1,0)+\Lambda$ in positive measure.

*Proof.* Here $t=10$.

*Step 1: a parallelogram containing $H$.* Let $(x,y)=\big(\sum_j2^{-j}b_j,\ \sum_j5^{-j}b_j\big)\in H$. Then $0\le y\le9\sum_j5^{-j}=9/4$. Also
$$2x-5y=\sum_{j\ge1}\big(2^{1-j}-5^{1-j}\big)b_j .$$
The $j=1$ coefficient is $0$, and the others are positive with sum $1-\tfrac14=\tfrac34$. So $0\le 2x-5y\le\tfrac{27}{4}$.

Hence every $\gamma\in(H-H)\cap\Lambda$ satisfies $|\gamma_2|\le2$ and $|2\gamma_1-5\gamma_2|\le6$. Listing the solutions by $\gamma_2$ gives
$$\Gamma\subseteq C_0=\{0,\ \pm(3,0),\ \pm(1,1),\ \pm(4,1),\ \pm(2,2),\ \pm(5,2),\ \pm(8,2)\}\quad(13\text{ points}).$$
For example, $\gamma_2=1$ forces $-1\le2\gamma_1\le11$ and $\gamma_1\equiv1 \pmod 3$, so $\gamma_1\in\{1,4\}$. Similarly, $\gamma_2=2$ forces $4\le2\gamma_1\le16$ and $\gamma_1\equiv2 \pmod 3$, so $\gamma_1\in\{2,5,8\}$.

*Step 2: successors.* $A-A=\{(s,s):|s|\le9\}$, and $(s,s)$ arises from exactly $10-|s|$ pairs $(d,d')$. The successors of $\gamma$ are $(2\gamma_1+s,\ 5\gamma_2+s)$, and a successor can lie in $C_0$ only if $|5\gamma_2+s|\le2$. The multiset $A-A$ is symmetric, so the successors of $-\gamma$ are the negatives of those of $\gamma$.

*Step 3: pruning.* The candidates $(4+s,10+s)$ for $\gamma=(2,2)$ need $s\in\{-9,-8\}$, which gives $(-5,1)$ and $(-4,2)$. Neither lies in $C_0$: $|2\cdot(-5)-5|=15$ and $|2\cdot(-4)-10|=18$. By Lemma 3.7(b), $\pm(2,2)\notin\Gamma$, so
$$\Gamma\subseteq S^*=\{0,\ \pm(1,1),\ \pm(3,0),\ \pm(4,1),\ \pm(5,2),\ \pm(8,2)\}.$$

*Step 4: the successor table inside $S^*$.* Multiplicities are $10-|s|$.

| $\gamma$ | admissible $s$ | targets $(2\gamma_1+s,\,5\gamma_2+s)$ | targets in $S^*$ (multiplicity) |
|---|---|---|---|
| $(1,1)$ | $-7,\dots,-3$ | $(-5,-2),(-4,-1),(-3,0),(-2,1),(-1,2)$ | $(-5,-2)\times3,\ (-4,-1)\times4,\ (-3,0)\times5$ |
| $(3,0)$ | $-2,\dots,2$ | $(4,-2),(5,-1),(6,0),(7,1),(8,2)$ | $(8,2)\times8$ |
| $(4,1)$ | $-7,\dots,-3$ | $(1,-2),(2,-1),(3,0),(4,1),(5,2)$ | $(3,0)\times5,\ (4,1)\times6,\ (5,2)\times7$ |
| $(5,2)$ | $-9,-8$ | $(1,1),(2,2)$ | $(1,1)\times1$ |
| $(8,2)$ | $-9,-8$ | $(7,1),(8,2)$ | $(8,2)\times2$ |

The discarded targets violate $|2\gamma_1-5\gamma_2|\le6$, or equal $(2,2)$. Also, $M\gamma+d'-d=0$ is impossible for $\gamma\ne0$: it would force $d\equiv d' \pmod{M\mathbb Z^2}$, hence $d=d'$ and $M\gamma=0$.

*Step 5: the linear system.* By Lemma 3.7(a), and because $f=0$ off $\Gamma\subseteq S^*$, only the targets in the last column contribute. Using $f(-\gamma)=f(\gamma)$:
* $10f(8,2)=2f(8,2)$, so $f(8,2)=0$;
* $10f(3,0)=8f(8,2)=0$;
* $10f(5,2)=f(1,1)$;
* $10f(4,1)=5f(3,0)+6f(4,1)+7f(5,2)$, so $4f(4,1)=7f(5,2)$;
* $10f(1,1)=3f(5,2)+4f(4,1)+5f(3,0)=3f(5,2)+7f(5,2)=10f(5,2)=f(1,1)$.

So $f(1,1)=0$, and then $f(5,2)=f(4,1)=0$. Hence $f\equiv0$ on $\Lambda\setminus\{0\}$.

Lemma 3.8 now gives $\lambda(H)=\operatorname{covol}(\Lambda)=3$ and $N_\Lambda=1$ a.e. Corollary 3.6 gives $N\ge3$ everywhere, and $\int_{[0,1)^2}N=3$, so $N=3$ a.e.

For (3), by Tonelli,
$$\sum_{\gamma\in\gamma_0+\Lambda}\lambda\big(H\cap(H+\gamma)\big)=\int_HN_\Lambda(x-\gamma_0)\,dx=\lambda(H)=3.$$
Only finitely many terms are nonzero, so at least one of them is positive. $\square$

### 3.3 Computer confirmation

Let $C'$ be the matrix $C'_{\gamma,\gamma'}=\#\{(d,d'):\ M\gamma+d'-d=\gamma'\}$ on $\Gamma_{\max}\setminus\{0\}$, where $\Gamma_{\max}$ is obtained by pruning the box candidates. Lemma 3.7 gives $t\,f=C'f$ there. Either of the following forces $f=0$:
* $\|C'^K\|_\infty<t^K$ for some $K$ (maximum row sum; an exact integer);
* $\det(tI-C')\ne0$.

For the main example, `verify.py` finds:
* the certificate $K=4$: $7529<10^4$;
* $\det(10I-C')=1013760000\ne0$ on $S^*\setminus\{0\}$, which checks by hand as $360\cdot440\cdot10^2\cdot8^2$;
* every finite fact of Steps 1–4, re-derived exactly.

As a control, the same computation over the full lattice $\mathbb Z^2$ gives no certificate (growth rate exactly $t=10$), as it must since $\lambda(H)>1$.

A Monte Carlo cross-check uses the box $B_0=[0,9]\times[0,9/4]$, which satisfies $M^{-1}(a+B_0)\subseteq B_0$. The sets $H_n=M^{-n}(D_n+B_0)$ decrease to $H$. The mean of $N_n(x)$ over $3000$ exact-rational points $x\in[0,1)^2$ estimates $\lambda(H_n)$:

| level $n$ | estimate of $\lambda(H_n)$ | $\min N_n$ | mean per $\Lambda$-coset |
|---|---|---|---|
| 8 | 3.3077 ± 0.0097 | 3 | 1.097, 1.105, 1.106 |
| 14 | 3.0217 ± 0.0027 | 3 | 1.007, 1.007, 1.008 |
| 22 | 3.0010 ± 0.0006 | 3 | 1.000, 1.001, 1.000 |

---

## 4. The general family under the paper's hypotheses

**Theorem 4.1.** Let $M=\mathrm{diag}(m_1,\dots,m_k)$ with $k\ge2$ and integers $|m_l|\ge2$ that are **pairwise distinct in absolute value** (the paper's hypothesis). Suppose there are a prime $p$ and indices $i\ne j$ with
$$p\nmid m_i,\qquad p\mid m_i-m_j.\tag{$\ast$}$$
Let $\Lambda=\{x\in\mathbb Z^k:\ x_i\equiv x_j \pmod p\}$.

(a) For every CRS $A\ni0$ modulo $M$ with $A\subseteq\Lambda$: $N(x)\ge p$ for all $x$, $\lambda(H)\ge p$, and $(A,M)$ is not a JTCS.

(b) Such an $A$ satisfying (GCD) exists. For each $r\in R=\prod_l\{0,\dots,|m_l|-1\}$, let $c(r)\in\{0,\dots,p-1\}$ solve $m_ic\equiv r_j-r_i \pmod p$, and put $a(r)=r+c(r)\,m_ie_i$. Then $A=\{a(r):r\in R\}$ works.

Condition $(\ast)$ is symmetric in $i$ and $j$: if $p\mid m_i-m_j$, then $p\mid m_i$ iff $p\mid m_j$.

*Proof.*
* $[\mathbb Z^k:\Lambda]=p$, since $\Lambda$ is the kernel of the surjection $x\mapsto x_i-x_j \bmod p$.
* $M\Lambda\subseteq\Lambda$, since $(Mx)_i-(Mx)_j=m_i(x_i-x_j)+(m_i-m_j)x_j\equiv0 \pmod p$.

So (a) is Theorem 3.3.

For (b): $c(r)$ exists because $m_i$ is invertible mod $p$. Since $a(r)-r=M(c(r)e_i)\in M\mathbb Z^k$ and $R$ is a CRS, so is $A$. Also $a(r)_i-a(r)_j\equiv r_i-r_j+m_ic(r)\equiv0 \pmod p$, so $A\subseteq\Lambda$. For $r=0$ and $r=(1,\dots,1)$, which is allowed because $|m_l|\ge2$, we get $c=0$. Hence $0\in A$ and $(1,\dots,1)\in A$, which gives (GCD). $\square$

**Examples within the hypotheses.**
* $p=3$: $\mathrm{diag}(2,5)$, $\mathrm{diag}(2,8)$, $\mathrm{diag}(4,7)$, $\mathrm{diag}(5,8)$.
* $p=5$: $\mathrm{diag}(2,7)$.
* $p=7$: $\mathrm{diag}(2,9)$.
* $p=2$: every $\mathrm{diag}(m_1,m_2)$ with $m_1,m_2$ odd and $|m_1|\ne|m_2|$, such as $\mathrm{diag}(3,5)$, $\mathrm{diag}(3,9)$ or $\mathrm{diag}(-3,5)$.

For $\mathrm{diag}(2,5)$, the digit set of (b) is $\{(0,0),(3,0),(4,1),(1,1),(2,2),(5,2),(0,3),(3,3),(4,4),(1,4)\}$, a second counterexample for the same $M$. The script certifies $\lambda(H)=3$ for it as well.

**Corollary 4.2 (diagonal digit sets).** Let $M=\mathrm{diag}(m_1,\dots,m_k)$ satisfy the paper's hypotheses, with the $m_l$ also **pairwise coprime**. Let $v=(1,\dots,1)$ and $A=\{bv:\ 0\le b<t\}$. Then:
* $A$ is a CRS modulo $M$ containing $0$ and $v$, so (GCD) holds;
* $\lambda(H)\ge\prod_{i<j}|m_i-m_j|$.

Hence:
* for $k=2$, every coprime pair with $|m_1-m_2|\ge2$ gives a counterexample;
* for $k\ge3$, every such $M$ gives a counterexample, because three distinct integers cannot pairwise differ by $1$.

*Proof.* $bv\equiv b'v$ modulo $M$ iff every $m_l$ divides $b-b'$, iff $t\mid b-b'$ (Chinese remainder theorem). So $A$ is a CRS.

Let $\Lambda_V=\mathbb Zv+\mathbb ZMv+\dots+\mathbb ZM^{k-1}v$. It contains $A$. It is $M$-invariant by Cayley–Hamilton: the characteristic polynomial $\prod_l(x-m_l)$ is monic with integer coefficients. Its index is $|\det V|=\prod_{i<j}|m_j-m_i|$, where $V$ is the Vandermonde matrix with rows $(1,m_l,\dots,m_l^{k-1})$. Now apply Theorem 3.3. $\square$

For $k=2$, $\Lambda_V=\{x\equiv y \pmod{m_1-m_2}\}$. The script certifies $\lambda(H)=|m_1-m_2|$ **exactly** for $\mathrm{diag}(2,5)$, $(3,5)$, $(2,9)$, $(3,8)$, $(5,9)$ and $(7,9)$, which gives $3,2,7,5,4,2$. For $k\ge3$ it checks the finite facts behind the lower bound: $\lambda(H)\ge6$, $16$ and $240$ for $\mathrm{diag}(2,3,5)$, $\mathrm{diag}(3,5,7)$ and $\mathrm{diag}(2,3,5,7)$. The exact value is not computed there.

**Remark 4.3 (outside the hypotheses).** Scalar matrices $mI_k$ ($k\ge2$) and matrices such as $\mathrm{diag}(2,2,3)$ have a repeated eigenvalue, so the paper's standing hypothesis excludes them. The same construction works for them (every prime $p\nmid m$ satisfies $(\ast)$).
* An earlier draft of this note used $M=2I_2$, $A=\{(0,0),(1,1),(1,-2),(-2,1)\}$, with $\lambda(H)=3$.
* For $M=2I_2$ and $n$ odd, the digit sets $A_n=\{(0,0),(1,1),(n,0),(0,n)\}$ give $\lambda(H)=n$ (certified for $n\le11$).

These examples are kept in the script for comparison only. **They play no role in the answer.**

**Sweep.** The sweep covers all $\mathrm{diag}(m_1,m_2)$ with $2\le m_i\le9$ and all primes $p\le13$ satisfying $(\ast)$, using the digits of Theorem 4.1(b). That is 67 cases: 28 with $m_1\ne m_2$ (inside the hypotheses) and 39 scalar ones. All finite facts check, and $\lambda(H)=p$ is certified exactly in all 67 cases.

---

## 5. The escape case (now settled negatively, see the Update at the top)

Say $M=\mathrm{diag}(m_1,\dots,m_k)$ satisfies the **escape condition (E)** if no prime $p$ and indices $i\ne j$ satisfy $(\ast)$. Equivalently, for all $i\ne j$, every prime factor of $m_i-m_j$ divides both $m_i$ and $m_j$. For two coprime entries, (E) means $|m_1-m_2|=1$.

**Proposition 5.1.** Let $M=\mathrm{diag}(m_1,\dots,m_k)$ satisfy the paper's hypotheses.
* If (E) fails, Theorem 4.1 gives digit sets satisfying (GCD) with $\mathbb Z[M,A]\ne\mathbb Z^k$ and $\lambda(H)\ge p$.
* If (E) holds, then for every CRS $A\ni0$, (GCD) $\iff\mathbb Z[M,A]=\mathbb Z^k$ (primitivity).

*Proof of the second part.*

($\Leftarrow$) This is Remark 3.5.

($\Rightarrow$) Let $\Lambda=\mathbb Z[M,A]$, the smallest $M$-invariant lattice containing $A$.

*Step 1: $G=\mathbb Z^k/\Lambda$ is finite and $M$ is bijective on it.* Since $A\subseteq\Lambda$ is a CRS, $\Lambda+M\mathbb Z^k=\mathbb Z^k$. Suppose $V=\mathrm{span}_{\mathbb R}\Lambda\ne\mathbb R^k$. Then $M$ induces $\bar M$ on $W=\mathbb Z^k/(V\cap\mathbb Z^k)\cong\mathbb Z^r$ with $r\ge1$, and $|\det\bar M|\ge2^r$, since the eigenvalues of $\bar M$ are among the $m_l$. But $\bar MW=W$, which forces $|\det\bar M|=1$, a contradiction. So $G$ is finite. $M$ is surjective on $G$, hence bijective.

*Step 2: split a $p$-primary part.* Suppose $G\ne0$. Pick a prime $p\mid|G|$, let $G_p$ be the $p$-primary part and $p^e$ its exponent. Then $G_p$ is a module over $(\mathbb Z/p^e)[x]/(f)$, with $f=\prod_l(x-m_l)$ and $x$ acting as $M$. Let $U=\{l:\ p\nmid m_l\}$ and $Z_0$ its complement. By (E), the residues $m_l \bmod p$ for $l\in U$ are pairwise distinct and nonzero. Write $f=f_0\prod_{l\in U}(x-m_l)$, where $f_0\equiv x^{|Z_0|} \pmod p$. These factors are pairwise coprime mod $p$, hence comaximal in $(\mathbb Z/p^e)[x]$. So $G_p=G_0\oplus\bigoplus_{l\in U}G_l$, cut out by idempotents $\varepsilon_0,\varepsilon_l$ that are polynomials in $M$.

*Step 3: $G_0=0$.* On $G_0$, $f_0(M)=0$ and $f_0\equiv x^{|Z_0|} \pmod p$, so $M$ is nilpotent there. But $M$ is also bijective on $G_0$, so $G_0=0$.

*Step 4: contradiction with (GCD).* Lift $\varepsilon_l$ to $e_l\in\mathbb Z[x]$. Then $e_l(m_l)\equiv1$ and $e_l(m_{l'})\equiv0 \pmod{p^e}$ for $l'\ne l$, so $e_l(M)\equiv E_{ll} \pmod{p^e}$. The projection $\pi:\mathbb Z^k\to G_p$ is surjective and commutes with $M$, and $p^eG_p=0$. Hence $\varepsilon_l\pi(x)=x_l\,\pi(u_l)$, and $G_l$ is generated by $\pi(u_l)$.

Since $G_p\ne0$, some $\pi(u_l)$ with $l\in U$ has order $p^b$, $b\ge1$. Every $a\in A$ lies in $\ker\pi$, so $a^{(l)}\pi(u_l)=\varepsilon_l\pi(a)=0$, i.e. $p\mid a^{(l)}$ for all $a\in A$. This contradicts (GCD). $\square$

So, for diagonal $M$ under the paper's hypotheses, (GCD) fails to imply primitivity **exactly** when (E) fails, and then the answer is no. When (E) holds, the question becomes:

> *For diagonal $M$ satisfying the paper's hypotheses and (E), does primitivity $\mathbb Z[M,A]=\mathbb Z^k$ imply $\lambda(H)=1$?*

**This case is not settled here.** Instances include:
* $\mathrm{diag}(2,3)$, the smallest;
* $\mathrm{diag}(2,4)$, $(3,4)$, $(4,5)$, $(2,6)$, $(6,7)$, $(4,8)$, $(6,9)$;
* $\mathrm{diag}(2,3,4)$ in dimension 3.

In dimension $1$ the answer is yes. By the paper's §1, (1.2) holds iff $\Gamma-\Gamma=\mathbb Z$, and by its Theorem A (Michalek) this holds iff (GCD) does. The lattice-tiling results of Lagarias–Wang (Part II) that we know of need extra assumptions, such as $|\det M|$ prime, which never hold for diagonal $M$ with $k\ge2$.

As evidence only: for 42 random admissible digit sets satisfying (GCD), for the escape matrices $\mathrm{diag}(2,3),(2,4),(3,4),(4,5),(2,6),(3,2),(6,7)$, the script found $\mathbb Z[M,A]=\mathbb Z^2$ in every case (as Proposition 5.1 predicts) and certified $\lambda(H)=1$ in all 42.

---

## 6. Machine checks

### 6.1 Lean 4 (arithmetic of Section 2)

File: `DeKoninckKatai.lean`. It uses the Lean 4 core only: no Mathlib and no imports. The key definitions and statements are:

```lean
def M (v : Int × Int) : Int × Int := (2 * v.1, 5 * v.2)
def digit (b : Nat) : Int × Int := ((b : Int), (b : Int))           -- a_b = (b, b)
def InL (v : Int × Int) : Prop := (v.1 - v.2) % 3 = 0                -- the lattice Λ
def eval : List (Nat × Nat) → Int × Int                              -- Σ_j M^j (a_{b_j} - a_{c_j})
  | [] => (0, 0)
  | (b, c) :: ds => vadd (vsub (digit b) (digit c)) (M (eval ds))

theorem crs_exists (v : Int × Int) : ∃ b : Nat, b < 10 ∧ ModM v (digit b)
theorem crs_unique (b c : Nat) (hb : b < 10) (hc : c < 10)
    (h : ModM (digit b) (digit c)) : b = c
theorem zero_mem : InA (0, 0)
theorem gcd_condition : InA (1, 1)
theorem M_mem_L (v : Int × Int) (h : InL v) : InL (M v)
theorem not_representable (ds : List (Nat × Nat)) : eval ds ≠ (1, 0)
```

Notes on what is proved:
* `crs_exists` uses the CRT witness $b=(5x+6y) \bmod 10$.
* `gcd_condition` proves that $(1,1)$ is a digit, from which (GCD) is immediate. The gcd itself is not formalized.
* `not_representable` holds for **all** finite lists of digit-index pairs. The indices are not even restricted to $<10$, so the statement is slightly stronger than needed.

Compiled with Lean (version 4.33.1, commit 819816b2e0a3), re-run for this note. `check.lean` is the same file plus four `#print axioms` lines. `lean check.lean` exits with code 0 in about 0.3 s and prints:

```
'DeKoninckKatai.not_representable' depends on axioms: [propext, Quot.sound]
'DeKoninckKatai.crs_exists' depends on axioms: [propext, Quot.sound]
'DeKoninckKatai.crs_unique' depends on axioms: [propext, Quot.sound]
'DeKoninckKatai.gcd_condition' does not depend on any axioms
```

There is no `sorry`, no `Classical.choice` and no `native_decide`.

The formalization does **not** cover the criterion (IKR), which is quoted from the literature, or the measure theory of Section 3.

### 6.2 `verify.py`

File: `verify.py`. It uses the Python standard library only and runs in about 25 s. Its full output is in `verify_output.txt` in the same folder. The main example is now $\mathrm{diag}(2,5)$ with $A=\{(b,b)\}$. The script covers:
* **Part I**, examples inside the paper's hypotheses: the main example, the second $\mathrm{diag}(2,5)$ digit set, and the diagonal digit sets of Corollary 4.2;
* **Part II**, the scalar examples, labelled as outside the hypotheses;
* the Vandermonde checks, the sweep, and the escape-case check.

All "finite facts" are checked in exact integer arithmetic. Verbatim output for the main example:

```
[I.0] MAIN  M=diag(2,5), A={(b,b): 0<=b<=9}, L={x==y mod 3}
  A = [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
  finite facts for MAIN  M=diag(2,5), A={(b,b): 0<=b<=9}, L={x==y mod 3}:
    [ok] F1 CRS mod M, 0 in A
    [ok] F2 coordinate gcds = [1, 1]
    [ok] F3 A subset L
    [ok] F4 M L subset L (generators generate L: True)
    [ok] F5 [Z^k:L] = 3
    [ok] F6 D_n is a CRS of L/M^n L for n=1,2,3
  => (Theorem 3.3) H + L = R^k, every x lies in >= 3 translates H+g, lambda(H) >= 3, NOT a JTCS.
  hand-proof data for Theorem 3.9 (lambda(H) = 3 exactly):
    [ok] H lies in the parallelogram 0<=y<=9/4, 0<=2x-5y<=27/4
    [ok] C0 = {0, +-(1,1), +-(3,0), +-(4,1), +-(2,2), +-(5,2), +-(8,2)} (13 points)
    [ok] A - A = {(s,s)} with multiplicity 10-|s|
    [ok] pruning removes exactly +-(2,2); S* (11 points) is stable
    [ok] successor table with multiplicities as in Theorem 3.9
    [ok] M g + d' - d != 0 for g != 0
    [ok] det(10 I - C') on S*\{0} = 1013760000 (nonzero => f = 0 on Lambda\{0})
  exact measure via contact graph on L (t = 10):
    candidates in L-box: 31, |Gamma_max \ {0}| = 10, growth rate ~ 6.674010
    CERTIFICATE: K = 4, max row sum of C'^K = 7529 < t^K = 10000
    => translates H + l (l in L) pairwise measure-disjoint, H + L = R^k,
    => lambda(H) = [Z^k : L] = 3  EXACTLY.
  control: same computation on the full lattice Z^k:
    |Gamma_max \ {0}| = 26, growth rate ~ 10.000000 (t = 10), certificate: none (as expected, lambda>1)
  Monte Carlo, level n= 8, 3000 pts: lambda(H_n) ~ 3.3077 +- 0.0097, min N_n = 3, per-L-coset min [1, 1, 1], mean ['1.097', '1.105', '1.106']
  Monte Carlo, level n=14, 3000 pts: lambda(H_n) ~ 3.0217 +- 0.0027, min N_n = 3, per-L-coset min [1, 1, 1], mean ['1.007', '1.007', '1.008']
  Monte Carlo, level n=22, 3000 pts: lambda(H_n) ~ 3.0010 +- 0.0006, min N_n = 3, per-L-coset min [1, 1, 1], mean ['1.000', '1.001', '1.000']
```

Summary lines from the rest of the run (verbatim):

```
[vandermonde] diagonal digit sets (b,...,b), pairwise coprime m_i (Corollary 4.2)
  diag(2, 3, 5): hypotheses True, pairwise coprime True, (b,..,b) is a CRS True, M^k v in Lambda_V True, [Z^k:Lambda_V] = |det V| = 6  => lambda(H) >= 6
  diag(3, 5, 7): hypotheses True, pairwise coprime True, (b,..,b) is a CRS True, M^k v in Lambda_V True, [Z^k:Lambda_V] = |det V| = 16  => lambda(H) >= 16
  diag(2, 3, 5, 7): hypotheses True, pairwise coprime True, (b,..,b) is a CRS True, M^k v in Lambda_V True, [Z^k:Lambda_V] = |det V| = 240  => lambda(H) >= 240
  cases checked: 67, finite facts all ok: True, exact lambda(H)=p certified in 67 cases
    of which m1 != m2 (inside the paper's hypotheses): 28 cases, 28 certified;
    m1 == m2 (scalar, outside the hypotheses): 39 cases, 39 certified
  every uncovered pair satisfies the escape condition (E): True
  samples: 42, with [Z^2 : Z[M,A]] = 1: 42, lambda(H)=1 certified: 42

ALL CHECKS PASSED
```

The other Part I examples are each certified exactly, as stated in §4:
* the second $\mathrm{diag}(2,5)$ digit set: $K=2$, $82<100$;
* $\mathrm{diag}(3,5)$: $\lambda=2$;
* $\mathrm{diag}(2,9)$: $\lambda=7$;
* $\mathrm{diag}(3,8)$: $\lambda=5$;
* $\mathrm{diag}(5,9)$: $\lambda=4$;
* $\mathrm{diag}(7,9)$: $\lambda=2$.

---

## 7. Novelty and relation to the literature

* **The paper.** We read the full text. It contains:
  * Theorem A (Michalek), a one-dimensional statement in which $M$ is an integer;
  * the facts it quotes from [1]–[3];
  * the definition of a JTCS in $\mathbb R^k$, with the criterion (IKR);
  * the open question;
  * the diagonal special case, with the necessity of (GCD) (the "partial answer" of the abstract), and the question "Is this condition sufficient?".

  It contains **no example** and no claim that (GCD) is sufficient. Since its Theorem A is one-dimensional, it does not conflict with a two-dimensional counterexample. The negative answer therefore contradicts nothing in the paper.
* **Citations.** On 2026-11-30, the OpenAlex record W4409895574 showed `cited_by_count = 0`, and the query `filter=cites:W4409895574` returned 0 works. We found no later work that addresses the question.
* **The obstruction is classical.** For an integral self-affine tile, $\lambda(H)\ge[\mathbb Z^k:\mathbb Z[M,A]]$, where $\mathbb Z[M,A]$ is the smallest $M$-invariant lattice containing $A-A$. In particular, primitivity is necessary for $\lambda(H)=1$. This is the Lagarias–Wang primitivity obstruction: J. C. Lagarias and Y. Wang, *Integral self-affine tiles in $\mathbb R^n$ I. Standard and nonstandard digit sets*, J. London Math. Soc. (2) 54 (1996) 161–179; see also *Part II: Lattice tilings*, J. Fourier Anal. Appl. 3 (1997) 83–102. Theorem 3.3 is a self-contained proof of it. In the paper's language, the same obstruction is "$\Gamma-\Gamma$ lies in a proper subgroup", via (IKR).
* **What is new.** The contribution is the **explicit negative answer to the question as posed**. The question's premise, that (GCD) captures the obstruction, fails for diagonal $M$. Specifically:
  * The simplest instance is $M=\mathrm{diag}(2,5)$, $A=\{(b,b)\}$, with $\lambda(H)=3$ proved by hand.
  * Counterexamples exist for every diagonal $M$ under the paper's hypotheses that fails (E) (Theorem 4.1, Proposition 5.1). This includes every $k\ge3$ with pairwise coprime entries (Corollary 4.2).

  An expert in self-affine tiles would likely find the counterexample easy once the question is phrased in Lagarias–Wang terms. The escape case (E), for example $\mathrm{diag}(2,3)$, is settled negatively by the fibred digit sets of the Update.
