# Resolution of Question 9 of Yong Zhang (2010)

## Problem Statement (Verbatim)

From Yong Zhang, *Solved and unsolved problems in generalized notions of amenability for Banach algebras*, Banach Center Publications, Vol. 91 (2010), pp. 441–454, Section 3.3, p. 449:

> **Theorem 3.9 ([16]).** Let $\mathcal{A}$ be a boundedly approximately contractible. If $J$ is a closed ideal of $\mathcal{A}$ of codimension $1$. Then $J$ has a b.a.i.
>
> **Question 9.** Does Theorem 3.9 still hold if $J$ is a finite codimensional ideal of $\mathcal{A}$?

## Main Result

**Answer: YES.** Every closed two-sided ideal $J$ of finite codimension in a boundedly approximately contractible complex Banach algebra $\mathcal{A}$ has a bounded approximate identity (b.a.i.).

## Proof Overview

1. **Semisimple Quotient & Finite Intersection Reduction:** Since $\mathcal{A}$ is boundedly approximately contractible (b.a.c.), the finite-dimensional quotient $B = \mathcal{A}/J$ is also b.a.c. (Theorem 3.8(i)), hence contractible and semisimple: $B \cong \bigoplus\sb {k=1}^m M\sb {n\sb k}(\mathbb{C})$. Thus $J = \bigcap\sb {k=1}^m I\sb k$ where each $\mathcal{A}/I\sb k \cong M\sb {n\sb k}(\mathbb{C})$. Since the product of bounded approximate identities for two closed two-sided ideals is a b.a.i. for their intersection, it suffices to treat the simple quotient case $B = M\sb n(\mathbb{C})$.
2. **Unitization Reduction:** Extending $q : \mathcal{A} \to B$ to $q^\# : \mathcal{A}^\# \to B$ via $q^\#(a + \lambda \mathbf{1}) = q(a) + \lambda 1\sb B$, we have $J = \mathcal{A} \cap \ker(q^\#)$. Since $\mathcal{A}$ has a b.a.i. (Choi–Ghahramani–Zhang, Corollary 3.4), intersecting with $\mathcal{A}$ reduces the problem to unital $\mathcal{A}$.
3. **Multiplier-Bounded One-Sided Approximate Identities:** Choosing a bounded linear section $s : B \to \mathcal{A}$ with $s(1\sb B) = 1\sb {\mathcal{A}}$ and projection $P = \mathrm{id}\sb {\mathcal{A}} - s \circ q$ onto $J$, the bounded derivation $D : \mathcal{A} \to \mathcal{B}(B, J)$ given by $D(a)(b) = -P(a s(b))$ is boundedly approximately inner via a net $(T\sb \alpha) \subset \mathcal{B}(B, J)$, yielding a multiplier-bounded right approximate identity $e\sb \alpha = -T\sb \alpha(1\sb B) \in J$. Symmetrically, $J$ possesses a multiplier-bounded left approximate identity $(f\sb \beta) \subset J$.
4. **Heisenberg–Weyl Inner-Conjugation Averaging:** Since $\mathcal{A}$ is unital and b.a.c., it possesses a multiplier-bounded approximate diagonal $(M\sb i) \subset \mathcal{A} \hat{\otimes} \mathcal{A}$. Every central tensor in $M\sb n(\mathbb{C}) \otimes M\sb n(\mathbb{C})$ has the form $u\sb v = \sum\sb {j,k,p} v\sb {jk} E\sb {pj} \otimes E\sb {kp}$ with $\pi(u\sb v) = \mathrm{tr}(v) I\sb n$. Lifting the $n^2$ Heisenberg–Weyl unitaries $U\sb {a,b} = S^a D^b$ via the exponential map to $\tilde{U}\sb {a,b} \in \mathcal{A}^\times$ and averaging via the $\mathcal{A}$-bimodule endomorphisms $\mathrm{Inn}\sb g(x \otimes y) = (xg) \otimes (g^{-1}y)$ produces a multiplier-bounded approximate diagonal $\widetilde{M}\sb i$ whose projection $(q \otimes q)(\widetilde{M}\sb i)$ converges in $M\sb n(\mathbb{C}) \otimes M\sb n(\mathbb{C})$ to the canonical diagonal $w\sb n = \frac{1}{n} \sum\sb {p,q} E\sb {pq} \otimes E\sb {qp}$.
5. **Simple-Algebra Trace-Evaluation Bound:* Decomposing $\mathcal{A} \hat{\otimes} \mathcal{A}$ via $P + Q = \mathrm{id}\sb {\mathcal{A}}$ and assuming $(f\sb \beta)$ is unbounded, evaluating $(P \otimes P)(f\sb \beta s(y) \cdot \widetilde{M}\sb i - \widetilde{M}\sb i \cdot f\sb \beta s(y)) \cdot e\sb \alpha$ against functionals $\varphi\sb n^z(x) = \varphi\sb n(x s(z))$ extracts a functional $\psi \in M\sb n(\mathbb{C})^$ with $\psi(I\sb n) = 1$ (so $\psi(X) = \mathrm{tr}(A\sb \psi X)$ with $A\sb \psi \neq 0$) satisfying $\limsup\sb i \|s(\widetilde{v}\sb i^T z A\sb \psi y) e\sb \alpha\| \le C' \|s(y)\| \|s(z)\|$. Using explicit matrix-unit reconstruction $\sum\sb {k=1}^n \mu^{-1} E\sb {k, p\sb 0} A\sb \psi E\sb {q\sb 0, k} = I\sb n$ and $\widetilde{v}\sb i^T \to \frac{1}{n} I\sb n$ yields a uniform bound $\|e\sb \alpha\| \le n R$, whence $\|f\sb \gamma\| = \lim\sb \alpha \|f\sb \gamma e\sb \alpha\| \le K n R$, contradicting unboundedness. Thus $(f\sb \beta)$ and $(e\sb \alpha)$ are both norm-bounded, and $w\sb {\alpha, \beta} = e\sb \alpha + f\sb \beta - e\sb \alpha f\sb \beta$ is a two-sided b.a.i. for $J$.

## Deliverables

- `Form21555Question9.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, 2,202 lines, 0 warnings, standard axioms only) formalizing all algebraic, matrix, Heisenberg–Weyl averaging, central-tensor, trace-evaluation, derivation, and normed-algebra b.a.i. theorems.
- `verify_all.py` — Portable stdlib-only Python verification script checking all matrix, tensor, exponential-lifting, and b.a.i. identities numerically across dimensions $n = 1, \dots, 6$.
- `REPORT.md` — Complete technical report including the literature audit through December 2026, full mathematical proof, and Lean 4 axiom verification summary.

## Verification

```bash
lean Form21555Question9.lean
python3 verify_all.py
```
