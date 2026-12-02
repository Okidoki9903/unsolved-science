# ARXM-30092 · Problem 45: Graded Associative Algebras for a Degree-$-1$ Derivation

## Source Problem

From Dale R. Worley, *On the combinatorics of tableaux — A notebook of open problems* (`arXiv:2509.25446v3`, 5 April 2026), **Problem 45** (citing Sergey Fomin, *Duality of graded graphs*, J. Algebraic Combin. **3** (1994), Section 2.3):

> Given a graded vector space $V = \bigoplus_{i=0}^{\infty} V_i$ and a graded linear operator $D$ on it where $D(V_0) = \{0\}$ and $D(V_{i+1}) \subset D(V_{i-1})$ [typographical slip for $D(V_{i+1}) \subset V_i$], is it always possible to define a bilinear product on $V$ that turns it into a graded algebra with identity for which $D$ is a derivation — $D(ab) = D(a)b + aD(b)$?
> It seems that one can always define such a product, but there is much freedom and no clear guarantee the product has any nice properties. So let us add that the product must be associative.

*(Editorial note on the source text: in `arXiv:2509.25446v3`, `$D(V_{i+1}) \subset D(V_{i-1})$` is an evident typographical slip for $D(V_{i+1}) \subset V_i$, matching $D(V_0) = \{0\}$, the degree-$-1$ grading of $D$, and Fomin (1994), Section 2.3.)*

---

## Complete Answer and Classification

**Answer: NO in general; we determine exact necessary and sufficient conditions.**

Over any field $K$ of characteristic $0$ (in fact, even assuming only $2 \neq 0$ for the obstruction), **not every** graded vector space with a degree-$-1$ linear operator $D = (D_n : V_{n+1} \to V_n)_{n \ge 0}$ admits a graded unital algebra structure for which $D$ is a derivation—even without requiring associativity or commutativity. Conversely, whenever the obstruction vanishes, there exists a **commutative, associative**, unital graded $K$-algebra structure making $D$ a derivation.

Specifically, for $V = \bigoplus_{n=0}^{\infty} V_n$ over a field $K$:

1. **Degree-$0$ identity obstruction (`identity_in_deg_zero`):**
   Any graded bilinear product with a two-sided identity $e$ satisfies $e \in V_0$. Hence if $V_0 = \{0\}$ and $V \neq \{0\}$, no graded unital product exists at all.

2. **Exact Dichotomy in Characteristic $0$ (`main_classification_charZero`):**
   Assume $\mathrm{char}(K) = 0$ and $V_0 \neq \{0\}$. Then the following four conditions are equivalent:
   - **(i)** $V$ admits a **commutative, associative**, graded unital $K$-algebra product for which $D$ is a derivation;
   - **(ii)** $V$ admits an **associative** graded unital $K$-algebra product for which $D$ is a derivation;
   - **(iii)** $V$ admits **any** graded bilinear unital product (possibly non-associative, non-commutative) for which $D$ is a derivation;
   - **(iv)** **Either** $D_0 : V_1 \to V_0$ is **not surjective**, **or** $D_n : V_{n+1} \to V_n$ is **surjective for every $n \ge 0$**.

3. **Explicit Counterexample whenever $2 \neq 0$ (`exists_counterexample_not_char_two`):**
   Take $V_0 = K$, $V_1 = K$, $V_n = \{0\}$ for all $n \ge 2$, $D_0 = \mathrm{id}_K$, and $D_n = 0$ for $n \ge 1$.
   Then $D_0$ is surjective while $D_1$ is not. If $M$ were any graded unital product with derivation $D$, then $e \in V_0 \setminus \{0\}$ and $u := \mathrm{of}_1(e_0)$ satisfies $D(u) = e$ and $M(u, u) \in V_2 = \{0\}$, forcing
   $$0 = D(M(u, u)) = M(D(u), u) + M(u, D(u)) = 2u \neq 0,$$
   a contradiction whenever $2 \neq 0$ in $K$.

4. **Characteristic-$2$ Separation (`char_two_separation`):**
   When $2 = 0$ in $K$ (e.g., $K = \mathbb{F}_2$), the same space $V_0 = K, V_1 = K, V_{\ge 2} = \{0\}$ *does* admit the commutative, associative, graded unital algebra $K[x]/(x^2)$ with $D = \frac{d}{dx}$ ($D(x^2) = 2x = 0$), showing that $\mathrm{char}(K) \neq 2$ is genuinely essential for the obstruction.

5. **Realization of Fomin's Dual-Graded-Graph Relation (`fomin_weyl_relation`):**
   In the surjective regime ($\forall n, D_n$ surjective and $V_0 \neq \{0\}$), picking any family of linear right inverses $U_n : V_n \to V_{n+1}$ ($D_n \circ U_n = \mathrm{id}_{V_n}$) and a unit $e_0 \in V_0 \setminus \{0\}$ with functional $\varepsilon(e_0) = 1$, the divided-power product $M$ makes multiplication by $u := U_0(e_0)$ satisfy Fomin's commutation relation
   $$D(u \cdot x) - u \cdot D(x) = x \qquad (DU - UD = \mathrm{id}_V).$$

---

## Proof Overview

### Necessity (`surjective_all_of_surjective_one`)
Suppose $\mathrm{char}(K) = 0$ and $D_0 : V_1 \to V_0$ is surjective, and let $M$ be any graded bilinear product with two-sided identity $e \in V_0$ and derivation $D$. Pick $u \in V_1$ with $D(u) = e$ and define left-associated powers $u^{[0]} = e$, $u^{[m+1]} = M(u, u^{[m]})$. By induction, $u^{[m]} \in V_m$ and $D(u^{[m+1]}) = (m+1) u^{[m]}$. For any $x \in V_n$,
$$s := \sum_{j=0}^{n} \frac{(-1)^j}{(j+1)!} M(u^{[j+1]}, D^j(x)) \in V_{n+1}$$
satisfies $D(s) = x$ by telescoping: the $j$-th summand maps under $D$ to $W_j - W_{j+1}$ where $W_j = \frac{(-1)^j}{j!} M(u^{[j]}, D^j(x))$, with $W_0 = M(e, x) = x$ and $W_{n+1} = 0$ since $D^{n+1}(x) = 0$. Thus $D_n : V_{n+1} \to V_n$ is surjective for every $n$.

### Sufficiency Case 1: $D_0$ Not Surjective (`exists_comm_assoc_of_not_surjective_one`)
Pick $e_0 \in V_0 \setminus \mathrm{im}(D_0)$ and a $K$-linear functional $\varepsilon : V_0 \to K$ vanishing on $\mathrm{im}(D_0)$ with $\varepsilon(e_0) = 1$. Extend $\varepsilon$ by $0$ on $V_{\ge 1}$ to $\mathrm{aug} : V \to K$, and set $e = e_0 \in V_0$ and
$$M(x, y) := \mathrm{aug}(x)\,y + \mathrm{aug}(y)\,x - \mathrm{aug}(x)\mathrm{aug}(y)\,e.$$
This works in arbitrary characteristic: $M$ is graded (it equals $0$ on $V_{\ge 1} \times V_{\ge 1}$), commutative, associative (since $\mathrm{aug}(M(x,y)) = \mathrm{aug}(x)\mathrm{aug}(y)$), unital with identity $e$, and $\mathrm{aug} \circ D = 0$ makes $D$ a derivation.

### Sufficiency Case 2: $D_n$ Surjective for All $n$ (`exists_comm_assoc_of_surjective_all`)
Assume $V_0 \neq \{0\}$ and every $D_n$ is surjective. Choose $e_0 \in V_0 \setminus \{0\}$, $\varepsilon : V_0 \to K$ with $\varepsilon(e_0) = 1$, and linear right inverses $U_n : V_n \to V_{n+1}$ ($D_n U_n = \mathrm{id}$). Let $\pi = \mathrm{id}_V - UD$ project onto $\ker D$. Define a unital commutative associative product on $V_0$ by $a \star_0 b = \varepsilon(a)b + \varepsilon(b)a - \varepsilon(a)\varepsilon(b)e_0$.

Every element of $V$ is a $K$-linear combination of two families of generators:
- $G_0(m, v_0) := U^m(v_0)$ for $m \ge 0$, $v_0 \in V_0$;
- $G_1(k, m, w) := U^m(w)$ for $k \ge 1$, $m \ge 0$, $w \in V_k \cap \ker D$.

Using the canonical decomposition $x = U^i(D^i x) + \sum_{k=1}^i U^{i-k}(\pi(D^{i-k} x))$ for $x \in V_i$, we define $M$ bilinearly on homogeneous $a \in V_i, b \in V_j$ by the divided-power formula (valid in every characteristic, as it uses only integer binomial coefficients):
$$\begin{aligned}
M(a, b) =\;& \binom{i+j}{i} U^{i+j}(c_0(a) \star_0 c_0(b)) \\
&+ \sum_{l=1}^{j} \binom{i+j-l}{i}\,\varepsilon(c_0(a))\, U^{i+j-l}(c_l(b))
 + \sum_{k=1}^{i} \binom{i+j-k}{j}\,\varepsilon(c_0(b))\, U^{i+j-k}(c_k(a)),
\end{aligned}$$
where $c_0(x) = D^{\deg x}(x) \in V_0$ and $c_k(x) = \pi(D^{\deg x - k}(x)) \in V_k \cap \ker D$. On generators, this simplifies to:
- $M(G_0(m, a), G_0(n, b)) = \binom{m+n}{m} G_0(m+n, a \star_0 b)$,
- $M(G_0(m, a), G_1(k, n, w)) = \binom{m+n}{m}\varepsilon(a) G_1(k, m+n, w)$,
- $M(G_1(k_1, m, w_1), G_1(k_2, n, w_2)) = 0$.

Associativity reduces to the multinomial identity $\binom{m+n}{m}\binom{m+n+p}{m+n} = \binom{n+p}{n}\binom{m+n+p}{m}$ and $\varepsilon(a \star_0 b) = \varepsilon(a)\varepsilon(b)$, while the derivation property reduces to Pascal's identity $\binom{m+n+2}{m+1} = \binom{m+n+1}{m} + \binom{m+n+1}{m+1}$.

---

## Scope and Verification

- **Scope:** Resolves **Problem 45** of Worley's notebook (`ARXM-30092`, `arXiv:2509.25446v3`). All other open problems in the notebook (Problems 1, 4–7, 11–44, 46–50) remain outside the scope of this submission.
- **Lean 4 formalization:** `GradedDerivationAlgebra.lean` (Lean `v4.36.0`, pure core — zero external imports), zero `sorry`/`admit`/`axiom`/`native_decide`, audited to depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Independent Python check:** `verify_problem45.py` (standard library only, exact `fractions.Fraction` and `GF(2)` arithmetic).

### Reproduction

```bash
python tools/lean_check.py submissions/solutions/ARXM-30092/artifacts/sntnthb-graded-derivation-problem45/GradedDerivationAlgebra.lean
python submissions/solutions/ARXM-30092/artifacts/sntnthb-graded-derivation-problem45/verify_problem45.py
```
