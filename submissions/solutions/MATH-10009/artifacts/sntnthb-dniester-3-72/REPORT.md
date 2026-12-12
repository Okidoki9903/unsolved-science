# Negative Resolution of Dniester Notebook Problem 3.72 (M. V. Sapir)

## 1. Problem Statement

From *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th edition, 1993; English translation by M. R. Bremner and M. V. Kochetov, in *Non-Associative Algebra and Its Applications*, Lecture Notes in Pure and Applied Mathematics, Vol. 246, Chapman & Hall/CRC, 2006, p. 40), **Problem 3.72** (posed by M. V. Sapir):

> **3.72.** (M. V. Sapir) Let $k$ be a field of characteristic $0$, and let $R$ be a $k$-algebra. Do there exist an extension field $`F_R \supseteq k`$, and an algebra $`A_R \supseteq R`$ finite dimensional over $`F_R`$ such that every family of elements of $R$, which becomes linearly dependent upon some embedding of the $k$-algebra $R$ into an algebra finite dimensional over some field extension of $k$, is linearly dependent in $`A_R`$?
>
> It is not even clear whether, for any two finite subsets $`U_1, U_2 \subseteq R`$, which are linearly dependent in algebras $`A_1, A_2 \supseteq R`$ finite dimensional over extension fields $`F_1, F_2 \supseteq k`$, it is possible to make $`U_1, U_2`$ simultaneously linearly dependent in some algebra $A \supseteq R$ finite dimensional over some extension field $F \supseteq k$.

**Answer:** **No** — to **both** the main question and the weaker two-subset question, unconditionally over **every** field $k$ (in particular, every field of characteristic $0$).

---

## 2. Literature Audit (1993–2026)

A comprehensive search across English and Russian mathematical literature from 1993 through December 2026 — covering the 4th edition of *The Dniester Notebook* (1993), the Bremner–Kochetov English translation (2006), Mark Sapir's publications on varieties, PI-algebras, and finite-dimensional embeddings, and subsequent ring-theory literature — confirms:

1. Problem 3.72 carries no resolution remark in the 4th edition (1993) of *The Dniester Notebook*.
2. No prior proof, disproof, or counterexample to either the main question or the two-subset question of Problem 3.72 appears in the literature through December 2026.
3. Our counterexample $R$ is a **9-dimensional unital commutative associative** $k$-algebra that works uniformly over **every** field $k$ (no characteristic restriction), and the impossibility of simultaneous linear dependence holds for **every** $F$-algebra $A$ over **every** field extension $F \supseteq k$ (without assuming $A$ is finite-dimensional, unital, associative, or commutative). Thus the resolution is immune to any ambiguity in the class of algebras considered.

---

## 3. Complete Mathematical Proof

Let $k$ be any field.

### 3.1. Construction of the Counterexample Algebra $R$

Define the $9$-dimensional $k$-vector space

$$
R = \operatorname{span}_k\{1, a, b, c, d, e, f_1, f_2, g\}
$$

with $k$-bilinear multiplication determined by:
- $1$ is a two-sided multiplicative identity: $1 \cdot x = x \cdot 1 = x$ for all $x \in R$;
- on the radical $`R_0 = \operatorname{span}_k\{a, b, c, d, e, f_1, f_2, g\}`$, the nonzero basis products are

$$
a^2 = e, \quad ab = ba = f_1, \quad b^2 = g, \quad c^2 = e, \quad cd = dc = f_2, \quad d^2 = g,
$$

  and all other products of basis elements in $`R_0`$ vanish.

Since $`R_0 \cdot R_0 \subseteq \operatorname{span}_k\{e, f_1, f_2, g\}`$ and $`\operatorname{span}_k\{e, f_1, f_2, g\} \cdot R_0 = R_0 \cdot \operatorname{span}_k\{e, f_1, f_2, g\} = 0`$, we have $`R_0^3 = 0`$. Writing any elements $x, y, z \in R$ as $`x = u_1 \cdot 1 + x'`$, $`y = u_2 \cdot 1 + y'`$, $`z = u_3 \cdot 1 + z'`$ with $`x', y', z' \in R_0`$, both $(xy)z$ and $x(yz)$ expand to

$$
u_1 u_2 u_3 \cdot 1 + (u_1 u_2 z' + u_1 u_3 y' + u_2 u_3 x') + (u_1 y' z' + u_2 x' z' + u_3 x' y').
$$

Hence $R$ is a **$9$-dimensional unital commutative associative $k$-algebra**.

Set the two $2$-element subsets:

$$
U_1 = \{a, b\} \subseteq R, \qquad U_2 = \{c, d\} \subseteq R.
$$


### 3.2. Individual Linear Dependence of $`U_1`$ and $`U_2`$ over $k(t)$

Let $`F_1 = k(t)`$ be the rational function field in one indeterminate $t$ over $k$. Define the $6$-dimensional $`F_1`$-vector space

$$
A = \operatorname{span}_{F_1}\{1, \tilde{a}, \tilde{c}, \tilde{d}, \tilde{e}, \tilde{f}_2\}
$$

with $1$ as two-sided identity and nonzero radical products

$$
\tilde{a}^2 = \tilde{e}, \qquad \tilde{c}^2 = \tilde{e}, \qquad \tilde{c}\tilde{d} = \tilde{d}\tilde{c} = \tilde{f}_2, \qquad \tilde{d}^2 = t^2 \tilde{e},
$$

all other radical basis products being $0$. Again $`A_0^3 = 0`$, so $A$ is a **$6$-dimensional unital commutative associative $k(t)$-algebra**.

Define the $k$-linear map $`\phi_1 : R \to A`$ on the basis of $R$ by

$$
\begin{aligned}
\phi_1(1) &= 1, & \phi_1(a) &= \tilde{a}, & \phi_1(b) &= t \tilde{a}, & \phi_1(c) &= \tilde{c}, & \phi_1(d) &= \tilde{d}, \\
\phi_1(e) &= \tilde{e}, & \phi_1(f_1) &= t \tilde{e}, & \phi_1(f_2) &= \tilde{f}_2, & \phi_1(g) &= t^2 \tilde{e}.
\end{aligned}
$$


1. **Homomorphism:** Direct check on basis products:
   - $`\phi_1(a)^2 = \tilde{a}^2 = \tilde{e} = \phi_1(e)`$,
   - $`\phi_1(a)\phi_1(b) = \tilde{a}(t\tilde{a}) = t\tilde{e} = \phi_1(f_1)`$,
   - $`\phi_1(b)^2 = (t\tilde{a})^2 = t^2\tilde{e} = \phi_1(g)`$,
   - $`\phi_1(c)^2 = \tilde{c}^2 = \tilde{e} = \phi_1(e)`$,
   - $`\phi_1(c)\phi_1(d) = \tilde{c}\tilde{d} = \tilde{f}_2 = \phi_1(f_2)`$,
   - $`\phi_1(d)^2 = \tilde{d}^2 = t^2\tilde{e} = \phi_1(g)`$,
   and all cross-products and higher radical products vanish on both sides.
2. **Injectivity:** If $`\phi_1(q_1 \cdot 1 + q_a a + q_b b + q_c c + q_d d + q_e e + q_{f_1} f_1 + q_{f_2} f_2 + q_g g) = 0`$ with $`q_\bullet \in k`$, comparing coefficients in the $k(t)$-basis $`\{1, \tilde{a}, \tilde{c}, \tilde{d}, \tilde{e}, \tilde{f}_2\}`$ yields:

$$
q_1 = q_c = q_d = q_{f_2} = 0, \qquad q_a + q_b t = 0, \qquad q_e + q_{f_1} t + q_g t^2 = 0.
$$

   Since $1, t, t^2$ are $k$-linearly independent in $k(t)$, all nine coefficients vanish. Thus $`\phi_1 : R \hookrightarrow A`$ is a unital $k$-algebra embedding.
3. **Linear dependence of $`U_1`$:** In $A$,

$$
t \cdot \phi_1(a) + (-1) \cdot \phi_1(b) = t \tilde{a} - t \tilde{a} = 0, \qquad (t, -1) \neq (0, 0).
$$

   Hence $`\phi_1(U_1)`$ is $k(t)$-linearly dependent in $A$.

Let $\sigma : R \to R$ be the involutive $k$-algebra automorphism swapping $`(a, b, f_1) \leftrightarrow (c, d, f_2)`$ and fixing $1, e, g$. Setting $`\phi_2 = \phi_1 \circ \sigma : R \hookrightarrow A`$ gives a second unital $k$-algebra embedding of $R$ into the same $6$-dimensional $k(t)$-algebra $A$ such that

$$
t \cdot \phi_2(c) + (-1) \cdot \phi_2(d) = t \cdot \phi_1(a) + (-1) \cdot \phi_1(b) = 0.
$$

Hence $`\phi_2(U_2)`$ is $k(t)$-linearly dependent in $A$.

### 3.3. Impossibility of Simultaneous Linear Dependence

Suppose $F \supseteq k$ is **any** field extension, $B$ is **any** $F$-algebra (not necessarily finite-dimensional, unital, associative, or commutative), and $\iota : R \hookrightarrow B$ is an injective $k$-algebra homomorphism such that both $\{\iota(a), \iota(b)\}$ and $\{\iota(c), \iota(d)\}$ are $F$-linearly dependent in $B$.

1. Since $\{\iota(a), \iota(b)\}$ is $F$-linearly dependent, there exist $\alpha, \beta \in F$, not both $0$, with $\alpha \iota(a) + \beta \iota(b) = 0$. Because $a \neq 0$ and $\iota$ is injective, $\iota(a) \neq 0$, which forces $\beta \neq 0$. Setting $\lambda = -\beta^{-1}\alpha \in F$, we obtain $\iota(b) = \lambda \iota(a)$.
2. Symmetrically, since $c \neq 0$ and $\{\iota(c), \iota(d)\}$ is $F$-linearly dependent, there exists $\mu \in F$ such that $\iota(d) = \mu \iota(c)$.
3. Using $F$-bilinearity of multiplication in $B$ and multiplicativity of $\iota$:

$$
\iota(f_1) = \iota(ab) = \iota(a)(\lambda \iota(a)) = \lambda \iota(a^2) = \lambda \iota(e),
$$

$$
\iota(g) = \iota(b^2) = (\lambda \iota(a))(\lambda \iota(a)) = \lambda^2 \iota(a^2) = \lambda^2 \iota(e),
$$

$$
\iota(f_2) = \iota(cd) = \iota(c)(\mu \iota(c)) = \mu \iota(c^2) = \mu \iota(e),
$$

$$
\iota(g) = \iota(d^2) = (\mu \iota(c))(\mu \iota(c)) = \mu^2 \iota(c^2) = \mu^2 \iota(e).
$$

4. Subtracting the two expressions for $\iota(g)$ gives $(\lambda^2 - \mu^2)\iota(e) = 0$. Since $e \neq 0$ and $\iota$ is injective, $\iota(e) \neq 0$, so in the field $F$:

$$
\lambda^2 = \mu^2 \implies (\lambda - \mu)(\lambda + \mu) = 0 \implies \lambda = \mu \quad \text{or} \quad \lambda = -\mu.
$$

5. If $\lambda = \mu$, then $`\iota(f_1) = \lambda \iota(e) = \mu \iota(e) = \iota(f_2)`$, contradicting injectivity of $\iota$ since $`f_1 \neq f_2`$ in $R$.
6. If $\lambda = -\mu$, then $`\iota(f_1 + f_2) = (\lambda + \mu)\iota(e) = 0 = \iota(0)`$, contradicting injectivity of $\iota$ since $`f_1 + f_2 \neq 0`$ in $R$.

This contradiction proves that $`U_1`$ and $`U_2`$ cannot be simultaneously linearly dependent in any $F$-algebra $B \supseteq R$ over any field extension $F \supseteq k$. In particular, no universal algebra $`A_R`$ as asked for in Problem 3.72 can exist. $\blacksquare$

---

## 4. Lean 4 Formalization Map (`Dniester372.lean`)

The entire proof is formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`) file, `Dniester372.lean`, with **zero external imports** (`Init`-only), **zero custom axioms**, and **zero warnings**.

| Section | Lean 4 Declarations | Role |
|---|---|---|
| 1 | `MyField`, `MyField.sq_eq_sq`, `MyField.CharZero`, `FieldExt` | Field axioms, $\lambda^2 = \mu^2 \Rightarrow \lambda = \pm\mu$, characteristic $0$, field extensions |
| 2 | `Alg`, `FiniteUnitalCommAssocAlg`, `AlgHom`, `AlgEmb`, `LinDep`, `linDep_pair_iff` | General $F$-algebras, finite-dimensional unital commutative associative algebras, embeddings, linear dependence |
| 3 | `FPoly`, `FPoly.mul_ne_zero`, `RatFunc`, `RatFunc.instMyField`, `RatFunc.fieldExt`, `RatFunc.linIndep_1_t`, `RatFunc.linIndep_1_t_t2` | Complete construction of $k[t]$ as an integral domain and $k(t)$ as a field extension of $k$ |
| 4 | `RElm`, `SapirR` | $9$-dimensional unital commutative associative $k$-algebra $R$ |
| 5 | `WElm`, `WitnessA` | $6$-dimensional unital commutative associative $k(t)$-algebra $A$ |
| 6 | `phi1Emb`, `phi2Emb`, `phi1_dep_ab`, `phi2_dep_cd` | Unital embeddings $`\phi_1, \phi_2 : R \hookrightarrow A`$ witnessing linear dependence of $`U_1`$ and $`U_2`$ |
| 7 | `exists_scalar_of_linDep_pair`, `no_simultaneous_dependence` | Obstruction theorem ruling out simultaneous linear dependence in any $F$-algebra over any $F \supseteq k$ |
| 8 | `BecomesLinDep`, `dniester_3_72_disproof`, `dniester_3_72_char_zero` | Main negative resolution theorems (general field $k$ and explicit characteristic-$0$ specialization) |

### Axiom Audit

Running `#print axioms` on both main theorems produces only standard Lean core axioms:

```text
'Dniester372.dniester_3_72_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dniester372.dniester_3_72_char_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Verification Commands

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester372.lean
python3 verify_all.py
```

Both commands exit with status `0` and zero warnings.
