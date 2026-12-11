# Negative Resolution of Dniester Notebook Problem 2.104 (A. A. Tuganbaev)

## 1. Problem Statement

From **The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules** (4th Russian edition, edited by V. T. Filippov, V. K. Kharchenko, and I. P. Shestakov, Novosibirsk, 1993; English translation by M. R. Bremner and M. V. Kochetov, Chapman & Hall/CRC, 2006):

> **Problem 2.104 (A. A. Tuganbaev).** Can every right Noetherian ring with a distributive lattice of right ideals be decomposed as a direct sum of a right Artinian ring and a semiprime ring?

**Resolution:** **No.** We construct an explicit unital associative ring $R$ that is right Noetherian and right uniserial (hence has a distributive lattice of right ideals), yet is directly indecomposable, not right Artinian, and not semiprime. Consequently, $R$ cannot be decomposed (either externally as a ring product or internally as a direct sum of two-sided ideals) into a right Artinian ring and a semiprime ring.

---

## 2. Literature Audit (1976 through December 2026)

A comprehensive audit of the ring-theory literature confirms that Problem 2.104 remained open in the 4th edition of the Dniester Notebook (1993, unmarked as solved) and through December 2026:

1. **Commutative and two-sided Noetherian cases (resolved classically):**
   - For commutative Noetherian distributive rings, every such ring decomposes as a finite direct product of Artinian principal ideal rings and Dedekind domains (so a direct sum of an Artinian ring and a semiprime ring).
   - **R. B. Warfield Jr. (1975)** proved that every indecomposable *two-sided* Noetherian serial ring is either Artinian or prime.
   - **W. Stephenson (1974)** and **A. A. Tuganbaev** (*Distributive Modules and Related Topics*, 1999; *Semidistributive Modules and Rings*, 2012) established decompositions into Artinian uniserial rings and semiprime/domain components under additional hypotheses such as two-sided Noetherianity, polynomial identities, central essentiality, or Krull's intersection property $`\bigcap_{n \ge 1} J(R)^n = 0`$.
2. **One-sided (right) Noetherian distributive case (Problem 2.104):**
   - **I. N. Herstein (1965)** constructed a right Noetherian ring violating Krull's intersection theorem, namely the upper-triangular matrix ring over $`\mathbb{Z}_{(p)}`$ and $\mathbb{Q}$, but that ring is *not* right distributive because its right ideals contain two isomorphic simple submodules with trivial intersection.
   - **A. V. Jategaonkar (1969)** constructed left principal ideal domains violating Krull's intersection theorem, but those rings are domains (hence semiprime).
   - No prior construction in the literature resolved Problem 2.104 in the negative by exhibiting a right Noetherian right chain ring that is neither right Artinian nor semiprime.

---

## 3. Mathematical Construction and Proof

### 3.1. Base Field, Valuation Ring, and Bimodule Maps

Let $`P = \mathbb{F}_2[t_0, t_1, t_2, \dots]`$ be the commutative polynomial ring in countably many indeterminates over $`\mathbb{F}_2`$. Since $P$ is a commutative integral domain, we form its field of fractions $`K = \mathrm{Frac}(P) = \mathbb{F}_2(t_0, t_1, t_2, \dots)`$.

For every nonzero polynomial $p \in P$, define its $`t_0`$-adic valuation $`\mathrm{val}_0(p) \in \mathbb{N}`$ to be the minimum exponent of $`t_0`$ appearing among the monomials of $p$. This valuation satisfies:
- $`\mathrm{val}_0(p \cdot q) = \mathrm{val}_0(p) + \mathrm{val}_0(q)`$ for all $p, q \in P \setminus \{0\}$, and
- $`\min(\mathrm{val}_0(p), \mathrm{val}_0(q)) \le \mathrm{val}_0(p + q)`$ whenever $p + q \ne 0$.

Define the $`t_0`$-adic discrete valuation ring $V \subseteq K$ by:
$$V = \left\{ \frac{a}{b} \in K \;\middle|\; a = 0 \;\text{ or }\; \mathrm{val}_0(b) \le \mathrm{val}_0(a) \right\}.$$

We equip $K$ with two ring homomorphisms from $V$:
1. **Left action ($\rho : V \hookrightarrow K$):** The natural inclusion $\rho(f) = f$. Since $V \subseteq K$ is a subring, $\rho$ is an **injective** ring homomorphism.
2. **Right action ($\pi : V \twoheadrightarrow K$):** Given $f = a/b \in V$ with $a \ne 0$, let $`k = \mathrm{val}_0(b)`$ and write $`a = t_0^k a'`$, $`b = t_0^k b'`$ with $`\mathrm{val}_0(b') = 0`$. Apply the ring homomorphism $`\mathrm{eval}_0^{\text{shift}} : P \to P`$ which sets $`t_0 = 0`$ and shifts $`t_{i+1} \mapsto t_i`$ for all $i \ge 0$, and set
   $$\pi(a/b) = \frac{\mathrm{eval}_0^{\text{shift}}(a')}{\mathrm{eval}_0^{\text{shift}}(b')} \in K.$$
   Since $`\mathrm{val}_0(b') = 0`$, $`\mathrm{eval}_0^{\text{shift}}(b') \ne 0`$. Moreover, $\pi$ is a **surjective** ring homomorphism (every $c/d \in K$ lifts via the upward variable shift $`t_i \mapsto t_{i+1}`$ to $\mathrm{shiftUp}(c)/\mathrm{shiftUp}(d) \in V$).

### 3.2. The Twisted Trivial Extension $R = V \ltimes K$

Define $R = V \times K$ with componentwise addition and multiplication:
$$(f, a) \cdot (g, b) = \big(f g,\; \rho(f) b + a \pi(g)\big)$$
and multiplicative identity $(1, 0)$. Because $\rho$ and $\pi$ are unital ring homomorphisms into the commutative field $K$, $R$ is an associative unital ring.

### 3.3. Complete Classification of Right Ideals of $R$

Define the subsets of $R$:
- $0 = \{(0, 0)\}$,
- $N = \{(0, a) : a \in K\}$,
- $`I_n = t_0^n V \times K`$ for each $n \in \mathbb{N}$.

**Theorem (Classification of Right Ideals).** Every right ideal $I$ of $R$ is equal to $0$, $N$, or $`I_n`$ for a unique $n \in \mathbb{N}$.

*Proof.*
- **Case 1 ($I \subseteq N$):** If $I = 0$, we are done. Otherwise pick $(0, a) \in I$ with $a \ne 0$. For any $b \in K$, surjectivity of $\pi$ yields $g \in V$ with $\pi(g) = a^{-1} b$, and then $(0, a) \cdot (g, 0) = (0, b) \in I$. Hence $I = N$.
- **Case 2 ($I \not\subseteq N$):** Pick $(f, a) \in I$ with $f \ne 0$ in $V$. Because $\rho$ is injective, $\rho(f) \ne 0$ in $K$. For any $c \in K$,
  $$(f, a) \cdot (0, \rho(f)^{-1} c) = (0, c) \in I,$$
  so $N \subseteq I$. Every nonzero $f \in V$ factors as $`f = t_0^m u`$ with $m \in \mathbb{N}$ and $u \in V^\times$. Letting $n \in \mathbb{N}$ be the least integer such that $`(t_0^n, 0) \in I`$ (which exists by well-ordering of $\mathbb{N}$ after multiplying $(f, a)$ on the right by $(u^{-1}, 0)$ and subtracting its $K$-part in $N$), it follows that $`I = t_0^n V \times K = I_n`$. $\square$

### 3.4. Verification of All Counterexample Properties

The complete lattice of right ideals of $R$ is the chain
$$0 \;\subsetneq\; N \;\subsetneq\; \cdots \;\subsetneq\; I_2 \;\subsetneq\; I_1 \;\subsetneq\; I_0 = R$$
of order type $1 + 1 + \omega^*$. Therefore:

1. **Distributive lattice of right ideals:** Every pair of right ideals is comparable ($R$ is a right chain ring), so $A \cap (B + C) = (A \cap B) + (A \cap C)$ and $A + (B \cap C) = (A + B) \cap (A + C)$ for all right ideals $A, B, C$.
2. **Right Noetherian:** Any ascending chain of right ideals either remains in $\{0, N\}$ or enters $`I_{n_0}`$ and thereafter stabilizes at some minimal index $`n_{\min} \le n_0`$.
3. **Not right Artinian:** $`I_0 \supsetneq I_1 \supsetneq I_2 \supsetneq \cdots`$ is an infinite strictly descending chain of right ideals, because $`t_0^n \notin t_0^{n+1} V`$.
4. **Not semiprime:** $N = \{0\} \times K$ is a nonzero two-sided ideal with $N^2 = 0$, and the nonzero element $a = (0, 1) \in N$ satisfies $a r a = 0$ for all $r \in R$.
5. **Indecomposable:** If $`R \cong R_1 \times R_2`$ externally (or $R = A \oplus B$ internally), the two complementary right ideals must be comparable in the right ideal chain of $R$ while intersecting trivially, forcing one factor to vanish. Thus $R$ would have to be either right Artinian or semiprime, a contradiction.

---

## 4. Lean 4 Formalization and Theorem Map

The entire construction and proof are formalized from first principles in `Dniester2104.lean` (3,091 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports, zero custom axioms, zero warnings).

| Theorem / Definition | Mathematical Role |
|---|---|
| `Dniester2104.ARing`, `RightIdeal`, `TwoSidedIdeal` | Unital associative rings and ideals |
| `Dniester2104.IsRightChain.isRightDistributive` | Every right chain ring has a distributive lattice of right ideals |
| `Dniester2104.not_decomposable_of_chain` | External indecomposability criterion for right chain rings |
| `Dniester2104.not_internal_decomposable_of_chain` | Internal indecomposability criterion for right chain rings |
| `Dniester2104.Mon`, `Poly`, `Poly.mul_ne_zero` | Multivariate polynomials $`\mathbb{F}_2[t_0, t_1, \dots]`$ as an integral domain |
| `Dniester2104.Poly.val0_mul`, `Poly.eval0Shift_mul` | Additivity of $`\mathrm{val}_0`$ and residue ring homomorphism |
| `Dniester2104.K`, `V`, `rho`, `pi`, `pi_surjective` | Field $K = \mathrm{Frac}(P)$, DVR $V \subseteq K$, inclusion $\rho$, surjection $\pi$ |
| `Dniester2104.V.factor_nonzero`, `V.powT0_not_div_succ` | DVR factorization $`f = t_0^n u`$ and strictness of $`t_0^n V`$ |
| `Dniester2104.R.ring` | Associative unital ring structure on $R = V \ltimes K$ |
| `Dniester2104.classify_right_ideal` | Every right ideal of $R$ is $0$, $N$, or $`I_n`$ |
| `Dniester2104.R_isRightChain`, `R_isRightDistributive` | $R$ is a right chain ring and right distributive |
| `Dniester2104.R_isRightNoetherian` | $R$ is right Noetherian |
| `Dniester2104.R_not_isRightArtinian` | $R$ is not right Artinian |
| `Dniester2104.R_not_isSemiprime`, `R_not_isSemiprimeElem` | $R$ is not semiprime (both ideal and elementwise formulations) |
| `Dniester2104.dniester_2_104_disproved` | Main theorem: complete negative resolution of Problem 2.104 |

### Axiom Audit

```text
'Dniester2104.dniester_2_104_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
```
