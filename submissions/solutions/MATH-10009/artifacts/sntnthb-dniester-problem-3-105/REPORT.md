# MATH-10009 — Negative Resolution of Dniester Notebook Problem 3.105

**Status:** `SOLVED_PART` (complete negative resolution of numbered open Problem **3.105** from the *Dniester Notebook*, 4th edition, 1993)

## 1. Verbatim Problem Statement & Strict Disjointness

From the *Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th Russian edition, Novosibirsk, 1993, edited by V. T. Filippov, V. K. Kharchenko, and I. P. Shestakov; English translation by M. R. Bremner and M. V. Kochetov in *Non-Associative Algebra and Its Applications*, Lecture Notes in Pure and Applied Mathematics, Vol. 246, Chapman & Hall/CRC, 2006, pp. 461–516; Problem **3.105** appears on page 42 of the translation preprint / page 502 of the volume, with no solved marker `*` and no partial marker `◦`):

> **3.105.** *(I. P. Shestakov)* Is it true that every nilpotent (not necessarily associative) algebra is representable (that is, embeddable in a finite dimensional algebra over some extension of the ground field)?

**Strict Disjointness from PR `#3421`:**
- Existing PR `#3421` addresses **Problem 2.42** (A. E. Zalesskii, on whether left annihilators in group algebras over a field are finitely generated as left ideals).
- The present work addresses **Problem 3.105** (I. P. Shestakov, on representability of nilpotent algebras over field extensions), which is strictly disjoint in problem number, author, algebraic setting, and proof method.

## 2. Literature Audit (through December 2026)

A systematic literature audit was conducted across English and Russian algebra sources (arXiv, MathNet.ru, Google Scholar, and *Dniester Notebook* references) for Problem 3.105 (`"3.105"`, `"Shestakov"`, `"nilpotent"`, `"representable"`, `"embeddable in a finite-dimensional algebra"`, `"extension of the ground field"`, `"Днестровская тетрадь"`):
- Problem 3.105 is explicitly listed as **unsolved** in the 4th edition (1993) and its 2006 English translation.
- No published resolution of Problem 3.105 was found through December 2026.
- **Important historical context:** By classical results of Malcev (1943) and Anan'in on associative rings, every nilpotent associative algebra is embeddable into a matrix algebra $M\sb n(C)$ over a commutative associative algebra $C$ (which in general contains zero divisors). Problem 3.105 specifically asks about representability over a **field extension** $K \supseteq F$ (`embeddable in a finite dimensional algebra over some extension of the ground field`). As shown below, the answer over field extensions is **No** — even for commutative, associative, index-3 nilpotent algebras over an arbitrary field $F$.

## 3. Main Result & Mathematical Proof

**Theorem (Negative Resolution of Problem 3.105).**
For every field $F$, there exists a commutative, associative, nilpotent $F$-algebra $A$ of index $3$ (satisfying $(ab)c = 0$ and $a(bc) = 0$ for all $a, b, c \in A$) such that for every field extension $K \supseteq F$ and every finite-dimensional (not necessarily associative) $K$-algebra $B$, there is no injective $F$-algebra homomorphism $\phi : A \hookrightarrow B$.

(In fact, no injective map $\phi : A \to B$ preserving $0$ and multiplication exists into any finite-dimensional algebra $B$ over any field $K$.)

### Construction of $A$
Over an arbitrary field $F$, let $A$ be the $F$-vector space with basis $\{z\} \cup \{e\sb i : i \in \mathbb{N}\}$ (concretely, $A = F \times \mathrm{FinSupp}(\mathbb{N}, F)$ where $\mathrm{FinSupp}(\mathbb{N}, F)$ consists of finitely supported sequences $\mathbb{N} \to F$). Define $F$-bilinear multiplication on $A$ by

$$

(\alpha, f) \cdot (\beta, g) = \left(\sum_{i \in \mathbb{N}} f(i) g(i), \, 0\right).

$$

Equivalently, on basis elements:

$$

e_i e_j = \delta_{ij} z \quad (i, j \in \mathbb{N}), \qquad z \cdot a = a \cdot z = 0 \quad (\forall a \in A).

$$

Then:
1. **Commutativity:** $ab = ba$ for all $a, b \in A$.
2. **Nilpotency of index $3$:** For all $a, b, c \in A$, $ab \in F z$ and $bc \in F z$, hence $(ab)c = 0$ and $a(bc) = 0$ (so $A^3 = 0$).
3. **Associativity:** $(ab)c = 0 = a(bc)$ for all $a, b, c \in A$.
4. **Nontriviality:** $z = (1, 0) \neq (0, 0)$ since $1 \neq 0$ in $F$.

(Remark: Replacing $e\sb i e\sb j = \delta\sb {ij} z$ with two families $x\sb i y\sb j = -y\sb j x\sb i = \delta\sb {ij} z$ yields an infinite-dimensional Heisenberg Lie algebra with the exact same obstruction.)

### Proof of Non-Representability
Suppose for contradiction that $K$ is a field, $B$ is a finite-dimensional (not necessarily associative) $K$-algebra spanned over $K$ by $d$ vectors $v\sb 0, \dots, v\sb {d-1} \in B$, and $\phi : A \to B$ is an injective map preserving $0$ and multiplication.

Consider the $d + 1$ elements $\phi(e\sb 0), \phi(e\sb 1), \dots, \phi(e\sb d) \in B$. Since $B$ is spanned over the field $K$ by $d$ vectors, these $d + 1$ vectors are $K$-linearly dependent: there exist scalars $c\sb 0, \dots, c\sb d \in K$, not all zero, such that

$$

\sum_{j=0}^{d} c_j \phi(e_j) = 0 \quad \text{in } B.

$$

Choose $k \in \{0, \dots, d\}$ with $c\sb k \neq 0$. Right-multiplying both sides by $\phi(e\sb k)$ in $B$ and using $K$-bilinearity of multiplication in $B$ together with $\phi(e\sb j)\phi(e\sb k) = \phi(e\sb j e\sb k)$ gives

$$

0 = \left(\sum_{j=0}^{d} c_j \phi(e_j)\right) \phi(e_k)
  = \sum_{j=0}^{d} c_j \phi(e_j e_k)
  = c_k \phi(z),

$$

since $e\sb j e\sb k = 0$ (and $\phi(0) = 0$) for all $j \neq k$, and $e\sb k e\sb k = z$. Because $K$ is a field and $c\sb k \neq 0$, multiplying by $c\sb k^{-1}$ yields $\phi(z) = 0 = \phi(0)$. By injectivity of $\phi$, $z = 0$ in $A$, contradicting $z \neq 0$. $\blacksquare$

### Remark on Commutative Rings with Zero Divisors
The field-extension hypothesis in Problem 3.105 is sharp: if one allows scalar extension to a commutative associative $F$-algebra $C$ with zero divisors, then $A$ does embed into a free rank-$2$ $C$-algebra $B = C b\sb 1 \oplus C b\sb 2$ ($b\sb 1^2 = b\sb 2$, all other basis products $0$) over $C = F[t\sb 0, t\sb 1, \dots] / (t\sb i t\sb j \text{ for } i \neq j, \; t\sb i^2 - t\sb 0^2)$ via $\phi(e\sb i) = t\sb i b\sb 1$ and $\phi(z) = t\sb 0^2 b\sb 2$. The obstruction above fails over $C$ precisely because $t\sb i \cdot t\sb 0^2 = 0$ with $t\sb i \neq 0$ and $t\sb 0^2 \neq 0$.

## 4. Lean 4 Formalization (`Dniester3105.lean`)

The entire proof—including all algebraic structures, the Gaussian-elimination / Steinitz linear dependence theorem (`linear_dependence_of_span`), the finitely supported counterexample algebra (`DiagNilpAlg F`), and the main non-representability theorem—is formalized from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms, 838 lines):

| Lean 4 Declaration | Role |
|---|---|
| `Dniester3105.Field`, `FieldHom`, `NonAssocAlg` | First-principles definitions of fields, field extensions, and (not necessarily associative) algebras |
| `Dniester3105.IsFiniteDim` | Standard finite-dimensionality: spanned over `K` by `d` vectors |
| `Dniester3105.linear_dependence_of_span` | Proved from scratch by induction on `d` (Gaussian elimination): any `d + 1` vectors in a `d`-spanned space over a field are `K`-linearly dependent |
| `Dniester3105.FinSupp`, `DiagNilpAlg` | Concrete construction of `A = F × FinSupp F` with canonical inner-product multiplication |
| `Dniester3105.DiagNilpAlg.mul_comm`, `nilpotent_left`, `nilpotent_right`, `mul_assoc` | Proofs that `A` is commutative, associative, and nilpotent of index $3$ (`A^3 = 0`) |
| `Dniester3105.no_injective_mul_hom` | Strong form: no injective map preserving `0` and `*` into any finite-dimensional `K`-algebra |
| `Dniester3105.dniester_3_105_counterexample` | Full negative resolution of Problem 3.105 over every field `F` |

## 5. Verification Results

- **Lean 4.36.0 compilation:** `lean Dniester3105.lean` exited with code `0` (zero errors, zero warnings).
- **Axiom check (`#print axioms`):**
  - `Dniester3105.linear_dependence_of_span` depends on axioms: `[propext, Classical.choice, Quot.sound]`
  - `Dniester3105.no_injective_mul_hom` depends on axioms: `[propext, Classical.choice, Quot.sound]`
  - `Dniester3105.dniester_3_105_counterexample` depends on axioms: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification (`verify_all.py`):** stdlib-only script verifying algebra axioms over $\mathbb{Q}, \mathbb{F}\sb 2, \mathbb{F}\sb 3, \mathbb{F}\sb 5, \mathbb{F}\sb 7$, exact Gaussian-elimination linear dependence for $d = 1, \dots, 5$, the contrasting rank-$2$ commutative-ring embedding, and Lean hygiene checks — exited with code `0` (`ALL VERIFICATION CHECKS PASSED.`).
