# FORM-20215: Formal Disproof of Conjecture 1.7 (Part B) and Conjecture 1.6 (LND & LNED Clauses) in Wenhua Zhao (`arXiv:1701.05992`)

## Verdict

**`SOLVED_COMPLETE`** (for **Conjecture 1.7, Part B — The Idempotent Conjecture, Part B** in full, and **Conjecture 1.6 — The LNED Conjecture**, including its previously open **locally nilpotent $K$-derivation (LND)** clause).

---

## 1. Exact Problem Statements (Verbatim from `arXiv:1701.05992`)

Source: Wenhua Zhao, "Some Open Problems on Locally Finite or Locally Nilpotent Derivations and $\mathcal E$-Derivations", `arXiv:1701.05992` (published in *Communications in Contemporary Mathematics* 20(04), 2018). Verbatim TeX source inspected directly from `arXiv:1701.05992`.

- **Definition 1.1** (`1701.05992.tex`, lines 322–334):
  Let $\vartheta$ represent `left`, `right`, or `two-sided`. An $R$-subspace $V$ of an $R$-algebra $\mathcal A$ is a $\vartheta$-Mathieu subspace ($\vartheta$-MS) of $\mathcal A$ if for all $a, b, c \in \mathcal A$ with $a^m \in V$ for all $m \ge 1$:
  1. $b a^m \in V$ for all $m \gg 0$, if $\vartheta = \mathrm{left}$;
  2. $a^m c \in V$ for all $m \gg 0$, if $\vartheta = \mathrm{right}$;
  3. $b a^m c \in V$ for all $m \gg 0$, if $\vartheta = \mathrm{two\text{-}sided}$.

- **Conjecture 1.6 (The LNED Conjecture)** (`1701.05992.tex`, lines 407–412):
  Let $K$ be a field of characteristic zero, $\mathcal A$ a $K$-algebra, and $\delta$ a locally nilpotent $K$-derivation or locally nilpotent $\mathcal E$-derivation over $K$ of $\mathcal A$. Then for every $\vartheta$-ideal $I$ of $\mathcal A$, the image $\delta(I)$ of $I$ under $\delta$ is a $\vartheta$-MS of $\mathcal A$.

- **Conjecture 1.7 (The Idempotent Conjecture)** (`1701.05992.tex`, lines 444–453):
  Let $K$ be a field of characteristic zero, $\mathcal A$ a $K$-algebra, and $\delta$ a $K$-derivation or $\mathcal E$-derivation over $K$ of $\mathcal A$. Then:
  - **A)** If $\delta$ is LF, then for all idempotents $e \in \mathrm{im}\,\delta$, the principal ideal $(e)$ is contained in $\mathrm{im}\,\delta$;
  - **B)** If $\delta$ is LN, then for every $\vartheta$-ideal $I$ of $\mathcal A$ and every idempotent $e \in \delta(I)$, the principal $\vartheta$-ideal $(e)_\vartheta$ is contained in $\delta(I)$.

---

## 2. Literature Audit Through December 2026

| Problem in `arXiv:1701.05992` | Prior Status (through Dec 2026) | Overlap Check |
|---|---|---|
| **Conjecture 1.5 (LFED Conjecture)** | Noncommutative case (both derivations and $\mathcal E$-derivations) disproved by open PR `#2359` on `Okidoki9903/unsolved-science` using $M_2(\mathbb Q[t, t^{-1}])$. PR `#1803` is a catalog/brief entry only. Commutative case remains open. | **Excluded** (untouched here). |
| **Conjecture 1.6 (LNED Conjecture) — $\mathcal E$-derivation clause** | Disproved in Oct 2026 by P. Graham on $K[x]$ with $\delta_c(f)(x) = f(x) - f(x+c)$ and $J_c = (x(x - c/2))$. | Also disproved here via an independent idempotent obstruction. |
| **Conjecture 1.6 (LNED Conjecture) — LND clause** | **OPEN** — zero prior proof or disproof through Dec 2026. | **DISPROVED HERE** (for both $\vartheta = \mathrm{left}$ and $\vartheta = \mathrm{right}$). |
| **Conjecture 1.7, Part B (Idempotent Conjecture, Part B)** | **OPEN** — zero prior proof or disproof through Dec 2026. Zhao (`arXiv:1701.05993`) only proved $(e) \subseteq \mathrm{im}\,\delta$ for $I = \mathcal A$ when $e \in \mathcal A^\delta \cap \mathrm{im}\,\delta$; Graham's $K[x]$ example has no nontrivial idempotents; PR `#2359`'s $M_2(\mathbb Q[t, t^{-1}])$ example has no nonzero idempotents in $\mathrm{im}\,\delta$ and no nonzero LN derivations. | **DISPROVED HERE IN FULL** (both LND and LN $\mathcal E$-derivation, both $\vartheta = \mathrm{left}$ and $\vartheta = \mathrm{right}$). |
| **Conjecture 1.7, Part A (Idempotent Conjecture, Part A)** | Commutative case proved by Zhao (`arXiv:1701.05993`); noncommutative case with $e \notin \mathcal A^\delta$ remains open. | Remains open. |
| **Conjectures 4.1 & 4.3 (Grading / GeneralDK)** | Noncommutative case refuted by the same Laurent-matrix mechanism as PR `#2359`; commutative case remains open. | **Excluded**. |

---

## 3. The Counterexample and Proof

Let $K$ be **any** field of characteristic zero (instantiated concretely at $K = \mathbb Q$ in Lean 4), and let $\mathcal A = M_2(K[x])$ be the associative unital $K$-algebra of $2 \times 2$ matrices over the polynomial ring $K[x]$.

Define two **locally nilpotent** operators on $\mathcal A$:
1. **Locally nilpotent $K$-derivation:** $D = \frac{d}{dx}$ applied entrywise.
   - $D$ is $K$-linear and satisfies the Leibniz rule $D(AB) = D(A)B + A D(B)$.
   - For any $A \in M_2(K[x])$ of maximum entry degree $d$, $D^{d+1}(A) = 0$.
2. **Locally nilpotent $\mathcal E$-derivation over $K$:** $\delta = I - \phi$ where $\phi(f)(x) = f(x+1)$ applied entrywise.
   - $\phi$ is a $K$-algebra endomorphism, so $\delta$ satisfies Eq. (1.1): $\delta(AB) = \delta(A)B + A\delta(B) - \delta(A)\delta(B)$.
   - $\delta$ strictly decreases the degree of every nonzero polynomial, so $\delta^{d+1}(A) = 0$.

### Left-Ideal Counterexample ($\vartheta = \mathrm{left}$)

Define the generator $P \in \mathcal A$, principal left ideal $I_L = \mathcal A \cdot P$, idempotent $e = E_{11}$, and obstruction $b$:

$$
P = \begin{pmatrix} x & 1 \\ 0 & 0 \end{pmatrix}, \qquad
I_L = \left\{ \begin{pmatrix} x a(x) & a(x) \\ x c(x) & c(x) \end{pmatrix} : a, c \in K[x] \right\}, \qquad
e = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad
b = \begin{pmatrix} x & 0 \\ 0 & 0 \end{pmatrix}.
$$

1. **Idempotent in the image:** $e^2 = e$, and $e^m = e$ for all $m \ge 1$.
   - $P \in I_L$ and $D(P) = e \in D(I_L)$.
   - $-P \in I_L$ and $\delta(-P) = e \in \delta(I_L)$ since $-(x - (x+1)) = 1$ and $-(1 - 1) = 0$.
2. **Obstruction in the principal left ideal $(e)_{\mathrm{left}}$:** For every $m \ge 1$, $b e^m = b e = b$.
   - **Not in $D(I_L)$:** Every element of $D(I_L)$ has top row $((x a(x))', a'(x))$. If this equals $(x, 0)$, then $a'(x) = 0$. Since $\mathrm{char}(K) = 0$, $a(x) \in K$ is constant, whence $(x a(x))' = a(x) \in K$, contradicting $(x a(x))' = x \notin K$.
   - **Not in $\delta(I_L)$:** Every element of $\delta(I_L)$ has top row $(\delta(x a(x)), \delta(a(x)))$. If this equals $(x, 0)$, then $\delta(a) = 0$, i.e., $a(x+1) = a(x)$. Since $\mathrm{char}(K) = 0$, $a(x) \in K$ is constant, whence $\delta(x a(x)) = -a(x) \in K$, contradicting $\delta(x a(x)) = x \notin K$.

Thus:
- The principal left ideal $\mathcal A e$ is contained in neither $D(I_L)$ nor $\delta(I_L)$ (**disproving Conjecture 1.7, Part B** for both LND and LN $\mathcal E$-derivations).
- Neither $D(I_L)$ nor $\delta(I_L)$ is a left-MS of $\mathcal A$ (**disproving Conjecture 1.6** for both LND and LN $\mathcal E$-derivations).

### Right-Ideal Counterexample ($\vartheta = \mathrm{right}$)

Taking the transpose generator $P^T$ and principal right ideal $I_R = P^T \cdot \mathcal A$:

$$
P^T = \begin{pmatrix} x & 0 \\ 1 & 0 \end{pmatrix}
$$

gives $D(P^T) = e \in D(I_R)$, $\delta(-P^T) = e \in \delta(I_R)$, and $e^m b = b \notin D(I_R) \cup \delta(I_R)$ for all $m \ge 1$, refuting the $\vartheta = \mathrm{right}$ clauses identically.

---

## 4. Formal Verification & Artifacts

Repository files:

- **`Disproof_LNED_Idempotent.lean`** (2,070 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero warnings):
  - Constructs the rational field `Q` from scratch as a quotient of `RawQ` and proves `CharZeroField Q`.
  - Constructs `Poly K` and `Mat2 (Poly K)` for any `CharZeroField K`, proves all `KAlgebra`, `KDerivation`, `KEDerivation`, `IsLocallyNilpotent`, `LeftIdeal`, and `RightIdeal` axioms from first principles.
  - Formally proves all 8 disproof theorems:
    - `ZhaoDisproof.disproof_Conjecture_1_7_PartB_LND_Left`
    - `ZhaoDisproof.disproof_Conjecture_1_7_PartB_LND_Right`
    - `ZhaoDisproof.disproof_Conjecture_1_7_PartB_LNED_Left`
    - `ZhaoDisproof.disproof_Conjecture_1_7_PartB_LNED_Right`
    - `ZhaoDisproof.disproof_Conjecture_1_6_LND_Left`
    - `ZhaoDisproof.disproof_Conjecture_1_6_LND_Right`
    - `ZhaoDisproof.disproof_Conjecture_1_6_LNED_Left`
    - `ZhaoDisproof.disproof_Conjecture_1_6_LNED_Right`
  - **Compilation check (`lean` v4.36.0):** Exited with code `0`, zero errors, zero warnings.
  - **`#print axioms` output for all 8 theorems:** `[propext, Classical.choice, Quot.sound]`.
- **`verify_all.py`**: Portable stdlib-only Python script independently verifying all algebraic identities in exact `Fraction` arithmetic and auditing the Lean file for zero banned tokens. Passed with exit code `0`.
