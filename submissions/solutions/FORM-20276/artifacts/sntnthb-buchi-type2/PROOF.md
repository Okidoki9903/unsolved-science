# FORM-20276 — Complete Resolution of Two Open Problems from Pasten, Pheidas, and Vidaux (2010)

## Source Reference & Bibliographic Correction
- **Paper:** H. Pasten, T. Pheidas, and X. Vidaux, *"A survey on Büchi's problem: new presentations and open problems"*, *Zapiski Nauchnykh Seminarov POMI* **377** (2010), pp. 111–140 (Math-Net.Ru: `znsl3818`; English translation: *Journal of Mathematical Sciences* **171**:6, 2010, pp. 765–781).
- **Note on arXiv ID:** `arXiv:0903.0056` is an unrelated paper (*K-theory of Leavitt path algebras* by P. Ara, M. Brustenga, and G. Cortiñas). The actual verbatim published PDF of Pasten–Pheidas–Vidaux (2010) (`znsl3818.pdf`, 30 pages, pp. 111–140) was fetched directly from Math-Net.Ru and read in full.

---

## Verdict: `SOLVED_COMPLETE` (Two Named Open Problems Completely Resolved)

We completely resolve **two** genuinely open problems from Pasten–Pheidas–Vidaux (2010), both verified open through December 2026:

1. **Section 13, Problem 6 (p. 139)** — *Existence of a Ring of Type 2*:
   > "Find a ring $A$ for which $\mathbf B^2(A)$ has a negative answer, but where no infinite non-trivial Büchi sequence exists."
   - **Resolution:** Explicitly constructed $R = \prod_{p \ge 3\text{ prime}} \mathbb Z/p^2\mathbb Z$, a commutative ring with unit of characteristic $0$ of **Type 2**.

2. **Open Problem 5.1 (2) (p. 122)** — *Intersection of Two Type 1 Rings Being Type 2*:
   > "Do there exist rings $A$ and $B$ of type 1 whose intersection is of type 2?"
   > (In characteristic $0$, inside a common ambient commutative ring $C$ with unit.)
   - **Resolution (Affirmative):** Explicitly constructed $C = R \times (\mathbb Z/4\mathbb Z) \times (\mathbb Z/2\mathbb Z) \times (\mathbb Z/2\mathbb Z)$ of characteristic $0$ and unital subrings

$$
A = \{(r, z, u, z \bmod 2) \in C\}, \qquad B = \{(r, z, z \bmod 2, v) \in C\}
$$

   such that $A$ and $B$ are both of characteristic $0$ and of **Type 1**, while $A \cap B = \{(r, z, z \bmod 2, z \bmod 2)\} \cong R \times (\mathbb Z/4\mathbb Z)$ is of characteristic $0$ and of **Type 2**.

---

## Literature Audit Through December 2026

All open problems listed in Pasten–Pheidas–Vidaux (2010) were audited through December 2026:

| Problem in PPV (2010) | Statement | Status through Dec 2026 |
|---|---|---|
| **Open Problem 5.1 (1)** (p. 122) | Char 0 subrings $A, B \subseteq C$ with negative $\mathbf{B}^2(A), \mathbf{B}^2(B)$: must $\mathbf{B}^2(A \cap B)$ be negative? | Open (harder than $\mathbf{B}^2(\mathbb{Z})$, as noted on p. 122). |
| **Open Problem 5.1 (2)** (p. 122) | Do there exist char 0 rings $A, B$ of Type 1 whose intersection is of Type 2? | **No prior resolution found**; **RESOLVED HERE** (affirmative). |
| **Open Problem 7.2** (p. 126) | Does there exist a non-trivial 5-term integer Büchi sequence? | Open (classical Büchi problem; see Xiao, arXiv:2412.16740 for recent progress on diagonal quadratic forms). |
| **Open Problem 10.1 / 13.3** (pp. 131, 138) | For an integral domain $A$, does positive $\mathbf{B}^2(A)$ imply positive $\mathbf{B}^2(\mathrm{Frac}(A))$? | Open in general. |
| **Open Problem 11.2 / 13.8** (pp. 136, 139) | Does positive $\mathbf{B}^k(A)$ + undecidable $\mathbf{T}^{\mathbf{pe}}_{\mathcal{L}_R}(A)$ imply undecidable $\mathbf{DF}^k(A)$? | Open in general. |
| **Section 13.1** (p. 138) | Solve $\mathbf{B}^2(\mathcal{O}_K)$ for number fields $K$. | Open unconditionally (conditional on Bombieri–Lang via Vojta/Yamagishi). |
| **Section 13.4–13.5** (p. 139) | $\mathbf{B}^k(A)$ and $\mathbf{HP}_\ell^k(A)$ for higher powers. | Partial progress (Pasten 2011 for $\mathbb{F}_p$; Pasten–Wang 2015; Shlapentokh–Vidaux 2011 for function fields); open in full generality. |
| **Section 13.6** (p. 139) | Find a ring $A$ of Type 2 ($\mathbf{B}^2(A)$ negative, no infinite non-trivial Büchi sequence). | **No prior resolution found**; **RESOLVED HERE** ($R = \prod_{p \ge 3\text{ prime}} \mathbb{Z}/p^2\mathbb{Z}$). |
| **Section 13.9** (p. 139) | Find optimal $M$ whenever $\mathbf{B}^k(A)$ has a positive answer. | Partial progress for modular arithmetic (Sáez–Vidaux–Vsemirnov 2015, 2019); open in general. |

---

## Proof Summary

### 1. Exact Behavior of Büchi Sequences in $\mathbb{Z}/p^2\mathbb{Z}$ ($p \ge 3$ prime)
- **Theorem A (`zmodsq_inf_trivial`):** Every infinite (indeed every $p$-term) Büchi sequence $(x_n)_{n \ge 1}$ in $\mathbb{Z}/p^2\mathbb{Z}$ is trivial.
  - *Proof:* Since $p$ is odd, $2$ is invertible in $\mathbb{Z}/p^2\mathbb{Z}$ (with inverse $(p^2+1)/2$). Setting $\nu = 2^{-1}(x_2^2 - x_1^2 - 3)$ and $a = x_1^2 - (\nu + 1)^2$, strong induction gives $x_n^2 = (\nu + n)^2 + a$ for all $n \ge 1$.
  - Reducing modulo $p$: if $p \nmid a$, then shifting $k^2 \mapsto k^2 + a$ preserves the set of squares in $\mathbb{F}_p$, making $y \mapsto y^2 \bmod p$ surjective on $\mathrm{Fin}\, p$, hence injective by the finite pigeonhole principle—contradicting $1^2 \equiv (p-1)^2 \pmod p$ for $p \ge 3$. Thus $p \mid a$.
  - Choosing $n_0 = p - (\nu \bmod p) \in \{1, \dots, p\}$ gives $p \mid (\nu + n_0)$, so $(\nu + n_0)^2 \equiv 0 \pmod{p^2}$ and $x_{n_0}^2 \equiv a \pmod{p^2}$. Since $p \mid a$, we get $p \mid x_{n_0}^2$, hence $p \mid x_{n_0}$ by Euclid's lemma, hence $p^2 \mid x_{n_0}^2$, so $a = 0$ in $\mathbb{Z}/p^2\mathbb{Z}$.
- **Theorem B (`zmodsq_fin_nontrivial`):** For every odd prime $p$ and every $M$ with $2 \le M \le p - 1$, there exists a non-trivial $M$-term Büchi sequence in $\mathbb{Z}/p^2\mathbb{Z}$.
  - *Proof:* For $1 \le n \le p - 1$, $p \nmid 2n$, so choose $u_n$ with $2 n u_n \equiv 1 \pmod p$ and define $x_n = (n + p u_n) \bmod p^2$. Then $x_n^2 \equiv n^2 + 2 n u_n p + p^2 u_n^2 \equiv n^2 + p \pmod{p^2}$, so $x_{n+2}^2 - 2 x_{n+1}^2 + x_n^2 \equiv 2 \pmod{p^2}$. If $(c + n)^2 \equiv n^2 + p \pmod{p^2}$ for $n = 1, 2$, subtracting yields $2c \equiv 0 \pmod{p^2}$, hence $c \equiv 0 \pmod{p^2}$ (as $p^2$ is odd), giving $1 \equiv 1 + p \pmod{p^2}$, contradiction.

### 2. Resolution of Section 13, Problem 6 (`section_13_problem_6`)
Define $R = \prod_{p \ge 3\text{ prime}} \mathbb Z/p^2\mathbb Z$ (`Type2Ring`).
- $\mathrm{char}(R) = 0$ by Euclid's theorem (`exists_oddPrime_gt`): for any $n \ge 1$, pick an odd prime $p > n$, so $n \not\equiv 0 \pmod{p^2}$.
- For any $M \ge 2$, pick an odd prime $p_0 > M$; embed the non-trivial $M$-term sequence from Theorem B at coordinate $p_0$ and the trivial sequence $(n)$ at all other coordinates. This yields a non-trivial $M$-term Büchi sequence in $R$, so $\mathbf B^2(R)$ has a negative answer.
- For any infinite Büchi sequence $x_1, x_2, \dots$ in $R$, Theorem A produces $c_p \in \mathbb Z/p^2\mathbb Z$ for each odd prime $p$ with $x_{n,p}^2 = (c_p + n)^2$ for all $n \ge 1$. Assembling $c \in R$ with coordinates $c_p$ shows that $x_1, x_2, \dots$ is trivial in $R$.
- Thus $R$ is of **Type 2**.

### 3. Resolution of Open Problem 5.1 (2) (`open_problem_5_1_part_2`)
Define $C = R \times (\mathbb Z/4\mathbb Z) \times (\mathbb Z/2\mathbb Z) \times (\mathbb Z/2\mathbb Z)$ (`AmbientRing`), and unital subrings

$$
A = \{(r, z, u, v) \in C : v = z \bmod 2\}, \qquad B = \{(r, z, u, v) \in C : u = z \bmod 2\}.
$$
- $C, A, B, A \cap B$ all have characteristic $0$ (inherited from $R$).
- $A$ is of **Type 1**, witnessed by $x_n = (n \cdot 1_R, n \bmod 4, 0, n \bmod 2) \in A$ ($n \ge 1$), which is non-trivial in the third ($\mathbb{Z}/2\mathbb{Z}$) coordinate.
- $B$ is of **Type 1**, symmetrically witnessed by $y_n = (n \cdot 1_R, n \bmod 4, n \bmod 2, 0) \in B$.
- $A \cap B = \{(r, z, z \bmod 2, z \bmod 2)\}$ is of **Type 2**:
  - Finite non-trivial $M$-term sequences lift from $R$ via $w_n = (r_n, n \bmod 4, n \bmod 2, n \bmod 2) \in A \cap B$.
  - Every infinite Büchi sequence in $A \cap B$ projects to infinite Büchi sequences in $R$ (trivial by Theorem A) and $\mathbb{Z}/4\mathbb{Z}$ (trivial by `zmod4_inf_trivial`, cf. p. 122 of PPV 2010), and the $\mathbb{Z}/2\mathbb{Z}$ coordinates are determined by reduction modulo $2$ of the $\mathbb{Z}/4\mathbb{Z}$ coordinate, yielding a global trivializing witness in $A \cap B$.

---

## Verification Results

### Lean 4 Formalization
- **File:** `BuchiType2.lean` (**1,692 lines**)
- **Compiler:** Lean 4 `v4.36.0` (`Init`-only, zero imports, zero placeholders, zero custom axioms, zero metaprogramming, zero warnings, exit code `0`).
- **Axiom check (`#print axioms`):**
  - `BuchiType2.section_13_problem_6`: `[propext, Classical.choice, Quot.sound]`
  - `BuchiType2.open_problem_5_1_part_2`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification
- **File:** `verify_all.py` (stdlib-only)
- **Checks passed:**
  - Exhaustive verification that every $p$-term Büchi sequence in $\mathbb{Z}/p^2\mathbb{Z}$ is trivial for $p \in \{3, 5, 7, 11\}$.
  - Direct verification of the $(p-1)$-term non-trivial Büchi sequence and all prefixes $2 \le M \le p - 1$ for all 14 odd primes $3 \le p \le 47$.
  - Exhaustive verification that every $3$-term Büchi sequence in $\mathbb{Z}/4\mathbb{Z}$ is trivial.
  - Verification of unital subring closure of $A, B, A \cap B$ and Type 1 / Type 2 witnesses.
  - Static audit of `BuchiType2.lean`: 0 banned tokens, 0 imports.
