# Report: Disproof of Conjecture 2 of Shtawzen (2022)

## 1. Verdict

**SOLVED (Disproved)** — **Conjecture 2** of Oliver V. Shtawzen (2022, DOI `10.54216/gjmsa.010105`) is **FALSE**. We construct an explicit finite monic group $`G = \mathrm{Heis}(\mathbb{F}_7) \rtimes (C_2 \times C_3)`$ of order $2058$ with $m = 2, n = 3$ whose power subgroups $`G_2`$ and $`G_3`$ are both metabelian while $G$ itself is not metabelian. The entire counterexample and proof are formalized in standalone `Init`-only Lean 4 (`v4.36.0`) with zero external imports, zero warnings, and axioms `[propext, Quot.sound]` only.

## 2. Target Problem & Novelty Audit

- **Source paper:** Oliver V. Shtawzen, "On Some Applications and Open Problems about ($m$-Groups)", *Galoitica: Journal of Mathematical Structures and Applications* (GJMSA), Vol. 1, No. 1, pp. 48–51 (2022), DOI `10.54216/gjmsa.010105`.
- **Verbatim definitions (p. 48):**
  - **($m$-group / $m$-power closed group):** "A group $G$ is called an $m$-power closed group or ($m$-group) if and only if it has the following property $x^m y^m = z^m$ $\forall x, y \in G$ and for $z \in G$."
  - *Monic group (Definition [1]):* "Let $G$ be a finite ($m$-group) with $m \mid |G|$ then we say that it is a monic group if and only if $G$ is an ($n$-group) with $n \mid |G|$ and $\gcd(n, m) = 1$."
- **Verbatim Conjecture 2 (pp. 50–51):**
  > "Let $G$ be a monic group then $G$ is meta abelian if and only if $`G_m`$ and $`G_n`$ are meta abelian."
- **Exclusion check:** Strictly disjoint from Conjecture 1 (covered by PR `#2332`, which addresses isomorphism reconstruction from $`G_m, G_n`$).
- **Prior literature check (through December 2026):** Systematic web searches across `americaspg.com`, `arxiv.org`, `zenodo.org`, and general mathematical literature confirm zero prior proof or disproof of Conjecture 2. Shtawzen (2022, p. 50) proved only the nilpotent special case.

## 3. Mathematical Construction & Proof

### 3.1 The Counterexample Group

Let $`K = \mathrm{Heis}(\mathbb{F}_7)`$ be the Heisenberg group of order $7^3 = 343$, realized on $`\mathbb{F}_7^3`$ with multiplication
$$(a_1, b_1, c_1) \cdot (a_2, b_2, c_2) = (a_1 + a_2,\; b_1 + b_2,\; c_1 + c_2 + a_1 b_2) \pmod 7.$$
Define two commuting automorphisms $\alpha, \beta \in \mathrm{Aut}(K)$ of coprime orders $2$ and $3$:
$$\alpha(a, b, c) = (-a, b, -c), \qquad \beta(a, b, c) = (a, 2b, 2c),$$
noting that $(-1)^2 \equiv 1 \pmod 7$ and $2^3 = 8 \equiv 1 \pmod 7$. Form the semidirect product
$$G = K \rtimes (C_2 \times C_3)$$
with elements $`(a, b, c, s, t) \in \mathbb{Z}_7 \times \mathbb{Z}_7 \times \mathbb{Z}_7 \times \mathbb{Z}_2 \times \mathbb{Z}_3`$ and order $|G| = 343 \cdot 2 \cdot 3 = 2058$.

### 3.2 Monicity ($m = 2, n = 3$)

- Clearly $1 < 2$, $1 < 3$, $2 \mid 2058$, $3 \mid 2058$, and $\gcd(2, 3) = 1$.
- **Exact square subgroup $`G_2`$:** For every $g \in G$, $`(g^2)_s \equiv 2 g_s \equiv 0 \pmod 2`$, so $`G_2 \subseteq \{g \in G \mid g_s = 0\} = K \rtimes C_3`$. Conversely, every element $g = (a, b, c, 0, t)$ has an explicit square root $`z = (a', b', c', 0, t') \in K \rtimes C_3`$ given by $t' = 2t \bmod 3$, $a' = 4a \bmod 7$, $b' = (1 + \mu(t'))^{-1} b \bmod 7$, and $c' = (1 + \mu(t'))^{-1}(c - a' \mu(t') b') \bmod 7$. Hence $`G_2 = K \rtimes C_3`$ (order $1029$) is closed under multiplication.
- **Exact cube subgroup $`G_3`$:** For every $g \in G$, $`(g^3)_t \equiv 3 g_t \equiv 0 \pmod 3`$, so $`G_3 \subseteq \{g \in G \mid g_t = 0\} = K \rtimes C_2`$. Conversely, every element $g = (a, b, c, s, 0)$ has an explicit cube root $`z \in K \rtimes C_2`$: when $s = 0$, $z = (5a, 5b, 5(c - 3 a' b'), 0, 0)$; when $s = 1$, $z = (a, 5b, c - a b', 1, 0)$ (where $a' = 5a \bmod 7, b' = 5b \bmod 7$). Hence $`G_3 = K \rtimes C_2`$ (order $686$) is closed under multiplication.

Thus $G$ is a monic group with respect to $m = 2, n = 3$.

### 3.3 Both $`G_2`$ and $`G_3`$ Are Metabelian

- In $`G_2 = K \rtimes C_3`$, let $`A_2 = \{(0, b, c, 0, 0) \mid b, c \in \mathbb{F}_7\} \cong C_7 \times C_7`$. Then $`A_2 \trianglelefteq G_2`$ is a normal abelian subgroup, and for all $`x, y \in G_2`$ (which satisfy $`x_s = y_s = 0`$, hence $`\lambda(x_s) = \lambda(y_s) = 1`$), the $a$-coordinate of $[x, y]$ cancels identically: $`(-x_a) + (-y_a) + x_a + y_a \equiv 0 \pmod 7`$, while $s = t = 0$. Hence $`(G_2)' \le A_2`$ is abelian, so $`G_2`$ is metabelian.
- In $`G_3 = K \rtimes C_2`$, let $`A_3 = \{(a, 0, c, 0, 0) \mid a, c \in \mathbb{F}_7\} \cong C_7 \times C_7`$. Then $`A_3 \trianglelefteq G_3`$ is a normal abelian subgroup, and for all $`x, y \in G_3`$ (which satisfy $`x_t = y_t = 0`$, hence $`\mu(x_t) = \mu(y_t) = 1`$), the $b$-coordinate of $[x, y]$ cancels identically: $`(-x_b) + (-y_b) + x_b + y_b \equiv 0 \pmod 7`$, while $s = t = 0$. Hence $`(G_3)' \le A_3`$ is abelian, so $`G_3`$ is metabelian.

### 3.4 $G$ Is Not Metabelian

Let $x = (1, 0, 0, 0, 0)$, $y = (0, 0, 0, 1, 0)$, $u = (0, 1, 0, 0, 0)$, and $v = (0, 0, 0, 0, 1)$ in $G$. Direct computation gives:
$$[x, y] = (5, 0, 0, 0, 0), \qquad [u, v] = (0, 3, 0, 0, 0), \qquad [[x, y], [u, v]] = (0, 0, 1, 0, 0) \neq (0, 0, 0, 0, 0).$$
Since every metabelian group satisfies $[[x, y], [u, v]] = 1$ identically, $G$ is not metabelian.

*Remark (Infinite Family):* The exact same construction $`G = \mathrm{Heis}(\mathbb{F}_r) \rtimes (C_p \times C_q)`$ works for every prime $r$ such that $r - 1$ has two distinct prime divisors $p, q$, yielding infinitely many counterexamples to Conjecture 2; $r = 7, p = 2, q = 3$ is the smallest prime case.

## 4. Formal Verification Summary

- **File:** `ShtawzenConjecture2Disproof.lean` (standalone `Init`-only Lean 4 `v4.36.0`, zero external imports).
- **Main theorem:** `ShtawzenConjecture2.shtawzen_conjecture2_false`
  ```lean
  theorem shtawzen_conjecture2_false :
      ∃ (G : FinGroup) (m n : Nat),
        1 < m ∧ 1 < n ∧
        IsMonicGroup G m n ∧
        IsMetabelianSubgroup G (IsPowerOf G m) ∧
        IsMetabelianSubgroup G (IsPowerOf G n) ∧
        ¬ IsMetabelian G
  ```
- **Axioms:**
  ```text
  'ShtawzenConjecture2.shtawzen_conjecture2_false' depends on axioms: [propext, Quot.sound]
  ```
- **Independent Python verifier:** `verify_all.py` exhaustively verifies all $2058$ elements, all $1029^2 = 1{,}058{,}841$ commutators in $`G_2`$, all $686^2 = 470{,}596$ commutators in $`G_3`$, source hygiene, Lean 4 compilation with zero warnings, and the axiom audit.
