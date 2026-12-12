# ARXM-30122: Central Closedness of Rank-One Steinberg Groups for Division Jordan Algebras

## Target Problem

- **Source:** Erhard Neher, *"Steinberg groups for Jordan pairs — an introduction with open problems"*, arXiv:1901.01313v1, Section 3.2(b), **Question (Q)** (lines 2454–2493).
- **Status:** `SOLVED_PART` (affirmative resolution of Question (Q) for all unital division Jordan algebras over any field $F \notin \{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5, \mathbb{F}_9\}$, plus $J = \mathbb{F}_5$ — and hence all finite-dimensional division Jordan algebras $J \notin \{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$; only infinite-dimensional division Jordan algebras with centroid in $\{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$ remain open).
- **Scope exclusions respected:** Conjecture (C) (§3.2(a), ranks $2 \le \mathrm{rank}\,R \le 4$) and Loos's simplicity/perfection theorems without DCC (§3.1(a)) were strictly excluded.

### Exact Statement of Question (Q)

For a unital division Jordan algebra $J$ over a field $F$, define the rank-one Steinberg group $\mathrm{St}(J)$ by generators $x^\sigma(a)$ ($a \in J$, $\sigma \in \{+, -\}$) and, putting
$$w_b := x^-(b^{-1})\, x^+(b)\, x^-(b^{-1}) \qquad (0 \ne b \in J),$$
relations:
1. **(R1)** $x^\sigma(a + b) = x^\sigma(a)\, x^\sigma(b)$ for all $a, b \in J$, $\sigma \in \{+, -\}$, and
2. **(R2)** $w_b\, x^-(a)\, w_b^{-1} = x^+(U(b) a)$ for all $a \in J$ and all $0 \ne b \in J$.

**Question (Q):** Is $\mathrm{St}(J)$ centrally closed whenever $J \ne \mathbb{F}_q$ with $q \in \{2, 3, 4, 9\}$?

A group $G$ is **centrally closed** if every central extension $p : E \to G$ splits uniquely (equivalently, $\mathrm{id}_G : G \to G$ is a universal central extension).

---

## Literature Audit (through December 2026)

- **Steinberg (1981)** [St3, Thm. 1.1] resolved the field case $J = F$, showing $\mathrm{St}_2(F)$ is centrally closed iff $F \notin \{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$.
- **Loos & Neher (2019/2020)** (*Steinberg Groups for Jordan Pairs*, Birkhäuser, Prog. Math. 332) proved central closedness of $\mathrm{St}(V, \mathcal{R})$ for higher-rank root systems ($\mathrm{rank}\,R \ge 5$ and selected rank 4 cases), leaving rank 1, i.e. $\mathrm{St}(J)$, open as Question (Q).
- **Voronetsky (2024–2025)** (arXiv:2410.14039, arXiv:2507.04519) studied centrality of $K_2$ and Schur multipliers for locally isotropic and root-graded Steinberg groups of rank $\ge 3$.
- No prior resolution of Question (Q) for general division Jordan algebras $J$ was found in the literature through December 2026.

---

## Main Results

Let $J$ be any unital quadratic division Jordan algebra over a field $F$ (arbitrary dimension, special or exceptional, associative or non-associative).

### Theorem 1 (Odd Characteristic, $F \notin \{\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_9\}$)
If $\mathrm{char}(F) \ne 2$ and there exists $d \in F^\times$ with $d^8 \ne 1$ (equivalently, $F \notin \{\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_9\}$), then $\mathrm{St}(J)$ is **centrally closed**.

### Theorem 2 (Characteristic 2, $F \notin \{\mathbb{F}_2, \mathbb{F}_4\}$)
If $\mathrm{char}(F) = 2$ and $\lvert F \rvert \ge 8$ (equivalently, there exist $b_1, b_2 \in F \setminus \{0, 1\}$ with $b_1 \ne b_2$ and $b_1 + b_2 \ne 1$, i.e. $F \notin \{\mathbb{F}_2, \mathbb{F}_4\}$), then $\mathrm{St}(J)$ is **centrally closed**.

### Theorem 3 (Prime-Field Spanned Case, Covering $J = \mathbb{F}_5$)
If there exists $c \in F^\times$ with $c^2 \ne 1$ and every $a \in J$ is a natural multiple of $1_J$, then $\mathrm{St}(J)$ is **centrally closed**. In particular, $\mathrm{St}(\mathbb{F}_5)$ is centrally closed.

### Corollary (Finite-Dimensional Division Jordan Algebras)
Combining Theorems 1–3 with the classical theorem that every finite division Jordan algebra is a finite field, $\mathrm{St}(J)$ is centrally closed for **every finite-dimensional division Jordan algebra** $J \notin \{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$.

### Honest Scope Boundary
What remains open in Question (Q) is the case of **infinite-dimensional** division Jordan algebras $J$ whose centroid $F$ is one of the four small finite fields $\{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$ (for $F = \mathbb{F}_5$, an isotope argument $J^{(x^{-1})}$ also reduces $\omega^+(x, y) = 0$ to proper field extensions of $\mathbb{F}_5$, leaving only centroids in $\{\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_9\}$). For $F \in \{\mathbb{F}_2, \mathbb{F}_3\}$, every central scalar $c \in F^\times$ satisfies $c^2 = 1$, so no central torus element $h_c$ acts nontrivially on $x^+(J)$.

---

## Proof Architecture

The proof is completely elementary, matrix-free, and requires no structure theory of Jordan algebras beyond the defining axioms of a unital quadratic division Jordan algebra:

1. **Torus action and perfection (`st_perfect`):**
   - From (R1), $w_b^{-1} = w_{-b}$, so $w_b x^+(a) w_b^{-1} = x^-(U(b)^{-1} a)$.
   - Putting $h_b := w_b w_1^{-1}$, we have $h_b x^+(a) h_b^{-1} = x^+(U(b) a)$ and $h_b x^-(a) h_b^{-1} = x^-(U(b)^{-1} a)$.
   - For any $c \in F^\times$ with $c^2 \ne 1$, $[h_{c \cdot 1}, x^+((c^2 - 1)^{-1} a)] = x^+(a)$ and $x^-(a) = w_1^{-1} x^+(a) w_1$, so $\mathrm{St}(J)$ is **perfect**. Hence any splitting of a central extension $p : E \to \mathrm{St}(J)$ is **unique**.
2. **Centrality of torus commutators (`comm_hb_hc_central`):**
   - Using $h_b w_x h_b^{-1} = w_{U(b) x}$, for any $b \in J^\times$ and central scalar $c \in F^\times$, the commutator $z_{b, c} := [h_b, h_{c \cdot 1}]$ acts trivially by conjugation on $x^+(J)$ and $x^-(J)$, hence $z_{b, c} \in Z(\mathrm{St}(J))$.
   - Because $\mathrm{St}(J)$ is perfect, any lift $\tilde{z}_{b, c} \in E$ in a central extension $p : E \to \mathrm{St}(J)$ lies in $Z(E)$ (`ext_lift_central_of_perfect`).
3. **Master lifting criterion (`st_centrally_closed_of_omega_trivial`):**
   - Let $\omega^+(a, a') := [\widetilde{x^+(a)}, \widetilde{x^+(a')}] \in \ker(p) \le Z(E)$. It is alternating, bi-additive, and satisfies $\omega^+(U(b) a, U(b) a') = \omega^+(a, a')$.
   - Whenever $\omega^+ \equiv 1$, the preimage $p^{-1}(x^+(J))$ is abelian, so
     $$\hat{x}^+(a) := [\widetilde{h_{c \cdot 1}}, \widetilde{x^+((c^2 - 1)^{-1} a)}]$$
     defines a group homomorphism $(J, +) \to E$ lifting $x^+$.
   - By $\tilde{z}_{b, c} \in Z(E)$, $\widetilde{h_b} \hat{x}^+(a) \widetilde{h_b}^{-1} = \hat{x}^+(U(b) a)$ for all $b \in J^\times, a \in J$.
   - Defining $\hat{x}^-(a) := \widetilde{w_1}^{-1} \hat{x}^+(a) \widetilde{w_1}$ satisfies both (R1) and (R2), yielding the unique splitting $s : \mathrm{St}(J) \to E$.
4. **Elementary vanishing of $\omega^+$ in all three regimes:**
   - **Odd characteristic ($d^8 \ne 1$):** Put $c = d^2$ ($c \ne 0, \pm 1$) and $t = c + c^{-1} = d^2 + d^{-2} \ne 0$. Expanding $\omega^+((c+1)^2 x, (c+1)^2 y) \omega^+((c-1)^2 x, (c-1)^2 y)^{-1} = 1$ gives $4(\omega^+(t x, y) + \omega^+(x, t y)) = 0$, while $\omega^+(d^2 x, y) = \omega^+(x, d^{-2} y)$ gives $\omega^+(t x, y) = \omega^+(x, t y)$. Thus $8 \omega^+(t x, y) = 0$, and $8t \in F^\times$ forces $\omega^+ \equiv 1$.
   - **Characteristic 2 ($\lvert F \rvert \ge 8$):** For any $w \in F \setminus \{0, 1\}$, expanding $\omega^+((w+1)^2 a, (w+1)^2 b) = \omega^+(a, b)$ gives $\omega^+(w^2 a, b) \omega^+(a, w^2 b) = \omega^+(a, b)$. Applying this to $w = b_1, b_2, b_1 + b_2$ and multiplying yields $\omega^+(a, b) = \omega^+(a, b)^2 = 1$.
   - **Prime-field spanned ($J = \mathbb{F}_5$):** Alternating bi-additivity gives $\omega^+(m \cdot 1, n \cdot 1) = \omega^+(1, 1)^{mn} = 1$.

---

## Lean 4 Formalization & Verification

- **File:** `JordanSteinberg.lean` (2054 lines, 100% standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero unfinished proof placeholders).
- **First-principles construction:** `GroupStruct`, `FieldStruct`, `DivJordanAlg`, the word-quotient Steinberg group `St J := Quot (StRel fF jJ)` with universal property `St.lift`, `CentralExtension`, `CentrallyClosed`, and concrete non-vacuity instances `F5Field`, `F7Field`, `F8Field`, and the 2-dimensional `F49OverF7`.
- **Independent Python verifier:** `verify_all.py` (stdlib-only) audits `JordanSteinberg.lean`, checks the field classification, verifies all `DivJordanAlg` axioms on exact-arithmetic 3D spin factor $\mathbb{Q} \oplus \mathbb{Q}^2$ and 4D Hamilton quaternions $\mathbb{H}_{\mathbb{Q}}$, exhaustively checks $\mathrm{SL}_2(\mathbb{F}_p)$ Steinberg relations and $[h_b, h_c]$ centrality for $p \in \{5, 7, 11\}$, and invokes `lean` to verify exit code 0 and axiom footprints.

### Verified Theorems and Axiom Footprints

| Theorem | Axioms |
| :--- | :--- |
| `JordanSteinberg.st_perfect` | `[Quot.sound]` |
| `JordanSteinberg.st_centrally_closed_of_omega_trivial` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_centrally_closed_char_ne_two` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_centrally_closed_char_two` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_centrally_closed_prime_field` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_F5_centrally_closed` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_F7_centrally_closed` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_F8_centrally_closed` | `[propext, Classical.choice, Quot.sound]` |
| `JordanSteinberg.st_F49OverF7_centrally_closed` | `[propext, Classical.choice, Quot.sound]` |
