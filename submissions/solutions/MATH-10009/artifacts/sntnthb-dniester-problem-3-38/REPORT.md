# Affirmative Resolution of Dniester Notebook Problem 3.38 (A. E. Zalessky)

## 1. Problem Statement

From *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules*, 4th edition (Novosibirsk, 1993; English translation by M. R. Bremner and M. V. Kochetov, 2006):

> **3.38. (A. E. Zalessky)** Let $P$ be a field of characteristic $p > 0$, and $A$ an associative algebra over $P$ graded by a finite Abelian group of order $k$. Assume that the zero component $`A_0`$ is commutative. Is it true that $A$ satisfies the standard identity of degree $kp$? This is the case for the matrix algebra $`M_k(P)`$.

Recall that the standard polynomial of degree $n$ is
$$S_n(x_1, \dots, x_n) = \sum_{\sigma \in S_n} \operatorname{sgn}(\sigma)\, x_{\sigma(1)} x_{\sigma(2)} \cdots x_{\sigma(n)}.$$

**Resolution:** **YES.** In fact, we prove a strictly stronger result: the conclusion holds for **any finite group $G$ of order $k \ge 1$ (not necessarily Abelian), and any** associative (not necessarily unital) $G$-graded algebra $`A = \bigoplus_{g \in G} A_g`$ over a field $P$ of characteristic $p > 0$ whose identity component $`A_e`$ is commutative.

---

## 2. Literature Audit (1969–2026)

A systematic audit across English and Russian algebra literature (1969 through December 2026) confirms that Problem 3.38 remained open prior to this work:

1. **Bergen and Cohen (1986)** (*Actions of commutative Hopf algebras*, Bull. London Math. Soc. 18, 159–164) proved that if an associative algebra $A$ is graded by a finite group $G$ and its identity component $`A_e`$ is a PI-algebra, then $A$ is a PI-algebra, without an explicit degree bound.
2. **Zalesskii and Smirnov (1993/1994)** (*On identities in graded algebras*, Algebra i Analiz 5:6, 116–120; St. Petersburg Math. J. 5:6, 1137–1140) investigated polynomial identities and Lie solvability in graded algebras; Zalessky simultaneously posed Problem 3.38 in the 4th edition of *The Dniester Notebook* (1993) as open.
3. **Bahturin, Giambruno, and Riley (1998)** (Group-graded algebras with polynomial identity, Israel J. Math. 104, 145–155) established an explicit upper bound on the PI-degree of $A$ in terms of $|G|$ and the PI-degree of $`A_e`$ (showing in particular that if $`A_e`$ satisfies $`S_m`$, then $A$ satisfies a power of a standard identity $`S_{|G|m}^r`$). In characteristic $0$, a single standard identity cannot hold in general (the infinite-dimensional Grassmann algebra $`E = E_0 \oplus E_1`$ is $`\mathbb{Z}_2`$-graded with central $`E_0`$, yet $`S_n(e_1, \dots, e_n) = n!\, e_1 \cdots e_n \ne 0`$ for every $n$).
4. **No prior proof or disproof of Problem 3.38** (the sharp positive-characteristic bound $`S_{kp} = 0`$) appears in the literature.

---

## 3. Complete Mathematical Proof

**Theorem (General Non-Abelian Version).** Let $P$ be a field of characteristic $p > 0$, let $G$ be a finite group of order $k \ge 1$ with identity element $e$, and let $`A = \bigoplus_{g \in G} A_g`$ be an associative (not necessarily unital) $G$-graded $P$-algebra such that $`A_e`$ is commutative. Then $A$ satisfies the standard identity $`S_{kp} = 0`$.

**Corollary (Dniester Notebook Problem 3.38).** In particular, if $G$ is a finite Abelian group of order $k$, then $A$ satisfies $`S_{kp} = 0`$.

### Proof

Set $n = kp$.

**Step 1 (Reduction to homogeneous arguments).**
Every $a \in A$ decomposes as a finite sum $`a = \sum_{g \in G} a_g`$ with $`a_g \in A_g`$. Since $`S_n(x_1, \dots, x_n)`$ is multilinear in each of its $n$ arguments, it suffices to prove $`S_n(x_1, \dots, x_n) = 0`$ for any tuple $`(x_1, \dots, x_n)`$ where each $`x_i \in A_{g_i}`$ is homogeneous of degree $`g_i \in G`$.

**Step 2 (Prefix-product walk and Pigeonhole Principle).**
Fix a linear order on $G$. For any permutation $`\sigma \in S_n`$, define its $n + 1$ prefix products in $G$:
$$s_0(\sigma) = e, \qquad s_r(\sigma) = g_{\sigma(1)} g_{\sigma(2)} \cdots g_{\sigma(r)} \quad (1 \le r \le n).$$
For each $g \in G$, let $`c_g(\sigma) = |\{ r \in \{0, 1, \dots, n\} : s_r(\sigma) = g \}|`$. Since
$$\sum_{g \in G} c_g(\sigma) = n + 1 = kp + 1 > k \cdot p = |G| \cdot p,$$
the Pigeonhole Principle guarantees at least one $g \in G$ with $`c_g(\sigma) \ge p + 1`$. Let $h(\sigma) \in G$ be the **smallest** element of $G$ (under the fixed linear order) satisfying $`c_{h(\sigma)}(\sigma) \ge p + 1`$.

**Step 3 (Canonical primitive-return decomposition).**
Let $`0 \le i_0 < i_1 < \dots < i_m \le n`$ be all indices where $`s_r(\sigma) = h(\sigma)`$, so $`m = c_{h(\sigma)}(\sigma) - 1 \ge p`$. This decomposes the word $(\sigma(1), \dots, \sigma(n))$ uniquely as
$$(\sigma(1), \dots, \sigma(n)) = P(\sigma) \mathbin{\|} B_1(\sigma) \mathbin{\|} B_2(\sigma) \mathbin{\|} \dots \mathbin{\|} B_m(\sigma) \mathbin{\|} Q(\sigma),$$
where:
- $`P(\sigma) = (\sigma(1), \dots, \sigma(i_0))`$ hits $h(\sigma)$ for the first time at its end,
- each block $`B_j(\sigma) = (\sigma(i_{j-1}+1), \dots, \sigma(i_j))`$ ($1 \le j \le m$) is **nonempty**, has total $G$-degree $h(\sigma)^{-1} h(\sigma) = e$, and never hits $h(\sigma)$ at any proper nonempty prefix (it is a primitive return to $h(\sigma)$),
- $`Q(\sigma) = (\sigma(i_m+1), \dots, \sigma(n))`$ never visits $h(\sigma)$ after its start.

Because the blocks $`B_1(\sigma), \dots, B_m(\sigma)`$ are pairwise disjoint nonempty sublists of a permutation of $\{1, \dots, n\}$, their leading entries are pairwise distinct. Sorting $`\{B_1(\sigma), \dots, B_m(\sigma)\}`$ by their leading entries produces a canonical tuple $`\mathbf{B}(\sigma) = (C_1, \dots, C_m)`$ and an orbit key
$$K(\sigma) = \bigl(h(\sigma),\; P(\sigma),\; \mathbf{B}(\sigma),\; Q(\sigma)\bigr).$$

**Step 4 (Exact $`S_m`$-orbit partition).**
For any orbit key $`K = (h, P, (C_1, \dots, C_m), Q)`$ arising from some $`\sigma \in S_n`$ and any permutation $`\tau \in S_m`$, define the rebuilt permutation
$$\sigma_\tau := P \mathbin{\|} C_{\tau(1)} \mathbin{\|} C_{\tau(2)} \mathbin{\|} \dots \mathbin{\|} C_{\tau(m)} \mathbin{\|} Q \in S_n.$$
Because each $`C_j`$ has total $G$-degree $e$, the prefix product immediately before every block $`C_{\tau(r)}`$ in $`\sigma_\tau`$ is still $h$. Hence:
1. The multiset of prefix products $`(s_0(\sigma_\tau), \dots, s_n(\sigma_\tau))`$ is a permutation of $`(s_0(\sigma), \dots, s_n(\sigma))`$. Thus $`c_g(\sigma_\tau) = c_g(\sigma)`$ for **every** $g \in G$, so $`h(\sigma_\tau) = h`$.
2. Because $P$ visits $h$ only at its end, each $`C_j`$ is a primitive return to $h$, and $Q$ never visits $h$, the canonical decomposition of $`\sigma_\tau`$ recovers $P$, the ordered blocks $`(C_{\tau(1)}, \dots, C_{\tau(m)})`$, and $Q$. Sorting the blocks recovers $\mathbf{B}$, so $`K(\sigma_\tau) = K`$.
3. Because the blocks $`C_1, \dots, C_m`$ are nonempty and pairwise disjoint, the map $`\tau \mapsto \sigma_\tau`$ is a bijection from $`S_m`$ onto the fiber $`\mathcal{O}_K = \{ \pi \in S_n : K(\pi) = K \}`$.

**Step 5 (Constant evaluation on each orbit).**
For every $j \in \{1, \dots, m\}$, the nonempty product $`u_j = \prod_{t \in C_j} x_t`$ lies in $`A_e`$ because the total $G$-degree of $`C_j`$ is $e$. Since $`A_e`$ is commutative,
$$u_{\tau(1)} u_{\tau(2)} \cdots u_{\tau(m)} = u_1 u_2 \cdots u_m \quad \text{for all } \tau \in S_m.$$
Consequently, the algebra product $`x_{\sigma_\tau(1)} \cdots x_{\sigma_\tau(n)}`$ takes a single constant value $`v_K \in A`$ across the entire orbit $`\mathcal{O}_K`$.

**Step 6 (Sign cancellation modulo $p$ on each orbit).**
Let $`\ell_j = |C_j|`$ ($1 \le j \le m$). Swapping two disjoint adjacent blocks of lengths $`\ell_a`$ and $`\ell_b`$ changes the inversion count of a permutation by $`\ell_a \ell_b \pmod 2`$.
- **Case 1 (at least two odd-length blocks):** Choose distinct $a, b \in \{1, \dots, m\}$ with $`\ell_a \equiv \ell_b \equiv 1 \pmod 2`$. Composing $`\tau \in S_m`$ with the transposition $(a\; b)$ swaps $`C_a`$ and $`C_b`$ across an intervening chunk $M$ of length $L$, changing the inversion count by
  $$\ell_a L + \ell_a \ell_b + L \ell_b = (\ell_a + \ell_b)L + \ell_a \ell_b \equiv 0 \cdot L + 1 \equiv 1 \pmod 2.$$
  Thus $`\operatorname{sgn}(\sigma_{(a\,b)\tau}) = -\operatorname{sgn}(\sigma_\tau)`$ for all $`\tau \in S_m`$, so $`\sum_{\tau \in S_m} \operatorname{sgn}(\sigma_\tau) = 0`$ in $\mathbb{Z}$.
- **Case 2 (at most one odd-length block):** For every pair $a \ne b$, $`\ell_a \ell_b`$ is even. Since any $`\tau \in S_m`$ reduces to the identity permutation via adjacent transpositions, $`\operatorname{sgn}(\sigma_\tau) = \operatorname{sgn}(\sigma_{\mathrm{id}})`$ for all $`\tau \in S_m`$. Therefore
  $$\sum_{\tau \in S_m} \operatorname{sgn}(\sigma_\tau) = m! \cdot \operatorname{sgn}(\sigma_{\mathrm{id}}).$$
  Since $m \ge p$, we have $p \mid m!$.

In both cases, $`p \mid \sum_{\pi \in \mathcal{O}_K} \operatorname{sgn}(\pi)`$ in $\mathbb{Z}$. Since $P$ has characteristic $p$, $`p \cdot v_K = 0`$ in $A$, so the contribution of each orbit $`\mathcal{O}_K`$ vanishes:
$$\sum_{\pi \in \mathcal{O}_K} \operatorname{sgn}(\pi)\, x_{\pi(1)} \cdots x_{\pi(n)} = \left(\sum_{\pi \in \mathcal{O}_K} \operatorname{sgn}(\pi)\right) v_K = 0.$$
Summing over the finite partition of $`S_{kp}`$ into fibers $`\mathcal{O}_K`$ yields $`S_{kp}(x_1, \dots, x_{kp}) = 0`$. $\square$

---

## 4. Lean 4 Formalization

The complete proof is formalized from first principles in [Dniester338.lean](Dniester338.lean) (**2,782 lines**, pure Lean 4 `v4.36.0` `Init`-only, zero external imports, zero custom axioms, zero warnings).

### Theorem Map

| Section | Key Declarations | Mathematical Content |
|---|---|---|
| Section 1 | `FiniteGroup`, `FiniteAbelianGroup`, `FieldCharP`, `GradedAssocAlgebra`, `zsmul_of_dvd_p` | Standard textbook algebraic structures and characteristic-$p$ annihilation |
| Section 2 | `allPerms`, `mem_allPerms_iff`, `allPerms_nodup`, `allPerms_length`, `invCount_swap_adj`, `invCount_swap_odd`, `standardPoly` | Exact permutation enumeration, inversion parity under block swaps, standard polynomial $`S_n`$ |
| Section 3 | `orbit_sign_sum_dvd`, `evalWord_rebuild_const` | Case 1 (transposition involution) & Case 2 (bubble-sort invariance) sign divisibility; commutativity on $`A_e`$ |
| Section 4 | `prefixProds`, `pigeonhole_nat_list`, `firstHeavyIdx_spec`, `splitPrefix_spec`, `splitPrefix_unique`, `splitBlocks_spec`, `splitBlocks_unique` | Prefix-product walk, discrete pigeonhole, canonical primitive-return decomposition and uniqueness |
| Section 5 | `sortBlocks_eq_of_perm`, `orbit_filter_perm`, `sumList_eq_zero_of_key_partition`, `standardPoly_homogeneous_eq_zero`, `standardPoly_update_sumList` | Canonical block sorting, exact $`S_m`$-orbit bijection, orbit-partition vanishing, multilinearity |
| Main | `dniester_3_38_general`, `dniester_3_38` | Complete affirmative resolution (general finite group version and Abelian Problem 3.38) |

### Axiom Audit

Running `elan run leanprover/lean4:v4.36.0 lean Dniester338.lean` exits with code `0`, zero warnings, and prints:

```text
'Dniester338.dniester_3_38_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dniester338.dniester_3_38' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Independent Python Verification

The portable standard-library script [verify_all.py](verify_all.py) independently checks:
1. Exhaustive verification of $`S_{kp} = 0`$ in the free $G$-graded associative algebra over $`\mathbb{F}_p`$ modulo $`[A_0, A_0]`$ across all multidegrees for $`(\mathbb{Z}_2, 2)`$, $`(\mathbb{Z}_2, 3)`$, and $`(\mathbb{Z}_3, 2)`$.
2. Full canonical orbit partition, $m!$-orbit bijection, and sign divisibility for $`\mathbb{Z}_2`$ ($p=2,3$), $`\mathbb{Z}_3`$ ($p=2$), $`\mathbb{Z}_4`$ ($p=2$), and $`\mathbb{Z}_2 \times \mathbb{Z}_2`$ ($p=2$).
3. Sampled orbit verification for the non-Abelian group $`S_3`$ ($k = 6, p = 2, n = 12$).
4. Explicit matrix algebra verification on $`M_2(\mathbb{F}_2)`$ confirming $`S_4 = 0`$ and sharpness ($`S_3(E_{11}, E_{12}, E_{22}) = E_{12} \ne 0`$).
5. Automated hygiene audit and Lean 4.36.0 compilation check on [Dniester338.lean](Dniester338.lean).
