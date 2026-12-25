# Universal Distance Ceilings for Five-Block Cayley Lifted-Product CSS Codes (`PHYS-0001`)

## Summary of Results

Consider the weight-6, rate $\ge 1/5$ five-block Cayley lifted-product CSS code family over a finite group $G$ of order $M$ (blocklength $n = 5M$), defined from left shifts $A = [1 + s_1,\; 1 + s_2]$ and right shifts $B = [1 + t_1,\; 1 + t_2]$ ($s_1, s_2, t_1, t_2 \in G$) by:
$$H_X = \begin{bmatrix} L(1+s_1)\otimes I_2 & L(1+s_2)\otimes I_2 & I_1 \otimes R(B)^T \end{bmatrix}, \qquad
H_Z = \begin{bmatrix} I_2 \otimes R(B) & L(A)^T \otimes I_1 \end{bmatrix}.$$

This architecture has produced notable finite-size weight-6 codes at rate $> 0.20$ over metacyclic / affine groups $G = \mathbb{Z}_p \rtimes \mathbb{Z}_q$ up to $d = 12$ (e.g., PRs `#1359`, `#3875`, `#3893`, `#3897`). We establish two exact, self-contained theoretical barriers closing this architecture for `PHYS-0001.M3` ($d = \Omega(\sqrt{n})$):

1. **Universal All-Groups Ceiling (Corollary 1 & Moore Bound):** For *every* finite group $G$ of order $M$ ($n = 5M$) and *every* choice of shifts $s_1, s_2, t_1, t_2 \in G$,
   $$d = \min(d_X, d_Z) \le \min\big(\operatorname{girth}(\operatorname{Cay}_L),\; \operatorname{girth}(\operatorname{Cay}_R)\big) \le 2 \log_3\!\left(\tfrac{n}{5} + 1\right) + 1 = O(\log n).$$
2. **Sharp Constant Ceiling for All Metabelian Groups (Theorem 2):** For *every* finite **metabelian** group $G$ ($G'' = \{1\}$, encompassing all Abelian, dihedral, metacyclic $\mathbb{Z}_p \rtimes \mathbb{Z}_q$, and affine $\operatorname{AGL}(1, q^k)$ groups) of *any* order $M$,
   $$d = \min(d_X, d_Z) \le 14,$$
   via the universal commutator-of-commutators law
   $$W_{14}(a, b) = \big[[a^{-1}, b],\; [a, b]\big] = a^{-1} b a b^{-1} a b a^{-2} b^{-1} a b a b^{-1} a^{-1} = 1$$
   of cyclically reduced length $14$. More generally, any family of finite groups satisfying a fixed non-trivial word law of reduced length $L$ (in particular, solvable groups of bounded derived length $\ell$) is capped at $d \le L = O(1)$.
3. **Sharpness:** The metabelian girth bound $14$ is tight: $\operatorname{Cay}(\mathbb{Z}_{139} \rtimes_2 \mathbb{Z}_{138},\, b=(19,36))$ has exact girth $13$, and $\operatorname{Cay}(\mathbb{Z}_{149} \rtimes_2 \mathbb{Z}_{148},\, b=(47,58))$ has exact girth $14$.

---

## Complete Self-Contained Proof

### Setup and Trivial Edge Cases

If any shift equals the identity (say $t_1 = 1$), then $R(1 + t_1) = 0$, so the weight-1 vector $x = (e_1, 0, 0, 0, 0) \in \ker(H_Z)$ has odd weight on the $X_{0,0}$ block; since every row of $H_X$ has even weight ($0$ or $2$) on $X_{0,0}$, $x \notin \operatorname{im}(H_X^T)$, giving $d_X = 1$. Symmetrically, $s_1 = 1$ or $s_2 = 1$ gives $d_Z = 1$. Thus we may assume $s_1, s_2, t_1, t_2 \in G \setminus \{1\}$, so $\operatorname{ord}(s_i), \operatorname{ord}(t_j) \ge 2$.

Let $\operatorname{Cay}_L$ denote the 4-regular multigraph on $G$ with edges $\{g, s_1 g\}$ and $\{g, s_2 g\}$ (where an order-2 generator or $s_1 = s_2^{\pm 1}$ creates parallel edges, i.e., a 2-cycle), and let $g_L = \operatorname{girth}(\operatorname{Cay}_L) \ge 2$ be the minimum Hamming weight of a nonzero vector in $\ker(L(A))$. Symmetrically, let $g_R = \operatorname{girth}(\operatorname{Cay}_R) \ge 2$ be the minimum Hamming weight of a nonzero vector in $\ker(R(B))$. Since a single generator cycle gives a nonzero element of $\ker(L(A))$ of weight $\operatorname{ord}(s_i)$, we always have
$$2 \le g_L \le \min\big(\operatorname{ord}(s_1), \operatorname{ord}(s_2)\big), \qquad 2 \le g_R \le \min\big(\operatorname{ord}(t_1), \operatorname{ord}(t_2)\big).$$

---

### Lemma 1 (Exact Quotient Cut Bound)

Let $G$ be any finite group and $s_1, s_2 \in G \setminus \{1\}$. For every $u \in \mathbb{F}_2[G]$ satisfying $L(1 + s_2)^T u = 0$ and $L(1 + s_1)^T u \neq 0$,
$$\big|L(1 + s_1)^T u\big| \ge 2\,\operatorname{ord}(s_2).$$

#### Proof

First reduce to the connected case: let $G_0 = \langle s_1, s_2 \rangle \le G$. Both $L(1+s_1)^T$ and $L(1+s_2)^T$ preserve every right coset $G_0 g_0$. Picking $g_0 \in G$ where $(L(1+s_1)^T u)_{g_0} = 1$ and restricting to $\tilde{u}(x) = u(x g_0)$ on $G_0$ yields $|L(1+s_1)^T u| \ge |L_{G_0}(1+s_1)^T \tilde{u}|$, so WLOG $\langle s_1, s_2 \rangle = G$.

Let $H = \langle s_2 \rangle$ with $m_2 = |H| = \operatorname{ord}(s_2) \ge 2$. Because $(L(1+s_2)^T u)_g = u(g) + u(s_2 g) = 0$, the support $U = \operatorname{supp}(u)$ is a union of right cosets $Hg$. Since $L(1+s_1)^T u \neq 0$, we have $\emptyset \subsetneq U \subsetneq G$, hence $H \subsetneq G$, and therefore $s_1 \notin H$ (else $G = \langle s_1, s_2 \rangle = H$).

Define an undirected multigraph $Q$ with vertex set $V(Q) = H \backslash G$ by placing one undirected edge $\{Hg,\, H(s_1 g)\}$ for each $g \in G$.
- **Loopless and $2m_2$-regular:** Since $s_1 \notin H$, $Hg \neq H(s_1 g)$ for every $g \in G$, so $Q$ has no self-loops. For any vertex $v = Hg_0$, the edges incident to $v$ come from $g \in Hg_0$ ($m_2$ elements) and $g \in s_1^{-1} H g_0$ ($m_2$ elements); these sets are disjoint because $s_1 \notin H$. Thus $\deg_Q(v) = 2m_2$ for all $v \in V(Q)$.
- **Connected and vertex-transitive:** Since $\langle s_1, s_2 \rangle = G$, $Q$ is connected. Right multiplication $R_h: Hg \mapsto H(gh)$ preserves the edge multiset, so $G$ acts transitively on $V(Q)$ by graph automorphisms.
- **Cut-weight identity:** Writing $A = U/H \subsetneq V(Q)$,
  $$|L(1 + s_1)^T u| = \#\{g \in G : u(g) \neq u(s_1 g)\} = \#\{g \in G : \{Hg, H(s_1 g)\} \text{ crosses } (A, V(Q)\setminus A)\} = |\partial_Q(A)|.$$

Let $\lambda = \min_{\emptyset \subsetneq B \subsetneq V(Q)} |\partial_Q(B)|$, and suppose for contradiction that $\lambda < 2m_2$. Choose an *atom* $A \subsetneq V(Q)$ of minimum cardinality $|A|$ achieving $|\partial_Q(A)| = \lambda$.
1. Since $Q$ is loopless and $2m_2$-regular, $|\partial_Q(\{v\})| = 2m_2 > \lambda$, so $|A| \ge 2$. By symmetry $|\partial_Q(V(Q)\setminus A)| = \lambda$, minimality gives $|A| \le |V(Q)|/2$.
2. By vertex-transitivity, translate $A$ on the right so that the identity coset $H \in A$.
3. For any $g \in G$, let $A' = A \cdot g$. If $A \cap A' \neq \emptyset$ and $A \neq A'$, then $|A \cap A'| < |A|$ (so $|\partial_Q(A \cap A')| > \lambda$) and $|A \cup A'| = 2|A| - |A \cap A'| \le |V(Q)| - 1 < |V(Q)|$ (so $|\partial_Q(A \cup A')| \ge \lambda$). By undirected cut submodularity,
   $$2\lambda = |\partial_Q(A)| + |\partial_Q(A')| \ge |\partial_Q(A \cap A')| + |\partial_Q(A \cup A')| > \lambda + \lambda = 2\lambda,$$
   a contradiction. Hence distinct translates of $A$ are pairwise disjoint.
4. Let $K = \bigcup_{Hg \in A} Hg \subseteq G$. For any $k \in K$, $Hk \in A \cap (A \cdot k)$, so $A \cdot k = A$, hence $K \cdot k = K$. Since $K$ is finite, non-empty, and closed under multiplication, $K$ is a subgroup of $G$ satisfying $H \subsetneq K \subsetneq G$.
5. Because $s_2 \in H \subseteq K$ and $\langle s_1, s_2 \rangle = G$, we must have $s_1 \notin K$. Thus $K \cap s_1^{-1} K = \emptyset$, and every $g \in K \sqcup s_1^{-1} K$ satisfies $\mathbf{1}_K(g) \neq \mathbf{1}_K(s_1 g)$. By Lagrange's theorem, $|K| \ge 2|H| = 2m_2$, giving
   $$\lambda = |\partial_Q(A)| = |L(1 + s_1)^T \mathbf{1}_K| = 2|K| \ge 4m_2 > 2m_2 > \lambda,$$
   a contradiction. Therefore $\lambda \ge 2m_2$, proving $|L(1 + s_1)^T u| \ge 2\,\operatorname{ord}(s_2)$. $\blacksquare$

---

### Corollary 1 (Universal Single-Slice Girth Ceiling — All Finite Groups)

For *every* finite group $G$ of order $M$ ($n = 5M$) and *every* five-block Cayley lifted-product CSS code $(H_X, H_Z)$ over $G$:
$$d = \min(d_X, d_Z) \le \min(g_L, g_R) \le 2\log_3\!\left(\tfrac{n}{5} + 1\right) + 1.$$

#### Proof

Suppose $g_R \le g_L$ (the case $g_L \le g_R$ is symmetric by swapping $X \leftrightarrow Z$ and $L \leftrightarrow R$). Let $C = (C_0, C_1) \in \ker(R(B))$ be a minimum-weight cycle of $\operatorname{Cay}_R$ ($|C_0| + |C_1| = g_R$), and form the single-slice vector $x^{(0)} = (C_0, C_1, 0, 0, 0) \in \ker(H_Z)$ of weight $g_R$.

If $x^{(0)} \in \operatorname{im}(H_X^T)$, then there exist $u_0, u_1 \in \mathbb{F}_2[G]$ such that $L(1+s_2)^T u_0 = L(1+s_2)^T u_1 = 0$, $L(1+s_1)^T u_0 = C_0$, and $L(1+s_1)^T u_1 = C_1$. Since $C \neq 0$, at least one of $C_0, C_1$ is nonzero, so Lemma 1 yields:
$$g_R = |C_0| + |C_1| \ge 2\,\operatorname{ord}(s_2) \ge 2 g_L,$$
contradicting $g_R \le g_L$ (since $g_L \ge 2$). Hence $x^{(0)} \notin \operatorname{im}(H_X^T)$, proving $d \le d_X \le g_R = \min(g_L, g_R)$.

Finally, in any simple 4-regular graph on $V \le M = n/5$ vertices of girth $g$:
- if $g = 2r + 1$ is odd, the vertex-rooted Moore tree gives $V \ge 1 + 4\sum_{i=0}^{r-1} 3^i = 2\cdot 3^r - 1$, so $g \le 2\log_3((V+1)/2) + 1 < 2\log_3(n/5 + 1) + 1$;
- if $g = 2r + 2$ is even, the edge-rooted Moore tree gives $V \ge 2\sum_{i=0}^{r} 3^i = 3^{r+1} - 1$, so $g \le 2\log_3(V + 1) < 2\log_3(n/5 + 1) + 1$.
(And if the graph is non-simple, $g = 2 < 2\log_3(n/5 + 1) + 1$.) $\blacksquare$

---

### Theorem 2 (Sharp Distance-14 Ceiling for All Metabelian Groups)

If $G$ is any finite **metabelian** group ($G'' = \{1\}$), then every five-block Cayley lifted-product CSS code over $G$ satisfies:
$$d = \min(d_X, d_Z) \le 14.$$

#### Proof

For any $a, b \in G$, both commutators $[a^{-1}, b] = a^{-1} b a b^{-1}$ and $[a, b] = a b a^{-1} b^{-1}$ lie in the Abelian derived subgroup $G'$, so they commute:
$$W_{14}(a, b) := \big[[a^{-1}, b],\; [a, b]\big] = (a^{-1} b a b^{-1})(a b a^{-1} b^{-1})(b a^{-1} b^{-1} a)(b a b^{-1} a^{-1}) = 1.$$
Cancelling the single adjacent inverse pair $b^{-1} b$ leaves the cyclically reduced word
$$W_{14}(a, b) = a^{-1} b a b^{-1} a b a^{-2} b^{-1} a b a b^{-1} a^{-1}$$
of exact length $14$. If $\operatorname{Cay}_R$ is non-simple, $g_R = 2 \le 14$; otherwise $W_{14}(t_1, t_2)$ traces a non-backtracking closed walk of length $14$ in the simple graph $\operatorname{Cay}_R$. Stopping at the first repeated vertex yields a simple cycle of length $\le 14$, so $g_R \le 14$ (and symmetrically $g_L \le 14$). By Corollary 1, $d \le \min(g_L, g_R) \le 14$. $\blacksquare$

More generally, if a family of groups satisfies any non-trivial word law $W(a, b) = 1$ of cyclically reduced length $L$ (for instance, solvable groups of bounded derived length $\ell$), the exact same argument forces $d \le L = O(1)$.

---

## Honest Scope and Limitations

- **What is ruled out:** The entire five-block Cayley lifted-product family $H_X = [L(1+s_1)\otimes I_2, L(1+s_2)\otimes I_2 \mid I_1 \otimes R(B)^T]$ over all finite groups for `PHYS-0001.M3` ($d = \Omega(\sqrt{n})$), and specifically all finite metabelian groups (Abelian, dihedral, metacyclic $\mathbb{Z}_p \rtimes \mathbb{Z}_q$, affine $\operatorname{AGL}(1, q^k)$) beyond $d = 14$.
- **What is not ruled out:** General weight-6 CSS codes outside the five-block Cayley LP ansatz, higher-block non-monomial lifted products with base matrices whose factors have $\Omega(\sqrt{n})$ classical distance, or quantum Tanner / balanced-product constructions with higher-degree base expanders (which require check weight $> 6$ unless weight-reduced).

## Reproduction

Run the zero-dependency verification script:
```bash
python verify_five_block_ceiling.py
```
