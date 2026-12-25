# Kourovka Notebook Problem 9.45: Coordinate Criterion for Orthogonal Lattices

Submitted by **@tomduenas**.

This contribution gives a complete, self-contained **Lean 4.36.0** formalization (using core `Init` only, zero `sorry`, and standard axioms only) solving **Kourovka Notebook Problem 9.45** (Yu. D. Popov, I. V. Protasov):

> For $a \in \mathbb{Q}^n$, find necessary and sufficient conditions in terms of its coordinates for $S(a) = \mathbb{Z}a + \mathbb{Z}^n \subseteq \mathbb{R}^n$ to have an orthogonal $\mathbb{Z}$-basis with respect to the standard Euclidean inner product.

## Provenance and Attribution

- In the 21st edition of *The Kourovka Notebook* (E. I. Khukhro & V. D. Mazurov, eds., `arXiv:1401.0300`), Problem 9.45 carries the $\sharp$ mark indicating an AI-proposed solution not yet independently confirmed by mathematicians.
- **Prior work**: V. G. Bardakov (1998, *Siberian Math. J.* 39(6), 1067–1079) solved the two-dimensional case and gave a higher-dimensional sufficient condition; Hemkemeier–Vallentin (2006) and Chandrasekaran–Gandikota–Grigorescu (2017) also studied orthogonal basis / Construction-A lattice algorithms.
- M. Kinyon, J. Urban, and Codex `gpt-6-astra` (September 2026 preprint, Section 3.4, Proposition 3.2) proposed the arbitrary-dimension cyclic-coset characterization together with the prime-power obstruction ($m = p^k \implies$ at most $2$ nonzero reduced coordinates).
- **Contribution here**: An independent, complete, kernel-checked Lean 4.36.0 formalization of Proposition 3.2 in arbitrary dimension (`Kourovka945.kourovka_9_45`), explicit basis construction (`Kourovka945.kourovka_9_45_basis`), elementary constructive proofs for both the general prime-power bound (`Kourovka945.prime_power_at_most_two_nonzero`, avoiding Smith normal form) and the sharpened $p \equiv 3 \pmod 4$ bound (`Kourovka945.prime_power_mod4_three_at_most_one`, via $4$-element multiplication orbits on $\mathbb{F}_p^\times$), plus kernel-reduced concrete test vectors.

## Mathematical Solution

### 1. Coordinate Normalization (`normDenom`, `normNum`)
Subtracting integer coordinates preserves the lattice $S(a)$. Given $a : \text{Fin } n \to \mathbb{Q}$, let $D = \text{lcm}_j(\text{den}(a_j))$ and $g = \gcd(D, D a_0, \dots, D a_{n-1})$, and set

$$m = \frac{D}{g} \ge 1, \qquad r_j = \left(\frac{D a_j}{g}\right) \bmod m \in \{0, \dots, m-1\}.$$

Then $r/m \equiv a \pmod{\mathbb{Z}^n}$ with $\gcd(m, r_0, \dots, r_{n-1}) = 1$, and `S(a)` has an orthogonal $\mathbb{Z}$-basis iff `S(r/m)` does (`norm_hasOrthogonalBasis`).

### 2. Splitting Vectors and Orthogonal Bases
For a lattice $L \subseteq \mathbb{Q}^n$, call a nonzero vector $b \in L$ *splitting* (`IsSplitting a b`) if $b / \|b\|^2 \in L^*$.
- Every member of an orthogonal $\mathbb{Z}$-basis of $S(a)$ is splitting (`basis_isSplitting`).
- Any two splitting vectors of $S(a)$ are either orthogonal or satisfy $v = \pm b$ (`splitting_orth_or_eq_neg`), proved elementary via integrality of $b \cdot v / \|b\|^2$, $b \cdot v / \|v\|^2$, and Cauchy–Schwarz (`cauchy_schwarz_Q`).
- By Bessel's inequality over $\mathbb{Q}^n$ (`bessel_ineq`, `orth_count_le_dim`), at most $n$ mutually orthogonal vectors exist in $\mathbb{Q}^n$, and any $n$ pairwise non-collinear splitting vectors span $S(a)$ orthogonally (`n_splitting_isOrthogonalBasis`, `orth_basis_span`).

### 3. Cyclic-Coset Characterization (`kourovka_9_45`)
Since $\mathbb{Z}^n \subseteq S(r/m)$, dual integrality implies $c = b / \|b\|^2 \in \mathbb{Z}^n$ with $d = \|c\|^2 \in \mathbb{Z}_{\ge 1}$ and $b = c/d$:
1. **Unit splitting vectors ($d = 1$)**: $b = \pm e_j$ lies in $S(r/m)^* \cap S(r/m)$ with $\|b\|^2 = 1$ iff $r_j = 0$ (`unitVecQ_isSplitting_iff`). Let `zeroCount r` count indices $j$ with $r_j = 0$.
2. **Fractional splitting vectors ($d \ge 2$)**: Dual integrality forces $2|c_j| \le d$, hence $|b_j| \le 1/2$ with at most two coordinates attaining equality $|b_j| = 1/2$ (`two_abs_eq_normSqZ_at_most_two`), and $\|b\|^2 = 1/d < 1$. Because $r/m$ generates a cyclic group of order $m$ modulo $\mathbb{Z}^n$, every fractional splitting vector modulo sign has the form $b = w/m$ obtained by taking the centered representative $w_j \equiv k r_j \pmod m$ in $[-m/2, m/2]$ for a unique $1 \le k < m$, branching on at most two half-tie coordinates $2(kr_j \bmod m) = m$, taking first nonzero coordinate positive (`firstPosBool`), and keeping those with $Q(w) = \sum_j w_j^2 > 0$ satisfying

$$Q(w) \mid m w_j \quad (\forall j \in \text{Fin } n), \qquad Q(w) \mid \sum_{j=0}^{n-1} r_j w_j$$

(`cosetSplittingList`, `coset_vec_isSplitting`, `splitting_hits_candidate`).

**Theorem (`Kourovka945.kourovka_9_45`)**: For any $n \in \mathbb{N}$ and $a : \text{Fin } n \to \mathbb{Q}$, $S(a)$ has an orthogonal $\mathbb{Z}$-basis if and only if

$$\operatorname{zeroCount}(\operatorname{normNum} a) + |\operatorname{cosetSplittingList} n (\operatorname{normDenom} a) (\operatorname{normNum} a)| = n.$$

Whenever this equality holds, `Kourovka945.kourovka_9_45_basis` constructs an explicit orthogonal $\mathbb{Z}$-basis `candidateBasis`.

### 4. Prime-Power Structure Theorems
- **`Kourovka945.prime_power_at_most_two_nonzero`**: If $m = p^k$ for a prime $p$ and $S(r/p^k)$ has an orthogonal $\mathbb{Z}$-basis, then at most two coordinates of $r$ are nonzero.
- **`Kourovka945.prime_power_mod4_three_at_most_one`**: If additionally $p \equiv 3 \pmod 4$, then at most one coordinate of $r$ is nonzero (derived via $4$-element multiplication-and-negation orbits in $(\mathbb{Z}/p\mathbb{Z})^\times$ ruling out $a^2 \equiv -1 \pmod p$ in `mod4_three_no_neg_one_sq`).

## Verified Concrete Instances (Kernel `decide`)

All six concrete instances in Section 10 of `Kourovka945.lean` reduce completely in Lean's kernel from `norm_criterion_iff` via `by decide`:
- `example_sixth_sixth`: $(1/6, 1/6) \in \mathbb{Q}^2$ admits an orthogonal $\mathbb{Z}$-basis (e.g., $(1/6, 1/6)$ and $(1/2, -1/2)$).
- `example_half_half_half`: $(1/2, 1/2, 1/2) \in \mathbb{Q}^3$ has no orthogonal $\mathbb{Z}$-basis.
- `example_sixth_5sixth_third`: $(1/6, 5/6, 1/3) \in \mathbb{Q}^3$ admits an orthogonal $\mathbb{Z}$-basis.
- `example_denom_30_dim4`: $(18/30, 2/30, 1/30, 1/30) \in \mathbb{Q}^4$ admits an orthogonal $\mathbb{Z}$-basis.
- `example_denom_42_dim3`: $(19/42, 41/42, 10/42) \in \mathbb{Q}^3$ admits an orthogonal $\mathbb{Z}$-basis.
- `example_denom_42_dim4`: $(12/42, 22/42, 1/42, 1/42) \in \mathbb{Q}^4$ admits an orthogonal $\mathbb{Z}$-basis.

## Reproduction

Run the repository verifier with Lean 4.36.0 (pure `Init`, zero Mathlib dependencies):

~~~sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-21535/artifacts/tomduenas-kourovka-9-45-orthogonal-basis/Kourovka945.lean
~~~

Local check output: `[PASS]` with axiom audit across 716 declarations using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
