# Initialization scope of the three-dimensional memory result

The catalog says a three-dimensional code has a stretched-exponential memory lifetime. The input of the bound matters. Balasubramanian, Davydova and Lin, Theorem 1.1, encode the logical qubit tensored with a Gibbs state on the syndrome register. Section 1.3 explicitly leaves efficient passive initialization unresolved, and notes possible bottlenecks in mixing from proposed starting states. Section 1.2 and the discussion of their deterministic embedding also distinguish the random construction used in the lifetime proof from the explicit variant. [Primary source, May 2026](https://arxiv.org/html/2605.10943v1)

Hayden's variant establishes positive-temperature stability without perturbations and zero-temperature stability under weak perturbations in Part I. It also leaves efficient passive preparation open in §8.3. Part I previews a companion analysis and links a formal statement for fixed positive-temperature windows, but an equilibrium-based lifetime result still needs its own preparation argument. [Part I, November 2026](https://arxiv.org/html/2611.21749v1#S8.SS3) · [Author's formal statements](https://github.com/pmhayden/passive-quantum-memory/blob/main/Challenge.lean)

The previous closed audit #2493 identified omitted Hamiltonian and bath conditions and used a classical Ising example. The additional loophole here persists even when a model stores a quantum qubit, specifies a bath, and has a rigorous thermal-encoding bound. One may silently replace its initialized syndrome distribution by the ground syndrome. The two states need separate certificates. [Prior audit](https://github.com/Okidoki9903/unsolved-science/pull/2493)

## Exact witness for the logical implication

Let $L$ be a logical qubit, $S$ a register of $m$ syndrome qubits, and $H=I_L\otimes\sum_j |1\rangle\langle1|_j$. At $\beta=\log 2$, the Gibbs probability of the all-zero syndrome is $p_m=(2/3)^m$. Take the Lindblad jump $J=Z_L\otimes|0^m\rangle\langle0^m|$, with generator $\mathcal L(X)=JXJ-\{J^2,X\}/2$. The jump is Hermitian, commutes with the Gibbs state, and its dissipator is self-adjoint in the Gibbs-weighted inner product. The syndrome is preserved. Only the all-zero block dephases, at logical coherence rate 2.

For a $|+\rangle$ logical input, direct evaluation of the $2\times2$ blocks gives
$$
\begin{aligned}
\|\Phi_t(\rho_L\otimes\rho_{S,\beta})-\rho_L\otimes\rho_{S,\beta}\|_1
 &=p_m(1-e^{-2t}),\\
\|\Phi_t(\rho_L\otimes|0^m\rangle\langle0^m|)-\rho_L\otimes|0^m\rangle\langle0^m|\|_1
 &=1-e^{-2t}.
\end{aligned}
$$
The Gibbs-encoding error is bounded by $p_m$ uniformly in time and logical input, since $|+\rangle$ maximizes the magnitude of the qubit off-diagonal element. For ground encoding, the $|+\rangle$ error is $1/2$ already at $t=(\log 2)/2$. Tracing out the syndrome gives the same trace-norm displacement, as all changes occur in one block. The jump has support on the whole syndrome register and the bath leaves each syndrome invariant. This is a counterexample to inferring a worst-input guarantee from a thermal-input guarantee under general Gibbs-preserving quantum dynamics. It makes no claim about the actual BDL code under its local bath.

## A local witness for decoded storage

A separate example separates the initializations even with strictly local jumps when the criterion is decoded logical storage. Use an odd number $m$ of data–gauge pairs on a line embedded in 3D. The Hamiltonian is the same sum of on-site gauge penalties, with no data term. For each pair use the jump $J_j=Z_j\otimes|0\rangle\langle0|_{S_j}$. Each jump is bounded, supported on one pair, Hermitian, and commutes with Gibbs. The bath preserves gauge bits, so this example permits invariant sectors. Encode a qubit in the phase-flip repetition subspace spanned by $|+\rangle^{\otimes m},|-\rangle^{\otimes m}$ in the degenerate ground space. The data code subspace is fixed in both encodings and temperature only changes the auxiliary gauge register. The extra ground-state degeneracy and invariant gauge sectors distinguish this diagnostic model from a topological code with a mixing bath.

For an active pair the physical $Z$-error probability is $(1-e^{-2t})/2$. For independent Gibbs gauge bits with $\Pr(S_j=0)=2/3$ the averaged data channel has independent error probability $q_\beta\le1/3$. The repetition decoder corrects up to $(m-1)/2$ phase errors, giving logical error probability at most $e^{-m/18}$ at every time by Hoeffding's inequality. The correction works on a coherent qubit because the complementary phase-flip errors share a syndrome and the decoder inverts the smaller-weight representative.

For ground gauge bits every pair is active. At $t=(\log(4m))/2$, two equally likely logical inputs $|+\rangle^{\otimes m}$ and $|-\rangle^{\otimes m}$ yield diagonal distributions in the product $X$ basis, with one-bit total variation $1/(4m)$. Coupling each pair of bits yields full-distribution total variation at most $m/(4m)=1/4$. Their optimal distinguishing error is therefore at least $3/8$. Any decoded storage channel that preserved those two basis states better than this would contradict the optimal distinguishing bound. The exact replay verifies the majority decoding errors using binomial sums. It shows the initialization distinction for a bounded-range Markovian model. It does not establish any limitation of the BDL code or its decoder.

Run the exact finite matrix and binomial checks from the repository root.

~~~bash
python3.12 submissions/solutions/PHYS-10120/artifacts/shunyaekam-thermal-encoding-scope/check_initialization.py
~~~

## Proposed catalog wording

Record the literature result as a low-temperature stability theorem for the specified 3D code, local bath, and Gibbs-syndrome encoding. Give initialization its own question. For example, ask whether a specified local preparation starting with the encoded qubit and a ground-syndrome ancillary state approaches the corresponding thermal encoding to trace-norm error $1/10$ in time polynomial in the system size, uniformly over logical inputs, while preserving decodable logical information. State the bath and temperature precisely and require the bound over the whole family. Also distinguish the original BDL preprint and the variant of Hayden, and cite the selected theorem directly.
