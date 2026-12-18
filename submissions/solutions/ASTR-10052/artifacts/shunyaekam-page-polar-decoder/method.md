# Constructive replication of late Page-qubit recovery

This independently verifies the 24-qubit Haar benchmark of [PR #987](https://github.com/Okidoki9903/unsolved-science/pull/987) for ASTR-10052.M2. The moment comes from the scalar distribution of a Pauli expectation in a Haar state. A radiation-only polar decoder implements the recovery and gives the same rigorous Bell-overlap floor. The result concerns the finite state model motivated by AMPS. [AMPS](https://arxiv.org/abs/1207.3123)

## Exact probability and the Page curve

Let $R$ contain the first $k$ qubits, $B$ the next qubit, and $A$ the remaining qubits with dimension $a=2^{23-k}$. Write $D=2^{24}$ for total dimension. For Haar $\lvert\psi\rangle$, define $\rho=\rho_{BA}$, $\sigma=I_B/2\otimes\rho_A$, and $T=\tfrac12\|\rho-\sigma\|_1$. Expand $\rho-\sigma$ in tensor-product Paulis on $BA$. It contains exactly the $3a^2$ terms having a nonidentity Pauli on $B$. For each such Pauli (extended by identity on $R$), the probability mass in its positive eigenspace is $\operatorname{Beta}(D/2,D/2)$, since independent complex Gaussians have exponential squared magnitudes. Consequently the squared Pauli expectation has mean $1/(D+1)$. Pauli orthogonality yields
$$
\mathbb E\operatorname{Tr}(\rho-\sigma)^2
 = \frac{3a^2}{2a(D+1)}.
$$
The singular-value inequality $\|X\|_1^2\le 2a\|X\|_2^2$ gives $\mathbb E T^2\le 3a^2/[4(D+1)]$. Markov's inequality and a union bound over $k=19,\ldots,23$ give
$$
\Pr[T\le 1/64\text{ at all five cuts}]
 \ge 1-\frac{3(16^2+8^2+4^2+2^2+1)}{4(D+1)(1/64)^2}
 = \frac{15729665}{16777217}.
$$
Here the same state is used at each cut. For any CPTP channel on $A$ the Bell overlap on its output qubit paired with $B$ is $1/4$ on $\sigma$, so trace distance bounds the overlap on $\rho$ above by $1/4+T$. The common event gives the ceiling $17/64$.

The Page–Sen expectation for subsystem dimensions $m\le n$ is $H_{mn}-H_n-(m-1)/(2n)$. For an emission before the midpoint, $m$ doubles, $n$ halves, and the increase is $H_n-H_{n/2}-(3m-1)/(2n)$. There are $n/2$ harmonic terms each at least $1/n$, while $m/n\le 1/4$, so each increase exceeds $1/8$ nats. The curve is symmetric under exchanging the pure state's two subsystems. Thus all five tested cuts lie strictly on the descending branch and have negative mean $S(RB)-S(R)$. [Page](https://arxiv.org/abs/gr-qc/9305007) · [Sen](https://arxiv.org/abs/hep-th/9601132)

## Constructive decoder

Order a state coefficient matrix $\Psi$ with $BA$ indexing rows and $R$ indexing columns. Then $\rho=\Psi\Psi^\dagger$. Use the left polar decomposition $\Psi=\sqrt{\rho}\,Q$, where $Q$ is a coisometry on the support and can be extended with orthogonal rows if $\rho$ is singular. The radiation dimension on these cuts is at least $2a$. A radiation-side unitary with first $2a$ rows $\bar Q$, followed by discarding unused degrees of freedom, implements the canonical purification with coefficient matrix $\sqrt{\rho}$. In matrix notation the relevant output is $\Psi Q^\dagger=\sqrt{\rho}$. Decode the first of those output factors, of dimension 2, and trace the remaining factor of dimension $a$. Equivalently, map the supported subspace using the coisometry and complete the channel trace-preservingly outside it.

The canonical purification of $\sigma$ is the Bell state times the canonical purification of $\rho_A$. Its overlap amplitude with the canonical purification of $\rho$ is $\operatorname{Tr}(\sqrt{\rho}\sqrt{\sigma})\ge 1-T$. This follows from the Powers–Størmer inequality $\|\sqrt{\rho}-\sqrt{\sigma}\|_2^2\le\|\rho-\sigma\|_1$. The joint Bell projector contains the entire comparison purification. Thus the computed decoder has Bell overlap at least $(1-T)^2$, yielding $3969/4096$ on the same event. This is a state-dependent decoder and the theorem concerns each cut separately. [Powers and Størmer, Lemma 4.1](https://doi.org/10.1007/BF01645492)

## Replay

The exact fraction and the Page-curve check run without dependencies. The optional floating-point replay uses NumPy 2.4.4, four fixed-seed full 24-qubit complex Gaussian states, and about 1 GiB peak memory. It also checks the polar map by direct multiplication on a separate complex control, plus a perfect encoded Bell control and an independent-interior Bell control.

~~~bash
python3 check_page_decoder.py
OPENBLAS_NUM_THREADS=1 python3 check_page_decoder.py --samples 4
~~~

The four diagnostics at every cut have decoded overlap above $0.999987$ and trace distance below $0.003$. The probability guarantee is the exact analytical certificate. The sample is a reproducibility check on the decoder.
