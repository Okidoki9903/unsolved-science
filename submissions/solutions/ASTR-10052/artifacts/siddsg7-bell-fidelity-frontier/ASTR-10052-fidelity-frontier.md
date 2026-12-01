# ASTR-10052.M2 · Sharp horizon-pair fidelity bounds for a descending Page curve

In a finite-dimensional model with separate early radiation, outgoing mode, and interior partner, a late qubit that lowers the radiation entropy by half a bit can have at most **0.64546** fidelity with an ideal Bell pair across the horizon. With identical thermal marginals of weights \((0.9,0.1)\), the corresponding bound for a decrease of half the mode's thermal entropy is **0.86606**. Both bounds can be attained in the model. Fidelity here is the probability of projecting onto the chosen pure partner state. [AMPS firewall argument](https://arxiv.org/abs/1207.3123) · [Mathur's small-corrections theorem](https://arxiv.org/abs/0909.1038)

## Bound for a maximally entangled partner

Let \(R\) be the early radiation, \(B\) an outgoing mode of dimension \(d\), and \(C\) its proposed partner of the same dimension. Suppose \(S(B\mid R)\le-\gamma\), where all entropies are in bits. Strong subadditivity gives weak monotonicity \(S(B\mid C)\ge-S(B\mid R)\ge\gamma\). If \(F\) is the overlap with a chosen maximally entangled state \(\Phi\), measurement with \(\{\Phi,I-\Phi\}\) gives probabilities \((F,1-F)\) on \(\rho_{BC}\) and \((1/d^2,1-1/d^2)\) on \(I_B/d\otimes\rho_C\). Relative entropy cannot increase under that measurement. Using \(D(\rho_{BC}\|I_B/d\otimes\rho_C)=\log_2d-S(B\mid C)\) gives
\[
\gamma\le h_2(F)+(1-F)\log_2(d^2-1)-\log_2d.
\]
The largest allowed \(F\) is the root on the descending branch \(F\ge 1/d^2\). Purify the isotropic state with weight \(F\) on \(\Phi\) and equal weight on all orthogonal states into \(R\). Then the two inequalities are equalities, proving sharpness. This uses a finite-dimensional entropy–fidelity argument related to quantum Fano bounds. [Schumacher's quantum Fano inequality](https://doi.org/10.1103/PhysRevA.54.2614)

## Bound for fixed thermal qubits

Suppose both qubits have marginal \(\operatorname{diag}(a,1-a)\) and write \(b=1-a\). The target pair is \(\sqrt a\,|00\rangle+\sqrt b\,|11\rangle\). Averaging over conjugate diagonal phase rotations preserves the fidelity and both marginals, and increases joint entropy. Averaging the resulting state with its complex conjugate makes the remaining coherence real and again increases entropy. The equal marginals force the diagonal to be \((a-t,t,t,b-t)\), with real coherence only between \(|00\rangle\) and \(|11\rangle\). At fixed overlap \(F\), that coherence is
\[
c=\frac{F-a^2-b^2+t}{2\sqrt{ab}},\qquad
0\le t\le \min(a,b),\qquad c^2\le(a-t)(b-t).
\]
The joint entropy is the entropy of eigenvalues \(t,t,(1-2t\pm\sqrt{(a-b)^2+4c^2})/2\). Maximize this entropy over the one feasible parameter \(t\), then find the largest \(F\) for which the maximum is at least \(h_2(a)+\gamma\). The objective is concave along the affine line at fixed \(F\). Its maximum at fixed fidelity is concave in \(F\) and decreases above the product-state overlap \(a^3+b^3\), because the product state uniquely maximizes the joint entropy with the prescribed marginals. A purification of the optimizing pair attains the bound. The code checks the optimizer against a direct grid of positive matrices and verifies the purifications by taking their partial traces.

| Larger marginal weight \(a\) | Zero entropy decrease | Half the mode's thermal entropy | All of the mode's thermal entropy |
|---:|---:|---:|---:|
| 0.50 | 0.81071 | 0.64546 | 0.25000 |
| 0.80 | 0.87475 | 0.76793 | 0.52000 |
| 0.90 | 0.92678 | 0.86606 | 0.73000 |

## Charge-constrained Page benchmark

I computed the exact mean Page curve of 48 qubits at fixed Hamming weight. The usual Page formula applies inside each charge block. The block dimensions are \(\binom{k}{q}\) and \(\binom{48-k}{Q-q}\) when the early radiation has \(k\) qubits and charge \(q\), and the full system has charge \(Q\). The random block weights have a Dirichlet distribution with parameters equal to the products of these dimensions. Using their average entropy and the Page formula gives the mean radiation entropy. Four 1,500-state simulations at ten qubits reproduced the formula within 1.7 Monte Carlo standard errors. [Page's mean entropy](https://arxiv.org/abs/gr-qc/9305007) · [Charge-sector entropy](https://doi.org/10.1103/PhysRevD.100.105010)

As an illustrative matching condition, I used the charge fraction to fix both thermal marginals and inserted the mean entropy decrease from qubit 25 into the sharp bound. At half filling, that first post-Page decrease is **0.44856 bits** and the overlap bound is **0.66591**. At total charge 5, the decrease is **0.02342 bits** and the bound is **0.91907**. This uses the Page curve as an entropy benchmark and assigns a separate hypothetical partner. The calculation assumes (R,B,C) are disjoint tensor factors, as in the entropy argument, and that the partner's marginal obeys the specified thermal constraint. Whether the factorization and constraints describe a black hole interior remains open.

## Reproduce

Install the pinned Python dependencies and run `python tradeoff.py replay.json` to verify the bounds, explicitly construct the saturating states, and reproduce the Page controls. Run `python plot.py frontier.png` to regenerate the figure.
