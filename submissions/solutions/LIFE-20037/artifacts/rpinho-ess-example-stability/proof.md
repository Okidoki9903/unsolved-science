# LIFE-20037: stability of the ESS in Bernhard & Shaiju's example (partial answer)

Source: P. Bernhard and A. J. Shaiju, "Evolutionarily Stable Strategies and Dynamics: Tutorial, Example, and Open Problems" (2005, revised 2007), https://www-sop.inria.fr/members/Pierre.Bernhard/publications/bersha05.pdf

The paper's open problem (Section 5) is the local stability, "in an appropriate topology", of an ESS or ERS under the replicator dynamics when the trait space is continuous. This note answers it for the paper's own example (Section 3): X = [0,1], 0 < λ < 1,

    H(x,y) = max{x - y, λ(y - x)},   p = λ/(1+λ) δ_0 + 1/(1+λ) δ_1   (Theorem 7).

Notation as in the paper: G(x,q) = ∫ H(x,y) q(dy), F(r,q) = ∫ G(x,q) r(dx). Q and P are the CDFs of q and p on [0,1], and C(q) = ∫_0^1 (Q(t) - P(t))^2 dt.

## 1. Exact identity (the game is strictly negative definite)

For every probability measure q on [0,1]:

    F(p,q) - F(q,q) = (1+λ) C(q).

Proof. Put d = q - p, a signed measure of total mass 0. The paper shows G(x,p) = λ/(1+λ) for all x, so F(d,p) = 0 and F(p,q) - F(q,q) = -F(d,q) = -F(d,p) - F(d,d) = -F(d,d). Since H(x,y) + H(y,x) = (1+λ)|x - y|, F(d,d) = (1+λ)/2 ∫∫ |x - y| d(dx) d(dy). Write |x - y| = ∫_0^1 (1{x ≤ t < y} + 1{y ≤ t < x}) dt. With D the CDF of d, ∫∫ 1{x ≤ t} 1{y > t} d(dx) d(dy) = D(t)(0 - D(t)) = -D(t)^2, so ∫∫ |x - y| dd dd = -2 ∫_0^1 D^2 and F(d,d) = -(1+λ) ∫_0^1 D^2. ∎

Consequences:
- Theorem 7 (p is a superior strategy, strictly for r ≠ p) in three lines instead of Sections 3.2-3.3.
- The margin is (1+λ) times the squared L2 distance between CDFs. That distance is weakly continuous and metrizes the weak topology on ∆([0,1]) (W1(q,p) = ∫|Q - P| ≤ C(q)^{1/2}). So p is an ERS with an explicit margin.
- p is the only Nash point: if r is a Nash point, F(p,r) ≤ F(r,r), so C(r) = 0 and r = p.

`ess_check.py` checks the identity in exact rational arithmetic on 400 random finitely supported q and random λ (claim A).

## 2. Replicator dynamics from states that charge 0 and 1: global convergence

Let q(0) have q(0)({0}) > 0 and q(0)({1}) > 0. Atoms persist under (7), and V(q) = Σ_{i∈{0,1}} p_i ln(p_i / q({i})) satisfies V ≥ 0, V = 0 only at p, and

    dV/dt = F(q,q) - F(p,q) = -(1+λ) C(q(t)).

So ∫_0^∞ C(q(t)) dt ≤ V(q(0))/(1+λ). |H| ≤ 1 gives ||dq/dt||_TV ≤ 2, so t ↦ C(q(t)) is Lipschitz, and Barbalat's lemma gives C(q(t)) → 0. Hence W1(q(t), p) → 0: q(t) → p weakly, from every initial state that charges both endpoints (a global basin, with an exact rate identity).

Credit: local asymptotic stability in the variation norm of finitely supported strongly uninvadable states is proved in general by Hingu, Rao and Shaiju, "Evolutionary Stability of Polymorphic Population States in Continuous Games", arXiv:1605.07544 (2016), Theorem 11. What is added here is the global basin for this example and the exact identity behind it.

## 3. In the weak topology p is not asymptotically stable

For every ε in (0, 1/2), p_ε = λ/(1+λ) δ_ε + 1/(1+λ) δ_{1-ε} is a rest point of the replicator dynamics:

    G(ε, p_ε) = G(1-ε, p_ε) = F(p_ε, p_ε) = λ(1 - 2ε)/(1+λ),

and W1(p_ε, p) = ε. Faces of ∆(X) are invariant (the paper's Proposition 5), so the trajectory from p_ε stays at p_ε. Every weak neighbourhood of p therefore contains rest points other than p, and p is not asymptotically stable in the weak topology. Because H(x,y) is positively homogeneous in x - y, the game on [ε, 1-ε] is a rescaled copy of the example, and Section 2 applies to it: every q(0) supported in [ε, 1-ε] that charges ε and 1-ε converges weakly to p_ε, not to p. The rest points p_ε are not Nash points: G(0, p_ε) - F(p_ε, p_ε) = λε > 0, so they are invadable from outside their support, but the replicator dynamics cannot reach traits it does not already carry.

`ess_check.py` checks the rest-point equalities and G(0,p_ε) - F = λε exactly for λ in {1/10, 1/2, 9/10} and ε in {1/4, 1/100, 10^-6} (claim B).

So for this example the answer is: asymptotically stable in the variation norm (with a global basin on states charging 0 and 1), and not asymptotically stable in the weak topology.

## 4. Numerics from atomless initial densities (evidence, not proof)

The paper restricts the dynamics to densities (its footnote 7), and p has no density, so this is the case the open problem is about. `ess_check.py` integrates the replicator dynamics for λ = 0.3 and 0.7 from the uniform, Beta(2,2) and a mid-heavy Gaussian density, on a grid with geometric spacing down to 1e-12 at both ends (3000 points, LSODA, rtol 1e-9), up to t = 400. In all six runs W1(q(t), p) decreases at every reported time and falls to 0.009-0.016 at t = 400, roughly like 1/t (e.g. λ = 0.3, uniform: 0.322, 0.299, 0.224, 0.118, 0.042, 0.011 at t = 0, 1, 5, 25, 100, 400). The discrete superiority gap matches (1+λ)C(q) to 4 digits along every run. This suggests that densities converge weakly to p, at rate about 1/t, but it is not a proof.

## Still open

- A proof that every atomless initial density converges weakly to p (Section 4 is numerical).
- Whether p is Lyapunov stable in the weak topology. Oechssler and Riedel (J. Econ. Theory 107, 2002) prove weak Lyapunov stability of ERS for doubly symmetric games; this H is not symmetric (H(x,y) ≠ H(y,x)), so their result does not apply directly.
