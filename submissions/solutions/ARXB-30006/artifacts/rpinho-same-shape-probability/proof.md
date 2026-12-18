# ARXB-30006: probability that two independent DTCS(n) trees have the same shape

Source: D. J. Aldous and S. Janson, "The Critical Beta-splitting Random Tree II: Overview and Open Problems", arXiv:2303.02529v3, Section 4.6:

> What is the probability that two independent copies of DTCS(n) have the same shape? Numerics for n ≤ 200 suggest a probability ≍ 0.44^n, but as in the discussion around Figure 8 we have little confidence that this is the correct asymptotics.

DTCS(n) splits n leaves into (i, n − i) with q(n,i) = n / (2 h_{n−1} i (n − i)), recursively. "Shape" means left and right are not distinguished. Let S(n) = Σ_t P(t)^2 over shapes t of size n.

## Answer

S(n) = ρ^{n + o(n)} for a constant ρ, so the decay is geometric. The rate is a bit below 0.44:

- rigorous: ρ exists, and ρ ≥ 0.43014;
- numerical: ρ = 0.431753 (extrapolated from exact-recursion values up to n = 3000), with S(n) ≈ C n^{1.12} ρ^n.

The polynomial factor n^{1.12} explains the 0.44 seen at n ≤ 200: S(200)^{1/200} = 0.4489, S(1000)^{1/1000} = 0.4359, S(3000)^{1/3000} = 0.4333, and S(n)^{1/n} keeps decreasing slowly towards ρ.

## Exact recursion

For k ≥ 1 let S_k(n) = Σ_t P(t)^k, so S = S_2. Condition on the root split. An unordered shape with distinct subtrees t1, t2 of sizes i ≠ n − i has probability 2 q(n,i) P(t1) P(t2). When i = n − i = m, a shape with two distinct subtrees has probability 2 q P(t1) P(t2), and one with equal subtrees has probability q P(t1)^2. Summing P^k:

    S_k(n) = Σ_{1 ≤ i < n/2} (2q(n,i))^k S_k(i) S_k(n−i)  +  [n = 2m] ( (2q)^k (S_k(m)^2 − S_2k(m))/2 + q^k S_2k(m) ),   q = q(n,m).

`same_shape.py` checks this against brute-force enumeration of all shapes with exact fractions for n ≤ 13 (S(4) = 73/121, S(5) = 1141/3025, ...), then evaluates it in 60-digit arithmetic up to n = 3000.

## ρ exists (de Bruijn-Erdős)

All terms are nonnegative. For a + b = n and a ≠ b, keeping the (a, b) term gives S(n) ≥ (2q(n,a))^2 S(a) S(b). For a = b = m, the middle term is 2q^2 S(m)^2 − q^2 S_4(m) ≥ q^2 S(m)^2, since S_4 ≤ S^2. In both cases S(a + b) ≥ q(n,a)^2 S(a) S(b), and q(n,a) ≥ 1/(2 n h_{n−1}). So f = −ln S satisfies

    f(a + b) ≤ f(a) + f(b) + φ(a + b),   φ(n) = 2 ln(2 n h_{n−1}),

with φ nondecreasing and Σ φ(n)/n^2 < ∞. By the de Bruijn-Erdős theorem (Indag. Math. 14 (1952) 152-163), ℓ = lim f(n)/n exists, finite because f ≥ 0. Put ρ = e^{−ℓ}.

## Rigorous lower bound

Using only the doubling step, S(2n) ≥ q(2n,n)^2 S(n)^2 with q(2n,n) = 1/(n h_{2n−1}). Iterating from m gives

    f(2^j m)/(2^j m) ≤ f(m)/m + Σ_{i=1}^{j} 2 ln(2^{i−1} m h_{2^i m − 1}) / (2^i m).

Let j → ∞ and use h_{M−1} ≤ ln(M − 1) + 1: with m = 3000, S(3000)^{1/3000} = 0.433319 and the tail sum is 0.00736, so ρ ≥ 0.43014.

## Extrapolation (numerical, not a proof)

Least squares of S(n)/S(n−1) = ρ + a/n + b/n^2 over 1000 ≤ n ≤ 3000 gives ρ = 0.4317533, a = 0.4836, b = 6.95, max residual 5.1e-8. That is S(n) ≈ C n^{α} ρ^n with α = a/ρ ≈ 1.12. There is no rigorous upper bound on ρ here. The fact that S(n)^{1/n} decreases in all computed n (it is 0.4333 at n = 3000) is evidence for ρ < 0.4333, not a proof.

## Still open

- A closed form or characterisation of ρ, and a proof of the n^{α} prefactor (α ≈ 1.12, possibly with log corrections).
- Open Problem 7 (number of distinct clade shapes, and so on) is not addressed.
