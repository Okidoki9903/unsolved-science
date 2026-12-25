# Two counterexamples for a model of evolutionary trees

Both parts of **Ansatz 20** in Aldous and Janson’s critical beta-splitting tree survey fail under the stated hypotheses. The conjecture asks when a large evolutionary tree can be analyzed by replacing its finite probabilities of visiting ancestral group sizes with their limiting values. One counterexample uses a bounded reward. The other uses the expected number of leaves lost at each split. [Original conjecture, Open Problem 8](https://arxiv.org/html/2303.02529v3#S4.SS7)

- **When the limiting sum is finite.** Give one point for each visited group whose size is a power of two, starting at 32. The proposed limiting sum is below 14/31. Every tree that starts at one of those sizes earns at least one point immediately. The proposed convergence cannot hold.
- **When the limiting sum diverges.** Follow one leaf through the tree. If it starts in a group of size n, the successive decreases in group size add to exactly n − 1. Replacing visit probabilities with their limits assigns this same calculation the value 6(n − 1)/π². The true-to-predicted ratio is exactly **π²/6 ≈ 1.644934** for every n ≥ 2.

The proof also gives corrected leading constants for two widely used measures of how unevenly a tree splits. The expected ordinary Colless index grows as **(3/π²)n(log n)²**, and the expected quadratic Colless index grows as **n² log n**, for the definitions in the cited survey. A second-order calculation gives a quadratic correction of **(γ − 1 − π²/6)n²**, approximately **−2.0677184 n²**. A separate identity using the survey’s total cophenetic index recovers the leading quadratic term. [Derivations and finite bounds](proof.md)

| Quadratic Colless check | Value |
|---|---:|
| Exact mean at four leaves | 40/11 |
| Mean at 16,384 leaves, divided by n² and centered by subtracting log n | −2.065565 |
| Proven limit of the centered quantity | −2.067718 |

These are mathematical results for a model of how evolutionary trees branch. Later work establishes useful restricted forms of the proposed approximation, including a convergent case for rewards that decay at a polynomial rate. The wider search for uniform bounds in the catalog problem continues. [Brandenberger et al.](https://arxiv.org/html/2505.24821v3#S1.SS1) · [Svihla](https://arxiv.org/abs/2611.00347)

## Verification

The [Lean proof](Occupation.lean) establishes the finite expected-decrement recurrence and its unique solution over exact rational numbers. Lean 4.36.0 compiled it, the repository’s checker replayed its kernel export, and its axiom audit passed. The real-valued substitution, bounded sparse example, and tree-balance asymptotics are proved in the [mathematical argument](proof.md).

The [independent check](check.py) compares forward visit probabilities with root-split recursion using exact fractions through 56 leaves. It tests 505 instances of a family of binomial identities and enumerates all 6,917 ordered binary tree shapes with 2 through 10 leaves, checking the cophenetic identity on every shape. Floating-point calculations extend to 16,384 leaves. They illustrate the asymptotic result.

Run from the packet directory using Python 3.11. The calculations use model equations and require no biological sample data.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python check.py replay
lean Occupation.lean
```
