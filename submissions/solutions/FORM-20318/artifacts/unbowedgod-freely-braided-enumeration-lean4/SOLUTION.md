# Freely braided permutations: enumeration for all n and Mathar's recurrence

Lean file: `FreelyBraidedEnumeration.lean` (Lean 4.36.0, Mathlib; 246 declarations, only `propext`,
`Classical.choice`, `Quot.sound`; no `native_decide`).

## Question

Green and Losonczy (2002) ask for f(n), the number of permutations of n letters avoiding 3421, 4231,
4312 and 4321. FORM-20318 is Mansour's paper (DMTCS 6 (2004) 461-470), which gives the generating
function. OEIS A108600 also records, marked "Conjecture" (R. J. Mathar, 24 Aug 2013):

    (1-n) a(n) + (7n-10) a(n-1) + 2(1-4n) a(n-2) + 8(11-2n) a(n-3)
      + (n-1) a(n-4) + 3(2-n) a(n-5) + 2(11-2n) a(n-6) = 0.

## Results (all proved in Lean, for the permutations themselves, for every n)

| theorem | statement | status before |
|---|---|---|
| `mathar` | Mathar's recurrence holds for all n ≥ 6 | conjecture (2013) |
| `recurrence_catalan` | (n+3)(f(n+4) − 4f(n+3) − f(n)) = −5(5n+3) c(n), c = Catalan | I found it nowhere |
| `green_losonczy`, `enumeration` | Mansour's generating function | Mansour 2004, proof on paper |
| `closed_form` | F = (1−3x−x²+x³−x²(1+x)²C)/(1−4x−x⁴) | printed with a wrong denominator |
| `printed_false'`, `printed_coefficient` | the second form in Theorem 1.3 (denominator 1−4x−x²) is false | I found no erratum |

`f_eq_card` identifies f(n) with the number of `σ : Equiv.Perm (Fin n)` that avoid the four patterns.

## Proof

1. *Generating tree.* Write a permutation backwards, so that the patterns become 1234, 1324, 2134,
   1243, and insert a new maximum. It may go exactly into the sites 0, …, k ("active"); let r be the
   length of the longest decreasing prefix. The labels (k, r) determine the labels of the children:
   site 0 gives (k+1, r+1); site 1 gives (k+1, 1) if r ≥ 2 and (2, 1) if r = 1; site j ≥ 2 gives
   (min(j,r), min(j,r)). (`av_insert`, `Lab.zero`, `Lab.one`, `Lab.large`, `tree_complete`,
   `tree_nodup`.)
2. *Counting.* Let t be the generating function of the level sizes and e that of the sum of k − 1
   over the nodes with r = 1. Counting children gives (1+x)e = (1−x)t − 1. Weighting a node by C^r,
   where C = 1 + xC² is the Catalan series, telescopes (the kernel method) to t = C² + xC³e. Solving
   the two equations and F = 1 + xt gives the closed form.
3. *Mathar's recurrence.* The closed form gives f(n+4) = 4f(n+3) + f(n) − h(n) with
   h(n) = c(n+2) + 2c(n+1) + c(n) = 5(5n+3)c(n)/(n+3). Mathar's operator factors as
   (1−n) + (3n−6)S + (4n−22)S² applied to the operator 1 − 4S − S⁴ (S the shift), so the conjecture
   is the identity (m+5)h(m+2) = (3m+12)h(m+1) + (4m+2)h(m).

## Prior art and scope

The enumeration was found and proved on paper by Mansour in 2004, and the question of Green and
Losonczy has been answered since then; here it gets a formal proof by a different and shorter route.
New are the proof of Mathar's recurrence, the Catalan recurrence and the corrected second closed form.
I checked OEIS A108600 on 1 December 2026 UTC: the recurrence is still marked as a conjecture there.

## Reproduce

    python tools/lean_check.py submissions/solutions/FORM-20318/artifacts/unbowedgod-freely-braided-enumeration-lean4/FreelyBraidedEnumeration.lean
