# Audit of FORM-21777: every numbered conjecture of the source is already settled

Source: N. Aydin, P. Liu, B. Yoshino, *Polycyclic codes associated with trinomials: good codes and open questions*
(arXiv:2106.12065). Its conjectures are 3.5, 4.1, 4.2, 4.5, 4.7, 4.10 and 4.11.

M. Shi, H. Lu, S. Zhou, J. Xu, Y. Zhu, *Equivalence and duality of polycyclic codes associated with trinomials over
finite fields* (arXiv:2204.12433) treat all seven: 3.5, 4.2 and 4.11 are refuted, while 4.1, 4.5, 4.7 and 4.10 are
proved (4.10 with the trivial code excluded).

## What Lean checks

- `literal_conjecture_4_10_false`: Conjecture 4.10 read literally ("there is no self-dual or self-orthogonal or
  dual-containing polycyclic codes over the binary field") is false, because g = 1 gives the whole space.
- `no_self_orthogonal`, `no_dual_containing`: with trivial codes excluded the conjecture is true for all n and i.
  The dual-containing part has a short proof. If C^⊥ ⊆ C over F_2, every v ∈ C^⊥ satisfies v·v = v·1 = 0, so the
  all-one word lies in C^⊥⊥ = C. Hence g divides X^n − 1 and X^n + X^i + 1, so g divides X^i, and g is a unit.
- `conjecture_4_11_false`: the counterexample of Shi et al., X + 1 | X³ + X − 1 over F_3, n = 3.

## Numerical sanity check (not formalized)

Exhaustive enumeration over F_2 (n ≤ 24), F_3 (n ≤ 12), F_4 (n ≤ 10), F_5 (n ≤ 9), F_7 (n ≤ 7) found no exception to
4.7 or to the corrected 4.10. Weight distributions of the codes in 4.5 (characteristic two) and of their duals
agree over F_2 (m ≤ 14), F_4 (m ≤ 6) and F_8 (m ≤ 4). No novelty is claimed.
