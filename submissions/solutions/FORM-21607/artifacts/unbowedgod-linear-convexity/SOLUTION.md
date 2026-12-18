# Linearly convex sets: negative answers to Questions 1, 2 and 8 of Zelinskii (2008)

Source: Yu. B. Zelinskii, *Some unsolved problems of complex linear convex analysis* (in Ukrainian),
Matematychni Studii 30 (2008), no. 2, 195-197, doi:10.30970/ms.30.2.195-197, open access at
http://matstud.org.ua/texts/2008/30_2/195-197.pdf.

The source lists twelve questions (plus 1a). This submission answers three of them, all in the
negative, and proves a partial result on a fourth. It is therefore filed as a `reduction`, not as a
solution of the catalog entry.

## The questions (verbatim, with translation)

Definition 1, p. 195: "Множину E ⊂ C^n називають лінійно опуклою, якщо для кожної точки
z ∈ C^n \ E існує комплексна гіперплощина, яка проходить через точку z і не перетинає E."
(A set E ⊂ C^n is called linearly convex if for every point z ∈ C^n \ E there is a complex
hyperplane which passes through z and does not meet E.)

Question 1, p. 195: "Нехай K ⊂ C^n є лінійно опуклим компактом з нетривіальною групою когомологій
H^i(K) ≠ 0. Чи вірно, що групи когомологій H^i(K) теж нетривіальні для усіх j 0 < j < i ? Для усіх
відомих прикладів це справедливо."
(Let K ⊂ C^n be a linearly convex compact set with a nontrivial cohomology group H^i(K) ≠ 0. Is it
true that the cohomology groups H^j(K) are nontrivial too for all j, 0 < j < i? This is so for all
known examples.) The second "H^i(K)" is a misprint for H^j(K): the author's monograph
(*Convexity. Selected topics*, Kyiv 2012, Question 30.5, p. 234) has H^j(K).

Definition 2 and Question 2, p. 196: "Множину E ⊂ R^n в n-вимірному дійсному евклідовому просторі
назвемо (n, m)-опуклою, якщо для кожної точки x ∈ R^n \ E існує m-вимірна площина, яка проходить
через точку x і не перетинає E." "Нехай K ⊂ R^n — (n, m)-опуклий компакт з нетривіальною групою
когомологій H^i(K) ≠ 0. Чи правильно, що на кожному інтервалі (0; [n/m]], ([n/m] + 1; 2[n/m]], ...,
(j[n/m] + 1; i] існує ціле число l таке, що H^l(K) ≠ 0, де [α] — ціла частина α, а
(j + 1)[n/m] ≥ i ?"
(Let K ⊂ R^n be an (n, m)-convex compact set with H^i(K) ≠ 0. Is it true that each of the intervals (0; [n/m]], ([n/m]+1; 2[n/m]], ..., (j[n/m]+1; i] contains an
integer l with H^l(K) ≠ 0, where [α] is the integer part and (j+1)[n/m] ≥ i?) In the monograph
(Conjecture 30.2, p. 234) the first interval is (0; n-m-1].

Question 8, p. 196: "Нехай K ⊂ C^n є компактом для якого усі перерізи комплексними m-вимірними
площинами лінійно опуклі (m > 1). Чи буде K лінійно опуклим компактом ?"
(Let K ⊂ C^n be a compact set, all of whose sections by complex m-dimensional planes are linearly
convex (m > 1). Will K be a linearly convex compact set?)

Question 9, p. 196: "Аналогічне до питання 8 для області D ⊂ C^n. Якщо m = 1 відповідь на обидва
питання негативна."
(The analogue of Question 8 for a domain D ⊂ C^n. If m = 1 the answer to both questions is negative.)

## Results and proofs

**Every subset E of the distinguished torus T^n = {|z_1| = ... = |z_n| = 1} of C^n is linearly
convex** (`linConvex_of_subset_torus`). Let z be outside E. If |z_j| ≠ 1 for some j, the hyperplane
{w_j = z_j} misses the torus. If z is on the torus, the linear form w ↦ Σ conj(z_j) w_j takes the
value n at z; on the torus all n summands have modulus 1, so the value n is taken only at w = z. The
corresponding hyperplane through z misses E.

**Every compact subset of R^n is homeomorphic to a linearly convex compact subset of C^n**
(`exists_linConvex_homeomorph`): apply x ↦ (exp(i x_j / R))_j with R at least the radius of the set.

**Question 1: no, for every n ≥ 3** (`sphere_linConvex`, `question1_fails`). Take K homeomorphic to
S^{n-1}: H^{n-1}(K) ≠ 0 while H^1(K) = ... = H^{n-2}(K) = 0. Already S² ⊂ T³ ⊂ C³ is a counterexample.

**Question 2: no, for (2n, 2n-2) and every n ≥ 3** (`sphere_planeConvex`, `question2_fails`). A
complex hyperplane is a real (2n-2)-plane of R^{2n}, so the same K is (2n, 2n-2)-convex. Here
[2n/(2n-2)] = 2n-(2n-2)-1 = 1, the first interval is (0; 1], and H^1(K) = 0 although H^{n-1}(K) ≠ 0
and n-1 > 1. So the failure does not depend on which interval length is meant, nor on how the other
intervals are read.

**Question 8: no, for all 1 < m < n** (`question8_fails`). Let
K = {(t, t², ..., t^n) : |t| ≤ 1}, a compact disc. On a proper affine subspace L some nonconstant
affine form vanishes; pulled back to t it is a nonzero polynomial, so K ∩ L is finite, and a finite set
is linearly convex in L. On the other hand no complex hyperplane through p = (0, ..., 0, 1) ∉ K
misses K: such a hyperplane pulls back to c_n t^n + ... + c_1 t - c_n with some c_j ≠ 0. If c_n = 0
it has the root t = 0; if c_n ≠ 0 the product of its n roots has modulus 1, so some root has |t| ≤ 1.
(For m ≥ n the question is trivial: the only section is K itself.)

**Question 9, partial result** (`question9_boundary`). Let D ⊂ C^n be open with all sections by
complex m-planes linearly convex, 1 < m < n. Then every *boundary* point of D lies on a complex
hyperplane that misses D (D is weakly linearly convex). Whether every exterior point does, which is
what Definition 1 asks, is not settled here. Proof: at a boundary point q reached by a ball B ⊂ D,
any complex (m-1)-plane through q that misses D is tangent to B; applying the hypothesis to the
m-planes through q that contain the normal and a given tangent vector shows that the whole complex
tangent hyperplane misses D. Such points are dense in the boundary and limits of hyperplanes that
miss an open set miss it.

## Lean statement against the source

| Lean | Source |
| --- | --- |
| `Cn n = EuclideanSpace ℂ (Fin n)` | C^n |
| `LinConvex E` | Definition 1: ∀ z ∉ E there is an affine subspace H with z ∈ H, dim H + 1 = n, H ∩ E = ∅ |
| `LinConvexIn L E` | the same inside a complex plane L: H ≤ L, dim H + 1 = dim L (`linConvexIn_top` shows that L = C^n gives `LinConvex`) |
| `PlaneConvex m E` (in `R^N`) | Definition 2 |
| `Nontriv H i X` | "H^i(X) ≠ 0" for a family of contravariant functors `TopCat ⥤ Ab` |
| `Question1 n H` | Question 1 in C^n |
| `Question2 N m k H` | the part of Question 2 about the first interval (0; k], for i > k; a consequence of Question 2 |
| `question8_fails` | `∃ K` compact, `K ∩ L` linearly convex in L for every complex plane L of dimension m, and K not linearly convex |

What Lean does **not** contain: the values of the cohomology of the sphere. Mathlib has no such
computation. `sphere_linConvex` and `sphere_planeConvex` are unconditional and give the compact set
with a homeomorphism to S^{n-1}; `question1_fails` and `question2_fails` take the two textbook facts
H^{n-1}(S^{n-1}) ≠ 0 and H^1(S^{n-1}) = 0 (n ≥ 3) as hypotheses on an arbitrary family of functors
(Čech, singular, any coefficient group for which they hold). `hypotheses_consistent` shows that these
hypotheses can be met. The results on Questions 8 and 9 have no hypotheses beyond those of the
questions.

Numerical check (not part of the proof): for one fixed z ∈ T³ and 200000 random points w of T³ the
quotient |3 - Σ conj(z_j) w_j| / |w - z|² was never below 0.5 (the real part of 3 - Σ conj(z_j) w_j
equals |w - z|²/2); for 20000 random polynomials with c_0 = -c_n, n ∈ {2,3,4,5,7}, the smallest
root never had modulus above 1.

## Prior art and searches

* Questions 3 and 4 of the source were answered by S. V. Znamenskij, *The closure and the interior of
  C-convex sets*, J. Sib. Fed. Univ. Math. Phys. 12 (2019), 475-482,
  doi:10.17516/1997-1397-2019-12-4-475-482 (its abstract states a negative answer to 3 and a positive
  one to 4). They are not claimed here.
* Zelinskii's 2012 monograph (https://www.imath.kiev.ua/~complex/sotrudniki/zelinskiy/monografia3.pdf)
  repeats Question 1 as Question 30.5 (p. 234) and as a special case of Conjecture 30.2. On Question 8
  it says (p. 229-230) that it is not known whether a set whose sections by k-planes, k ≥ 2, are
  linearly convex is linearly convex, that the answer is apparently negative, and (p. 236, Example
  30.1) that the helix in R³ is a real analogue but "аналога примера 30.1 для линейно выпуклых
  множеств автор не знает" (the author does not know an analogue of Example 30.1 for linearly convex
  sets). The disc above is such an analogue.
* Zelinskii, *Known results and open problems in hypercomplex convexity*, An. Univ. Ovidius Constanța
  22 (2014), 289-297, still lists the sphere problem (Question 1a, in C²) as open.
* The one citing work listed by OpenAlex (arXiv:1204.6287) and Klishchuk, *Weakly m-convex sets and
  the shadow problem* (Bull. Soc. Sci. Lettres Łódź 68 (2018), no. 2), which also cites the source, do
  not mention linearly convex sets or cohomology in their text and concern other problems. Searched
  OpenAlex, arXiv (authors Zelinskii, Stefanchuk; "linearly convex", "lineally convex", "lineal
  convexity" in abstracts) and the web in English and Russian for later answers; nothing was found on
  Questions 1, 2 or 8. Papers of Osipchuk (arXiv:2111.01574, arXiv:2009.13306) concern weakly m-convex
  sets and local linear convexity. Not read: the 1993 monograph, the 2001 survey of Znamenskij,
  Zelinskii-Vyhovska-Tkachuk (Ukr. Math. J. 2011, doi:10.1007/s11253-011-0522-z, of which only a
  summary was seen) and MathSciNet/zbMATH reviews. The fact about the torus is elementary and may well be known; no source
  that connects it with Question 1 was found.

## Scope: what stays open

* Question 1 for n = 2, that is Question 1a (the sphere problem in C²). Nothing here bears on it.
* Question 2 for other pairs (n, m).
* Question 9 for exterior points (see above).
* Questions 5, 6, 7, 10, 11, 12 are not addressed (some of them, such as the shadow problem in
  Question 11, have a later literature).
