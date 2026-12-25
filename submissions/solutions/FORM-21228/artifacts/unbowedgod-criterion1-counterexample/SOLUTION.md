# FORM-21228: Criterion 1 of Heidel and Zhang is false in every dimension N > 3

Claim type: **reduction** (settles, in the negative, one sentence of the second of six open problems;
"chaos" has no single definition in the source, so the answer is stated for definitions the source
lists).

## The question

J. Heidel, F. Zhang, *Some open problems in chaos theory and dynamics* ("10000 open problems"), April
7, 2010, 13 pages, catalog source OpenAlex W2341879320. The address given there
(unomaha.edu/.../heidel-docs/20.pdf) now returns 404; I used the Internet Archive capture of that
address of 5 June 2024. Section 2, "Second Open Problem", p. 5:

> Giving a universal definition of non-chaotic solutions is another way to define chaotic solutions.
> It is known that it is also very difficult. In [11](2007) we gave a conjecture on the criterion
> recognizing non-chaotic behavior:
>
> Consider the autonomous system x' = f(x), x ∈ R^N, t ∈ [0, ∞) (2.1) where ' = d/dt, f : R^N → R^N is
> continuous. [...]
>
> **Criterion 1** An N dimensional system (2.1) with no cluster points in the set of isolated fixed
> points has no bounded chaos if for any of its solutions there are N − 2 components x_{n_k}(t),
> n_k ∈ 1, ..., N and k = 1, ..., N − 2, such that for each of the N − 2 components only the following
> cases can happen: as t → ∞ or t → −∞,
> (i) It tends to a finite limit.
> (ii) It is a periodic or asymptotic to a periodic function.
> (iii) It is unbounded.
> there exists an ω, |ω| < ∞ such that,
> (iv) It is unbounded, t → ω,
> (v) It is bounded but dose not have a limit, t → ω,
> (vi) It is bounded and has a limit, t → ω, but not defined at t = ω.
>
> When N = 3 this criterion has been widely accepted. For N > 3 it still needs verification.

(Greek ω restored where the text extraction dropped it.) The section then says "This open problem is
to give a universal definition of nonchaotic solutions", which is not addressed here.

## The result

Criterion 1 is false for every N > 3. For N = n + 4 the system

    x0' = -x1,   x1' = x0,
    x2' = c τ(x0) x3 - (1 - x0² - x1²) x2,
    x3' = c τ(-x0) κ(x2) - (1 - x0² - x1²) x3,
    xj' = -xj   (j ≥ 4)

is `C^∞`. Here `τ` is the standard smooth step (`Real.smoothTransition`, 0 for x ≤ 0 and positive for
x > 0), `1/c = ∫_0^π τ(sin u) du`, and `κ(y)` is smooth with `κ(y) = 5|y| - 3 - 2y` for `|y| ≥ 1/5`.

* Its only fixed point is the origin, which is isolated. So the set of isolated fixed points is `{0}` and
  has no cluster point.
* Along every solution `x0, x1` are 2π-periodic functions and `xj = const · e^{-t}` for j ≥ 4. These
  N - 2 components fall under cases (i)-(vi) in both time directions, for every maximal solution.
* On the circle `x0² + x1² = 1` the equations for `(x2, x3)` integrate explicitly. Starting from
  `(x0, x1) = (0, -1)` the time-2π map is `(y, z) ↦ (y + z, z + κ(y + z))`, i.e.
  `y_{k+1} + y_{k-1} = 5|y_k| - 3` as long as `|y_k| ≥ 1/5`. For every bi-infinite sequence of signs
  the contraction principle (factor 2/5) gives such an orbit with `1/5 ≤ |y_k| ≤ 1` and those signs, and
  different sequences give different orbits. These orbits form a compact set of bounded solutions on which the time-2π map is conjugate to the full shift on two
  symbols.

So the system satisfies all hypotheses of Criterion 1 and has bounded chaos in the sense of items 1
("It has a horseshoe map") and 6 (Devaney: dense periodic orbits, topological transitivity, sensitive
dependence) of the source's list of definitions, pp. 4-5.

## Lean

`Criterion1.lean` (Lean 4.36.0, Mathlib; axioms only propext, Classical.choice, Quot.sound):

```lean
theorem counterexample (n : ℕ) : ∃ f : Pt (n + 4) → Pt (n + 4),
    ContDiff ℝ (⊤ : ℕ∞) f ∧ isolatedFixedPoints f = {0} ∧ NoClusterPoints f ∧
    AllSolutionsTame f ∧ HasHorseshoe f ∧ IsDevaneyChaotic f

theorem criterion1_false (N : ℕ) (hN : 3 < N) (Chaotic : (Pt N → Pt N) → Prop)
    (h : ∀ f, HasHorseshoe f → IsDevaneyChaotic f → Chaotic f) : ¬ Criterion1 N Chaotic

theorem criterion1_false_horseshoe (N : ℕ) (hN : 3 < N) : ¬ Criterion1 N HasHorseshoe
theorem criterion1_false_devaney (N : ℕ) (hN : 3 < N) : ¬ Criterion1 N IsDevaneyChaotic
```

Correspondence, definition by definition:

| Source | Lean |
| --- | --- |
| system (2.1), `f` continuous on `R^N` | `f : Pt N → Pt N`, `Continuous f` in `Criterion1` (the counterexample is `C^∞`) |
| "any of its solutions" | every `IsMaximalSol f I x`: a solution on an open interval `I` with no continuation |
| cases (i)-(iii) as `t → ∞`, (iv)-(vi) as `t → ω` | `ForwardCase I u`, all six written out; `BackwardCase` is the same for reversed time. Both ends are required, which is the stronger hypothesis |
| "there are N - 2 components such that ..." | a set `S` of `N - 2` indices, allowed to depend on the solution |
| "no cluster points in the set of isolated fixed points" | `NoClusterPoints`: no accumulation point of `isolatedFixedPoints f` |
| "bounded chaos", item 1, horseshoe | `HasHorseshoe`: a compact set `Λ`, a time `T`, all solutions from `Λ` global, unique and in one ball, and the time-`T` map `P : Λ → Λ` conjugate by a homeomorphism to the shift on `ℤ → Bool` |
| item 6, Devaney | `IsDevaneyChaotic`: the same with dense periodic points, topological transitivity, sensitive dependence for `P`, and `Λ` infinite |

`HasHorseshoe.isDevaneyChaotic` proves that the first implies the second. Non-vacuity checks:
`isMaximalSol_orbit` (maximal solutions exist), `isolatedFixedPoints_field`,
`zero_not_hasHorseshoe` and `zero_not_isDevaneyChaotic` (the system `x' = 0` has neither property).

A Runge-Kutta integration of the 4-dimensional system over one period, from six points of a random
period-80 symbol sequence, returned the predicted next point to 5-6 digits.

## Prior art and searches

* The idea is elementary: a periodically forced planar system becomes a 4-dimensional autonomous one with
  two periodic components. Chaos in forced planar systems is classical. In fact the source's
  reference [11] (Heidel and Zhang, IJBC 17 (2007) 2049-2072, preprint of May 4, 2006, Conjecture
  2.3, p. 8) remarks that "If the Duffing equation is considered as a 3D autonomous system, the
  component t of the solution must go to infinity. It is proved by Ai and Hastings (2002) that Duffing
  equation with certain forcing has chaotic solutions." It does not consider the 4-dimensional autonomous
  form, in which the solutions are bounded and the forcing components are periodic. If the Ai-Hastings
  result (which I did not read) is taken as given, that form is already a counterexample for N = 4. The contribution here is the
  observation, the version for all N > 3 with one isolated fixed point, and a complete machine-checked proof
  that does not rest on that literature.
* I found no text that says Conjecture 2.3 / Criterion 1 is false. Searched: Semantic Scholar list of 21 papers citing
  the 2007 paper (titles read; only 3D non-chaos criteria and particular systems), web searches for the
  criterion's wording, "N-2 components", "counterexample", and the 2011 book chapter "Some Open
  Problems in the Dynamics of Quadratic and Higher Degree Polynomial ODE Systems" (World Scientific;
  the text is not open and I did not read it).
* Read in full (text extraction): the 2010 paper. Read in part: pp. 4, 7-8 of the 2006 preprint.

## Scope and what stays open

* N = 3 is not touched, and neither is the request for "a universal definition of nonchaotic solutions", nor any of
  the other five problems.
* The source does not fix a definition of chaos. Items 1 and 6 of its list are proved, and by
  `criterion1_false` any property implied by them. Items such as Lyapunov exponents or
  entropy are not formalized.
* The counterexample is `C^∞` but not polynomial. The criterion is stated for continuous `f`. For polynomial
  `f` the Lean file says nothing.
