# FORM-21246: Problem 4.1 of "On open problems of F. Qi"

Source: B. Belaidi, A. El Farissi, Z. Latreuch, *On open problems of F. Qi*, J. Inequal. Pure Appl. Math. 10(3) (2009), Art. 90, 7 pp. Text read: <https://ftp.gwdg.de/pub/misc/EMIS/journals/JIPAM/images/146_08_JIPAM/146_08.pdf> (page 7 was also read as an image, because text extraction drops α).

**Type: reduction.** Problem 4.1 does not name the class of functions, and the answer depends on it. What is settled is the unrestricted reading (any class that contains the positive polynomials). A restricted reading, if it was intended, stays open.

## The open question (Section 4, page 7, verbatim)

> **4. OPEN PROBLEM**
> **Problem 4.1.** For p ≥ 1 a real number, determine the best possible constant α ∈ ℝ such that
> (e^p / p^p) α ∫_a^b |f(x)|^p dx ≤ exp( ∫_a^b |f(x)| dx ).

The abstract says: "we give a complete answer to Problem 1 and a partial answer to Problem 2 posed by F. Qi in [2] and we propose an open problem." Problem 4.1 is that problem, and it is the only one the paper poses itself. The paper's Theorem 1.5 (the case 0 < p ≤ 1) is stated for "f a continuous function on [a, b]". Problem 4.1 does not repeat the class of f.

The paper also restates Qi's Problem 1.2 ("What is the integral analogue of the double inequality (1.5)?", page 2) and calls its own Theorem 1.5 a partial answer to it.

## Result

Let a < b and p ≥ 1.

**Problem 4.1 (`admissible_eq`, `problem_4_1`).** Let F be any class of functions that contains the polynomials positive on [a, b]. The set of α for which the inequality holds for every f in F is

* (−∞, 1] if p = 1,
* (−∞, 0] if p > 1.

So the best possible constant is 1 for p = 1 and 0 for p > 1. No positive constant works for any p > 1, even if it may depend on a, b and p, and even if only positive polynomials are tested. The class of continuous functions on [a, b] is the case `problem_4_1`.

```lean
def Ineq (a b p α : ℝ) (f : ℝ → ℝ) : Prop :=
  rexp p / p ^ p * α * (∫ x in a..b, |f x| ^ p) ≤ rexp (∫ x in a..b, |f x|)
def Admissible (F : Set (ℝ → ℝ)) (a b p : ℝ) : Set ℝ := {α | ∀ f ∈ F, Ineq a b p α f}

theorem admissible_eq {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) (F : Set (ℝ → ℝ))
    (hF : PosPoly a b ⊆ F) : Admissible F a b p = Iic (if p = 1 then 1 else 0)
theorem problem_4_1 {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) :
    IsGreatest (Admissible (Cont a b) a b p) (if p = 1 then 1 else 0)
```

**Integral analogue of (1.5) for every real exponent (`left_analogue`, `exists_pos_left_iff`, `right_analogue`).** For positive continuous f, β ∫ f^r ≤ exp ∫ f holds for all f exactly when β ≤ c(r), where c(r) = (e^r / r^r)(b−a)^(r−1) if 0 ≤ r ≤ 1 (so c(0) = 1/(b−a)) and c(r) = 0 otherwise. A positive constant exists exactly for r in [0, 1]. For no real r and no finite μ does exp ∫ f ≤ μ ∫ f^r hold for all f. The case 0 < r ≤ 1 of the left side is the paper's Theorem 1.5; the rest of this classification is direct.

**Correction to a published partial answer (`halim_senouci_not_best`).** Halim and Senouci (2019), Theorem 3.18, restrict to continuous f ≥ 0 with 0 < m ≤ f^p ≤ M and state that in ∫ f^p ≤ α (p^p/e^p) exp ∫ f the value α = (b−a)^(1−p) (M/m)^(1−1/p) "is the best constant". Lean proves that for every p > 1, a < b and 0 < m < M a strictly smaller constant works on the whole class. Their inequality is not disputed, only its sharpness. Their proof shows equality only for m = M. Example: p = 2, [0, 1], m = 1, M = 16. They state 4, and the chord bound used in the proof allows 5e^(1/5)/4 ≈ 1.527 (a numeric evaluation, not a Lean statement).

## Proof idea

For p > 1 take f_n(x) = 1/L + (n+1)(x−a)^n / L^(n+1) with L = b − a. It is a polynomial, positive on [a, b], with ∫ f_n = 2, and ∫ f_n^p ≥ L^(1−p) (n+1)^(p−1) / p, which tends to infinity. A positive α would force α (e^p/p^p) ∫ f_n^p ≤ e^2 for all n. Every α ≤ 0 works because the left side is then at most 0. For p = 1 the inequality e·t ≤ e^t gives α = 1, and the constant function 1/(b−a) shows that it is best.

For 0 < r ≤ 1, Bernoulli's inequality gives f^r ≤ c^r (1 − r + L f) with c = r/L, and integration together with 1 + t ≤ e^t finishes; the constant r/L gives sharpness. Constant functions handle r = 0, r < 0 and the right-hand inequality. For the correction, convexity bounds ∫ f^p by a chord, and compactness turns the pointwise strict inequality into a strictly smaller constant.

## Correspondence of definitions

| Source | Lean |
|---|---|
| ∫_a^b, with a < b | Mathlib interval integral `∫ x in a..b`, hypothesis `a < b` |
| \|f\|^p, real p | `|f x| ^ p`, real power; the base is nonnegative |
| e^p / p^p | `rexp p / p ^ p` |
| "α ∈ ℝ such that" (for all f) | `Admissible F a b p`, quantified over all f in F |
| "best possible constant" | `IsGreatest` of the admissible set |
| f continuous on [a, b] (Theorem 1.5) | `Cont a b = {f | ContinuousOn f (Icc a b)}` |
| f^r with r ≤ 0 (analogue of (1.5)) | `PosCont`: continuous and strictly positive on [a, b], so there is no 0^0 or 0^r |
| Class of Theorem 3.18 (2019) | `HSClass`: continuous, f ≥ 0, m ≤ f^p ≤ M on [a, b] |

Non-vacuity: `posPoly_nonempty`, `hsClass_nonempty`. Lean gives a non-integrable function the integral 0. This does not affect the continuous class, where every integral in the statement exists. For other classes the theorem is meant for functions whose two integrals are finite.

## Prior art and searches

Full text obtained (copies kept). For the three Senouci papers every theorem, remark and open problem was read; the others were searched for integral versions and for the open problems:

* B. Halim, A. Senouci, *Some generalizations involving open problems of F. Qi*, Int. J. Open Problems Compt. Math. 12(1) (2019), 9–21, <https://www.ijopcm.org/Vol/2019/1.2.pdf>. It quotes Problem 4.1, rewritten as ∫\|f\|^p ≤ α (p^p/e^p) exp ∫\|f\|, and answers it for two restricted classes: m ≤ f^p ≤ M (Theorem 3.18) and concave f (Theorem 3.22). It does not answer the unrestricted problem. Its Section 4 asks the same for p < 0.
* A. Senouci, *Further generalizations involving open problems of F. Qi*, same journal 13(1) (2020), 12–21, <https://www.ijopcm.org/Vol/2020/1.2.pdf>. Remark 1.8 says, without proof, that ∫ f^p ≤ (b−a)^(1−p) (p^p/e^p) exp ∫ f "is valid only for 0 < p ≤ 1". This reports the failure of one specific constant for p > 1. It does not determine the best constant. This is the closest earlier statement I found.
* A. Senouci, *On an open problems of F. Qi*, same journal 13(2) (2020), 35–42, <http://www.ijopcm.org/Vol/2020/2.4.pdf>: other norms on the right side; not this problem.
* F. Qi, JIPAM 8(3) (2007) Art. 78; Y. Miao, L.-M. Liu, F. Qi, JIPAM 9(2) (2008) Art. 53; T. F. Móri, JIPAM 9(3) (2008) Art. 87; H.-N. Shi, Kragujevac J. Math. 33 (2010) 101–106; F. Qi, B.-N. Guo, arXiv:2001.02175: these treat sums, and no integral version was found in them. The discrete remark that exp(Σx) ≤ μ Σ x^λ is impossible is due to Shi, and the paper repeats it as Remark 1. `right_analogue` is its integral counterpart.

Read in abstract only: B. Bendoukha, H. Bendahmane, Arch. Math. 47 (2011) 257–262 (operator version for sums, natural p).

Not obtained: the 2008 RGMIA preprint by the same three authors.

Searches: OpenAlex (works citing the paper: 0; works citing Qi 2007, the RGMIA preprint, Miao–Liu–Qi, Móri), Crossref, general web searches for the title, for Problem 4.1 and for the inequality, and the repository's submissions and open pull request titles. No earlier answer to the unrestricted Problem 4.1 was found.

## Scope and what stays open

* Claimed: Problem 4.1 in its unrestricted reading (every p ≥ 1, every a < b, every class containing the positive polynomials), and the integral analogue of (1.5) read as the same double inequality with sums replaced by integrals over [a, b].
* The answer is negative for p > 1 and the argument is short. The problem does not name a class of f. On smaller classes, such as functions bounded between fixed positive constants, positive constants do exist; that is a different question and was studied in 2019. The sharp constants of those classes are not determined here.
* Problem 1.2 is a one-line question. Only the direct reading above is answered.
