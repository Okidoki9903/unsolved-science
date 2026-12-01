# FORM-21230: the question is settled by its own source

**Type: spec audit with a Lean witness. Nothing here is claimed as a new solution.**

## Source and what it says

古媛 (Gu Yuan), 关于孤立数的一个公开问题 / *An open problem on anti-sociable numbers*, 数学杂志 (Journal of Mathematics, PRC) 30 (2010), no. 5, 948-950. Abstract, from the open record at https://opaj.napstic.cn/periodicalArticle/0120101200826344:

> 本文研究了孤立数的一个公开问题.利用初等数论方法,证明了对任意正整数k,存在无穷多个无平方因子的孤立数a,使a的不同素因数的个数等于k.

In English: "We study an open problem on anti-sociable numbers. By elementary number theory we prove that for every positive integer k there are infinitely many squarefree anti-sociable numbers a whose number of distinct prime factors equals k."

So the paper states that it answers the open problem named in its title. The catalog lists the entry as open and quotes no question. Only the abstract was read: the catalog's link (CNKI) answered with a captcha, so the full text was not consulted, and whether the paper ends with further questions is not known to us.

## Definition

From the abstract of 管训贵, 关于奇素数方幂中的孤立数, 四川理工学院学报 2010(5), listed at the same site: a is anti-sociable (孤立数) if no positive integer b satisfies σ(a) = σ(b) = a + b. Lean:

```lean
def AntiSociable (a : ℕ) : Prop :=
  0 < a ∧ ¬ ∃ b : ℕ, 0 < b ∧ σ 1 a = a + b ∧ σ 1 b = a + b
```

`not_antiSociable_220` checks that 220, of the amicable pair (220, 284), is excluded.

## Lean witness

```lean
theorem antiSociable_of_lt {a : ℕ} (ha : 0 < a)
    (h : ((σ 1 a - a : ℕ) : ℝ) * Real.log (σ 1 a - a : ℕ) < a) : AntiSociable a

theorem infinite_squarefree_antiSociable (k : ℕ) (hk : 0 < k) :
    {a : ℕ | Squarefree a ∧ ω a = k ∧ AntiSociable a}.Infinite
```

The second theorem is the statement of the abstract. The proof was found independently of the paper (its proof was not read) and goes through the first theorem: if σ(a) = σ(b) = a + b then b = s is the sum of the proper divisors of a, and σ(b) ≤ b·H_b ≤ b(1 + log b) gives a ≤ s log s. A product of k primes in (M, 2^k M] (Bertrand) has s ≤ 2ka/M and log s ≤ k(k + log_2 M), so s log s < a once M is large against k.

## Prior art

The theorem is Gu's (2010). Later papers on the same notion treat prime powers: an open record of 姜莲霞, 素数的九次方幂都是孤立数, 江西科学 2024(3), says that whether odd powers of primes are anti-sociable is solved only in part (proving p^9), and the preprint https://doi.org/10.31219/osf.io/kxc87_v1 (2025) states a proof for p^k with k ≤ 32. Those questions are not part of this entry.

## Searches (2026-11-30)

OpenAlex title search, CNKI record (captcha, not pursued), the open platform opaj.napstic.cn by keyword 孤立数, web searches in English and Chinese for the title and for "anti-sociable numbers", arXiv API `all:"anti-sociable"` (no hit).
