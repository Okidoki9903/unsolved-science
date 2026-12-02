# Fully decorated triangular windmills

[Submission.lean](Submission.lean) contains the complete Lean proof of `Decorated.all_even_orders`. For every even triangle count $n ≥ 2$, arrange $n/2$ triangular vanes at a common root and attach one pendant triangle to a private vertex of each vane. When $n ≡ 0$ modulo four, the edge lengths run from 1 through $3n$. When $n ≡ 2$ modulo four, the edge lengths run from 1 through $3n-1$ and also include $3n+1$. The labeling is injective, each edge length occurs once, and in the second case the vertex labels also omit $3n$.

For $n ≤ 62$, Lean checks 31 explicit witnesses. For larger orders it checks the ruler construction and its six variants. The mathematical premise `DefectThreeExistence` asks for a four-mark perfect system of difference sets with defect three for each ruler count $L ≥ 5$. The proof of that existence result is external. [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4)

## Check the file

Run this command in the directory containing the file, with Elan and Lean 4.36.0 installed.

```text
lean +leanprover/lean4:v4.36.0 -j1 Submission.lean
```

The sole import is `Std`. The final theorem's axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The [verification receipt](receipt.json) records the source hash and the clean run.
