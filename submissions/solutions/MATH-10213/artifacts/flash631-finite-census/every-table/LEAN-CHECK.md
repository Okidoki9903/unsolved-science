# Lean proof receipt

[EveryTable.lean](EveryTable.lean) uses Lean 4.36.0 and imports `Std` only. It contains 21 public theorems and four private helper theorems.

## What Lean checks

- Original, reflected, and reoriented rows realize the same three literal edge lengths. The indexed lengths cover the ordinary or hooked spectrum exactly once. A valid hooked placement omits vertex mark \(3n\).
- A reflected row has two distinct low marks in \([1,n]\) and a high mark above \(n\). Two distinct marks determine an allowed candidate. At a fixed low mark a donor allows at most one owner for each of its two endpoint orientations.
- Reorienting a vane keeps zero and its right high. It frees its left high and creates the row gap as a low. The allowed-candidate test rules out that gap as a mark of the attached triangle. When moved rows use only left endpoints as highs, the set of visible right highs recovers the set of retained rows.
- A finite family with at least \(d\) times as many edges as marks has a nonempty subfamily of minimum degree at least \(d\), provided it starts with an edge and all incident marks are listed. A separate finite-menu lemma bounds the loss from overlapping exclusions by the sum of their individual counts.
- The arithmetic includes the cut and late-window bounds from their sum estimates, the \(86K\) windmill inequalities, and the degree and choice bounds for the forest argument from its candidate count.

The written proofs supply the cut and window sum estimates, the candidate count from the table, the construction of the entire prescribed graph, and the final enumeration of label sets. The checked edge inventory concerns indexed row lengths. The written construction validates vertex incidences and freshness.

## Local replay

From the directory that contains `EveryTable.lean`, run the following commands. Run the last command from the same directory inside the repository checkout.

```powershell
. C:\myenv\Scripts\Activate.ps1
lean +leanprover/lean4:v4.36.0 -j 1 EveryTable.lean
python -I -B ../../../../../../tools/lean_check.py --require-compile --require-kernel-recheck --json EveryTable.lean
```

Both commands passed. The checker compiled the source, replayed the inert export independently with `leanchecker`, and audited 267 declarations against its allowlist of `propext`, `Classical.choice`, and `Quot.sound`. This run used the Windows host.

SHA-256 of `EveryTable.lean` was `3b43c0bfed53a1e89a5a64d69450cbc70e5952b413a0147fd773534c4a07fc29`.
