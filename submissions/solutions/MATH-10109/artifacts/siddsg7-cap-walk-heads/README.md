# Companion exclusions for the 33-step ternary cap-set construction

The extended construction gives `Λ > 2.22964960601069160972851`, where `Λ` is the asymptotic growth constant of progression-free subsets of the ternary vector spaces. With the same weights, the radius-derived cutoff of Linge's original 33-step construction is below `2.22964960591276843043192`. Their certified gap is at least `9.792317929659 × 10⁻¹¹`. Both bounds use directed rounding before the matrix products. Thus the change exceeds the uncertainty from rounding the published number or the transfer matrices.

The new component applies Lu's companion test to Linge's 27-row gadget at commit `9e6632a`. It uses the same 33 steps, dimension 1180 per level, filling prices, and c3 seed `2.2296496050`. Linge's original construction uses score windows without this extension. The prior claimed lower bound in the linked seed certificate is `2.2296496059`. [Lu, Sections 2–5 and Appendix A](https://arxiv.org/abs/2611.30110v1) · [Linge, pinned c1–c3 package](https://github.com/Jacklinge12/capset-capacity-bound/tree/9e6632aea4ba76622e99885651350e9079aebe4c) · [Published comparison table](https://teorth.github.io/optimizationproblems/constants/4a.html).

## Why the added walks still synchronize

For a fixed 33-step closed path, its first two rows determine head type (h). The remaining 31 rows have suffix score (g). Write (l_h,u_h) for the published windows. In any compatible triple of distinct paths, the three paths have one conserved mixed port state by Lu's Lemma 3.1, so their suffix scores sum to 124 in state 1 or 62 in state 2.

In state 1 at least one path must exceed its upper window since every compatible head triple has (u_h+u_j+u_k<124). Keep an above-window path only when its head is in the chosen state-1 set and its partners cannot both be within their upper bounds. The first constraint admits at most one of any compatible triple into this extension, including triples with repeated head types. The other two paths in a would-be compatible triple must therefore have scores (ale u_j), (124-g-ale u_k). For each ordered pairing of the first two raw rows, the program independently enumerates these forbidden first-partner scores, with the ports fixing which suffix entries can contribute. It then composes the Boolean score supports arising from the actual focal suffix rows. An empty intersection rules out the purported partners. In state 2 the argument uses the lower window and replaces 124 by 62. Admission by the lower extension cannot break the upper-window conditions used in state 1, and admission by the upper extension cannot break the lower-window conditions used in state 2.

The admissible extensions are disjoint from each other and from the original window rule. The nine selected head types per side pass all 17 and 20 head-triple multiplicity checks, respectively. To validate the score composition independently, the verifier also tracks both partners' actual ports without bitset composition for every port-matched focal suffix of length up to three. The projected scores agree for all 9,996 checks.

## Counting and certificate scope

The counts for each extension are added to the original nonnegative two-by-two matrix. The code rounds down for the main weighted matrix and up for both tilted matrices, using scale (10^{28}) in every row bucket. It recomputes the original matrix with upward rounding to bound that construction's cutoff from above. For any nonnegative two-by-two matrix with entries (a,b,c,d), a proposed upper bound (s) is strictly above its larger eigenvalue if (s>max(a,d)) and ((s-a)(s-d)>bc). Integer bisection on this predicate brackets the main eigenvalue and verifies that the two tilted eigenvalues are smaller. Integer powers turn these brackets into the displayed bounds on (Lambda).

The contribution uses Lu's alphabet and filling theorem and the checked seed bound from Linge. The contribution's code checks the four rational price inequalities explicitly. I also replayed Lu's Appendix A, Linge's independent c1–c3 checker, and its alphabet geometry checker. The displayed increase pertains to the asymptotic lower bound and leaves the maximum in dimension eight open.

## Replay

Download the pinned Linge package and unpack it into a directory. The verifier checks SHA-256 of the two upstream files it uses. Python 3.10 or newer suffices with the standard library.

```sh
curl -fL https://codeload.github.com/Jacklinge12/capset-capacity-bound/tar.gz/9e6632aea4ba76622e99885651350e9079aebe4c -o linge.tar.gz
mkdir -p linge
tar -xzf linge.tar.gz -C linge --strip-components=1
python3 -B linge/checker_L1_indep/gcheck_indep.py linge/certs
python3 -B verify.py linge > replay.json
cmp replay.json results.json
```
