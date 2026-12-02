# First and last cut answers can each defeat lower-median Even–Paz on mixed valuations

The cake is [0,8] with eight unit cells and constant density on each cell. B, C and D have density 1 everywhere. A has densities (4, −4, 1, 1, 1, 1, 1, 1) on the first profile and (1, 1, 1, 1, 1, 1, −4, 4) on the mirror. A's total is 6 in both cases. At each split, agents mark the requested fraction of their value of the current interval. Sort by mark, breaking ties alphabetically, cut at the lower median, and assign the corresponding groups to the two sides. Every split here requests half the current interval value.

On the first profile, A's whole-cake half marks are 3/4, 5/4 and 5. Either of the first two sends A left at the cut x = 4. On [0,4], A's half marks are 1/4, 7/4 and 3, and B marks 2. A receives value 1 at either of the first two marks and value 2 at the third. The whole-cake mark 5 sends A right, where A receives [4,6], also worth 2. The first-answer rule therefore produces shares (1/6, 15/32, 1/4, 1/4) in agent order A, B, C, D. The last-answer rule produces (1/3, 1/4, 1/4, 1/4).

On the mirror, A's whole-cake half marks are 3, 27/4 and 29/4. The mark 3 sends A left, where A receives [0,2], worth 2. Either later mark sends A right at x = 4. On [4,8], A's half marks are 5, 25/4 and 31/4, and D marks 6. The mark 5 gives A [4,5], worth 1. Either later mark gives A [6,8], worth zero. The first-answer rule produces shares (1/3, 1/4, 1/4, 1/4). The last-answer rule produces (0, 1/4, 1/4, 1/4).

For the nonnegative control, A has densities (4, 0, 1, 1, 1, 1, 1, 1). Both rules produce (3/10, 13/32, 1/4, 1/4). A proportional full partition of the first mixed profile assigns [0,1], [1,3], [3,5] and [5,8] to A, B, C and D, respectively. A proportional full partition of the mirror assigns [7,8], [0,2], [2,4] and [4,7] in the same agent order. In each partition A obtains value 4, and the uniform agents receive lengths 2, 2 and 3. All valuations are constructed.

## Acceptance rule

Record the uniform-sign statement as background. State the mixed-sign target as a full partition of an interval into one connected piece X_i per agent, with additive, integrable signed densities and V_i(X_i) ≥ V_i(cake)/n for every agent. Use the inequality directly, including when whole-cake value is zero or negative. Specify the evaluation and cut operations and the allowed selection among multiple cut answers before asking whether O(n log n) queries suffice. Use a moving-knife bound as a comparison only after stating how its operations are counted in the chosen model. Include the two profiles as regression fixtures for the lower-median recursion under first- and last-answer conventions.

Run `python3 check.py` to reproduce the numerical example.

[1 2 Segal-Halevi, Erel (2018). "Fairly Dividing a Cake After Some Parts Were Burnt in the Oven" . Proceedings of th](https://arxiv.org/abs/1704.00726)
