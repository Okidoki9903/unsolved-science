# Five Selfridge–Conway cuts can leave three final ownership boundaries

Take A's density to be 1 on [0, 1]. Give B densities 9/10, 3/2, and 3/5 on the intervals separated by 1/3 and 2/3. Give C densities 3/2, 1, 1/2, 3/2, 3/4, and 3/5 on the cells with endpoints (0, 1/3, 8/15, 3/5, 28/45, 2/3, 1). A cuts at 1/3 and 2/3. B values the three pieces at (3/10, 1/2, 1/5) and trims the middle piece at 8/15 so its retained part ties the left piece. C values the three offered pieces at (1/2, 1/5, 1/5) and takes the left one. B takes the trimmed middle piece, and A takes the right piece. C divides the trimming at 3/5 and 28/45 into three pieces worth 1/30 each to C. B picks [8/15, 3/5], worth 1/10 to B. A picks [28/45, 2/3], of length 2/45. C takes [3/5, 28/45]. After merging adjacent intervals with the same owner, the owners from left to right are C, B, C, A, with boundaries at 1/3, 3/5, and 28/45. The utility matrix in A, B, C order for both evaluators and bundles is ((17/45, 12/45, 16/45), (4/15, 2/5, 1/3), (7/30, 7/30, 8/15)). Each diagonal entry strictly exceeds both other entries in its row. The rational-arithmetic simulation reconstructs the five cuts and verifies the three final boundaries and all six strict envy comparisons.

## Acceptance rule

For full-allocation cake-cutting with nonatomic additive valuations, record procedure cuts as distinct interior points used to subdivide the cake. Record final ownership boundaries after merging adjacent intervals with the same owner, and count the resulting connected components per agent. State the convention alongside each bound. Selfridge–Conway uses at most five procedure cuts and gives each agent at most two connected components. A three- or four-cut guarantee requires a finite protocol meeting the stated bound on every admissible input.

Run `python3 check.py` to reproduce the numerical example.

[1 2 Segal-Halevi, Erel; Hassidim, Avinatan; Aumann, Yonatan (2016-11-19). "Waste Makes Haste". ACM Transactions on ](https://arxiv.org/abs/1511.02599)
