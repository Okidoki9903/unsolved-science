# Multicenter phi symmetry and direct metal–metal coupling

Carbon K-edge spectra combined with electronic-structure calculations provide experimental evidence for metal–ligand \(\phi\)-type orbital mixing in thorocene. The separate claim of a direct metal–metal \(\phi\) interaction requires a diagnostic that resolves that pair. For the calculated uranium hydride \(\mathrm{U_2H_8}\), a model with **zero direct metal–metal hopping** can have the same occupied \(\phi\)-symmetry orbital, density, metal weight and same-symmetry splitting as models with either sign of direct hopping. The construction isolates what those orbital diagnostics can identify. [Thorocene carbon K-edge measurements](https://doi.org/10.1039/C3SC52030G) · [Xu et al., hydride calculations](https://doi.org/10.1021/jacsau.6c00314)

## What the published quantities measure

Xu et al. report 68.9% uranium 5f weight in the doubly occupied \(1b_{2u}\) orbital, a \(\phi\)-channel effective bond order of 0.76 from their multireference calculation, and a two-center AdNDP occupation of about 1.37 electrons. They also assign 32.5% of the −1,065.8 kcal/mol orbital interaction to a dominant \(\phi\) term. With half-unit rounding in the last stated decimal of both inputs, the latter term has magnitude between 345.835875 and 346.934175 kcal/mol. The energy decomposition in that calculation uses \(\mathrm{U_2}\) and \(\mathrm{H_8}\) as fragments. The energy interval thus concerns coupling between those two fragments. It cannot be read as the direct uranium–uranium \(\phi\)-hopping energy. The bond order, AdNDP occupation, and energy term are three different quantities. [Reported calculations and fragmentation](https://pmc.ncbi.nlm.nih.gov/articles/PMC13507998/)

## An eight-site identification counterexample

Use orthonormal axial metal orbitals \(A,B\) and one orbital on each of the six equatorial ligand sites. Choose axial phases so that the metal combination \(M_+=(A+B)/\sqrt2\) has the reflection symmetry of the alternating ligand combination \(L\). A 60° rotation sends both \(M_+\) and \(L\) to their negatives. Reflection through the ligand plane preserves these combinations and sends \(M_-=(A-B)/\sqrt2\) to its negative. This is a valid scalar \(\phi\)-symmetry sector for a sixfold ring and allows a metal–ligand interaction while keeping the odd axial combination decoupled.

Use the even-sector gap as the energy unit, put the occupied energy at zero, and let \(w\) be the desired metal weight. In the two-dimensional basis \(M_+,L\), choose the block

\[
\begin{pmatrix}
1-w & -\sqrt{w(1-w)}\\
-\sqrt{w(1-w)} & w
\end{pmatrix}.
\]

Its eigenvalues are 0 and 1. The occupied eigenvector has components \(\sqrt w,\sqrt{1-w}\). Realize the metal block in the localized basis \(A,B\) as

\[
\begin{pmatrix}
1-w+t & -t\\
-t & 1-w+t
\end{pmatrix}.
\]

The even metal energy and coupling to \(L\) are fixed for every \(t\). The odd metal level is \(1-w+2t\), and the other five ligand combinations can all remain at \(w\). Whenever \(t>-(1-w)/2\), the same orbital is the unique lowest orbital and can hold two electrons. In particular, the metal off-diagonal density matrix entry remains \(w\) and the projected metal population remains \(2w\). The direct two-electron hopping contribution is \(-2tw\), which can have either sign or vanish. The fixed symmetry-sector orbital lowering from mixing the ligand and metal combinations is \(\min(w,1-w)\) in this model. This last quantity is a model control and makes no numerical claim about the reported energy decomposition.

| Control at the reported uranium weight \(w=0.689\) | Direct hopping parameter \(t\), normalized | Odd metal level | Direct two-electron energy | Occupied metal off-diagonal density |
| --- | ---: | ---: | ---: | ---: |
| Direct term raises energy | −0.07775 | 0.15550 | +0.1071395 | 0.689 |
| No direct hopping | 0 | 0.31100 | 0 | 0.689 |
| Direct term lowers energy | +0.25000 | 0.81100 | −0.34450 | 0.689 |

This is a family of distinct Hamiltonians in a fixed localized convention. The on-site metal energy and odd metal level vary across the examples. Resolving the relevant odd metal level and the even metal diagonal in this specific model would identify \(t\). The reported population numbers alone do not do so. The replay checks the spectra, symmetry, and occupied density with rational arithmetic for the reported weights of six hypothetical geometries, without treating all six geometries as preferred ground states.

A spin projection ambiguity also matters for a proposed relativistic test. Under a sixfold rotation, allowed axial projections are classified modulo six. Even with orbital channels restricted to \(-3\le m\le3\), the double-group sector \(2\Omega\equiv5\pmod{12}\) contains \((m,2s_z)=(-3,-1),(2,1),(3,-1)\). Thus that symmetry label alone does not separate \(|m|=2\) and \(|m|=3\). A test for direct coupling can specify localized metal projectors, resolve the orbital components within each spinor sector, and report the direct block separately from the ligand contribution in the same basis.

The reported hydride calculations support a predicted multicenter \(\phi\)-type interaction. The countermodels concern direct-pair identifiability from selected orbital summaries and preserve the distinction from experimentally observed metal–ligand mixing. They do not estimate the hopping in the actual molecule.

Run `python3 verify.py` with the Python standard library. The script verifies all 18 normalized models, the rotation alias, and the arithmetic interval for the reported interfragment interaction term.
