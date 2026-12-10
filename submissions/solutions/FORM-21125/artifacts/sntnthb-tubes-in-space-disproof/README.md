# FORM-21125: Disproof of O'Rourke's 2D "Tubes in Space" Conjecture (CCCG 2017 / CCCG 2018)

Standalone, `Init`-only Lean 4 (`v4.36.0`) formalization and independent Python verification resolving the 2D conjecture and 3D $n \in \{1, 2\}$ observations from Joseph O'Rourke's **"Tubes in Space"** in *Open Problems from CCCG 2017* (Proceedings of the 30th Annual Canadian Conference on Computational Geometry, CCCG 2018, pp. 149–151; problem on p. 150).

## Main Results Formalized in `TubesInSpace.lean`

All theorems are proved over Cauchy real numbers (`Real`, constructed from scratch in `Init`-only Lean 4 with `Real.sqrt` and zero external imports):

1. **`TubesInSpace.disproof_orourke_2d_strict_n4`** — **Disproof of the 2D Equi-Angular Conjecture (`n = 4`, strict inside-disk chord model)**:
   - The four lines $y = -3/5$, $y = 0$, $y = 3/5$, $x = 0$ intersect the unit disk $D = \{x^2 + y^2 \le 1\}$ in chords with rational endpoints on $S^1$ and intersections $(0, -3/5), (0, 0), (0, 3/5)$ strictly inside $D$.
   - Every pair of points in $D$ is connected by a strict inside-disk tube path of length at most $7/10 = 0.70$.
   - Meanwhile, for 4 equi-angular lines through the center, the antipodal pair $(\pm\cos(\pi/8), \pm\sin(\pi/8)) \in S^1$ has every (even unrestricted) tube path of length at least $2\sin(\pi/8) = \sqrt{2 - \sqrt{2}} \approx 0.76537 > 7/10$.
2. **`TubesInSpace.disproof_orourke_2d_unrestricted_n2`** — **Disproof of the 2D Equi-Angular Conjecture (`n = 2`, literal infinite-line model)**:
   - Under the literal problem wording (infinite lines intersecting $D$, zero distance between any two points on the same line), already $n = 2$ lines $y = \frac{1}{2} + \frac{1}{100}x$ and $y = -\frac{1}{2} - \frac{1}{100}x$ (intersecting at $(-50, 0)$) achieve tube-diameter at most $51/50 = 1.02 < \sqrt{2} \approx 1.41421$.
3. **`TubesInSpace.tubes_3d_n2_diameter_ge_2`** & **`TubesInSpace.tubes_3d_n1_diameter_ge_2`** — **Proof of the 3D `n = 1, 2` uselessness observations**:
   - For any 1 or 2 lines in $\mathbb{R}^3$, there exists an antipodal pair $\pm u \in S^2$ orthogonal to the line directions such that every tube path from $u$ to $-u$ has length at least $2$.
4. **`TubesInSpace.tubes_3d_axes_diameter_le`** — **3D `n = 3` coordinate axes upper bound**:
   - With the three coordinate axes in $\mathbb{R}^3$, every pair of points in the unit ball $B^3$ has a strict inside-ball tube path of length at most $2\sqrt{2/3} \approx 1.63299$.

## Verification

### Lean 4 (`v4.36.0`, zero external imports)

```powershell
elan run leanprover/lean4:v4.36.0 lean TubesInSpace.lean
```

Expected axiom output:
```text
'TubesInSpace.disproof_orourke_2d_strict_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TubesInSpace.disproof_orourke_2d_unrestricted_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TubesInSpace.tubes_3d_n2_diameter_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TubesInSpace.tubes_3d_n1_diameter_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TubesInSpace.tubes_3d_axes_diameter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (stdlib-only)

```bash
python verify_all.py
```

See [REPORT.md](REPORT.md) for the complete problem catalogue from CCCG 2017, literature audit through December 2026, proofs, and remaining open subproblems.
