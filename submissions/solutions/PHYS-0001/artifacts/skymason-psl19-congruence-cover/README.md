# A 64,980-qubit PSL(2,19) cover with distance at least 20

This finite reduction reuses the marked checks from [PR #3991](https://github.com/Okidoki9903/unsolved-science/pull/3991) and the support catalog credited in [PR #2114](https://github.com/Okidoki9903/unsolved-science/pull/2114), but changes their group labels. It is not a claim of an optimal construction, distance scaling, hardware performance, or a noise threshold.

The paired overlap pattern has 96 incidences, a 34-edge tree gauge and 60 marked commutation relations. Tietze substitutions reduce its 62-generator presentation to four generators and two relators. The archived label assignment satisfies all 60 original relations and generates the full projective special linear group of order 3,420. The right-regular cover has 64,980 qubits, 27,360 weight-six checks per sector, zero odd X/Z overlaps, exact GF(2) ranks 27,360 in each sector, and 10,260 logical qubits (rate 3/19).

The complete single-site branching search excludes nonstabilizer supports through weight 19 in both sectors. The independent backward-ordered odd-subset branching excludes them through weight 18 in both sectors. Each can translate the first occupied group coordinate in its extremal occupied qubit block to the chosen representative, because the left regular action preserves all checks and stabilizers. In one search an odd row requires selecting at least one untried coordinate, with earlier sibling choices forbidden. The other considers every odd assignment on a selected row and marks the whole row decided. If a proper subset closes to a stabilizer, removing it would make a smaller logical support, so it is safe to skip that branch while excluding the least-weight logical. The bounds are one-sided: exact distance is not claimed.

The eight-layer one-flag schedule from [PR #4144](https://github.com/Okidoki9903/unsolved-science/pull/4144) was transferred without changing the row labels. Its 54,720 gates per entangling layer share no wires; all 205,200 interacting X/Z check pairs have even order parity. This validates the ideal schedule, not a noisy decoder.

## The prime-power tower and its first-level checks

At the four generator matrices modulo 19, the two signed relators give six local equations (three coordinates per SL(2) constraint) in twelve tangent coordinates. The left-over determinant coordinate is forced by determinant one. The finite-difference Jacobian is full row rank six modulo 19, so after lifting each matrix to determinant one, every signed-relator defect can be removed one modulus digit at a time. The derivative depends only on the reduction modulo 19, so the induction extends indefinitely. The archived replay verifies the explicit lifts through exponent seven and all 60 original incidence relations at each level. Only matrices and words are computed at the high levels, not gigantic check matrices.

The projective image mod 19 is surjective. The closed SL(2) lift image surjects mod 19, since an index-two subgroup of SL(2,F19) would contradict perfectness. Serre's lifting lemma (Abelian l-Adic Representations and Elliptic Curves, IV.3.4, Lemma 3) then gives the full 19-adic group, and the projective finite levels give connected regular covers. The constant rate lower bound follows from check counting. The preceding dense or sparse matrix rank and distance checks are for the first level; the section below audits the second level without a full matrix.

## Replay

Run python replay_large.py for the exact sparse GF(2), calendar and prime-power checks, plus the receipts. Run python replay_large.py --rerun-distance to compile the two supplied C++20 search implementations and reproduce all four exclusions. The searches are adapted from the MIT-licensed prior project proof, with the odd-subset implementation tracking only nonempty syndrome words; search semantics are unchanged. Tested on Linux using a C++20 compiler and pinned NumPy for the independent exact modular-rank check. Install the pinned requirements before replay. No dense verifier payload is needed for the proof package; the public dense checker is not claimed to have run on this 64,980-qubit instance.

## Level two: 445,697,820 physical qubits, distance at least 21

The explicitly lifted projective group modulo 361 has 23,457,780 elements. This regular cover has 445,697,820 physical qubits, weight-six checks, and at least 70,373,340 logical qubits by counting rows (rate at least 3/19). The exact level-two ranks were not computed. The saved lift from the original submission fixes the label choice before the search.

The complete single-site search now excludes nontrivial logical supports through weight 20 in both CSS sectors. The reverse-root, odd-subset search independently excludes them through weight 17. A minimum-weight logical contains no nonempty proper zero-syndrome subset: either that subset would be a smaller logical, or subtracting its stabilizer would give a smaller logical. A search can therefore stop at its first zero-syndrome support and prove it is a stabilizer, instead of computing the full row space. This proof succeeds only when a concrete XOR of opposite-sector check rows reproduces the support. Every accepted leaf certificate is included in the receipts and verified again using independently implemented Python modular matrix arithmetic. No unknown leaf is treated as trivial.

Completeness uses left-translation invariance, not an assumed distance relation between quotients. Translate an occupied group coordinate of the least occupied qubit type to the identity; the independent search uses the greatest type. Every allowable branch that first repairs a currently odd check is covered. The check-incidence rule for an edge label e is (check r, coordinate g) to (qubit b, coordinate g e). On-demand sparse neighborhoods are interned as visited. No full group list, binary matrix, or logical basis is allocated. The Python incidence verifier reconstructs the 96 labels from the original presentation and the archived sign-fixed lift, including all 60 paired commutation relations.

The existing eight-layer one-flag calendar passes an independent relative-coordinate audit. In the regular action, qubit-time uniqueness is checked by type, and each overlapping X/Z row pair is covered by its 60 relative-coordinate orbits; each orbit has exactly 23,457,780 translates. The 1,407,466,800 pair instances and 375,324,480 entangling gates per layer are exact counts, not a circuit-noise simulation.

The bound is finite and one-sided. It does not show that distance grows like the square root of code size, or estimate or optimize a circuit-level noise threshold.

Replay: run `python level2-verify-incidences.py`, `python level2-symbolic-calendar.py`, and `python replay_level2.py` for the independent label, timing and certificate checks. Add `--rerun` to the last command to compile the exhaustive C++20 traversals and match every archived receipt. Adjust `--workers` for available CPU cores.

## Exact rank and intermediate cover supplement

The [rank reduction and 19-fold intermediate cover](middle-proof.md) provide exact ranks for the 445,697,820-qubit regular second level. Its logical count is exactly 70,373,340. The middle 1,234,620-qubit code has exactly 194,940 logical qubits, and the same weight-six checks and exact 3/19 rate. The intermediate exhaustive search rules out both logical sectors through weight 18; the independent opposite-root search excludes through 16. The parity-preserving map to the first level excludes odd weight 19, so the intermediate distance is at least 20. The first-level distance lower bound separately improves to 21 by extending its prior exact rowspace search. Exact distances and a noise threshold are not claimed. The regular tower has the asymptotic obstruction below.

Run `python replay_middle.py` for the rank and certificate checks. Add `--rerun` to repeat the exhaustive coset searches, or `--rerun-base20` to rerun the first-level cutoff. These use the same verified mod-361 incidences as the original second-level submission.

## Proven scaling obstruction for the regular tower

An explicit odd closed walk in the degree-two Z-check graph gives a weight-39 logical at level one. Lifting this walk to level r and repeating it 19^(r−1) times closes it with odd parity. The [proof](odd-tower-proof.md) gives d_r ≤ 39·19^(r−1) = O(n_r^(1/3)), ruling out square-root distance growth for this regular tower. Verified upper bounds at the first level, intermediate coset cover and second regular level are 39, 39 and 741, respectively. The finite code rank and distance lower bounds still apply. This obstruction is not a claim about other marked templates or quotient families.

Run `python verify_odd_tower.py` to reconstruct the explicit witness from the same verified incidences, check the full syndromes at the first two levels and the intermediate size, and reproduce the archived voltage powers through modulus 19^7.

A type-dependent two-sheet lift can remove visible odd cycles, but cannot remove their logical effect: a corrected sheet-parity functional detects the transferred support. See the [two-sheet obstruction](odd-tower-proof.md#why-an-additional-two-sheet-incidence-lift-does-not-fix-it).


## Completed intermediate cutoff and broader auxiliary obstruction

The exact intermediate search now excludes weight 20 as well as smaller weights, giving distance at least 21 with the verified weight-39 upper witness. It completed all 760 sector/orbit/root cases. The two sectors visited 20,405,257,214 and 13,442,391,742 nodes; an independent arithmetic checker rechecked 843,548 explicit stabilizer-XOR certificates. The compact per-case receipts record SHA-256 hashes of the regenerated certificate logs rather than including the full traces. Run `python middle20-replay.py` to check the summary and coverage, or add `--rerun` to regenerate and independently verify the exhaustive traces.

The [auxiliary-cover proof](auxiliary-cover-proof.md) rules out a wider class of type-dependent sheet lifts: finite 2-group actions, and more generally groups with a normal odd-order subgroup and 2-group quotient, including cyclic and finite abelian actions. In the applicable range of sheet counts the transferred support still grows too slowly. One explicit primitive cyclic character leaves the walk voltage exactly zero as an integer, so the same distance upper bound holds along that direction even with growing sheet count. This argument does not cover arbitrary sheet groups or coordinate-dependent shifts. Run `python verify_sheet_obstruction.py` for independent exact finite checks.
