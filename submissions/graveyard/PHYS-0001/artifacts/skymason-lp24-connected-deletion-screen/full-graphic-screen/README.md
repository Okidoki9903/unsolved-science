# The column-two obstruction does not require a connected color deletion

This follow-up removes the connected-color-deletion hypothesis from the parent result for **all** monomial 2-by-4 lifts with commuting left/right permutation terms, including nonabelian regular actions and disconnected constituent graphs. It does not exclude different native weight-six architectures. At n = 20N physical qubits, both logical distances satisfy

    d_X, d_Z <= 2 + 2 log_2(8N).

The 20% minimum design rate therefore does not extend to the requested square-root distance family. The finite published [[1100,226,8]] example is consistent with the bound and remains a valid finite benchmark.

## Proof

Each factor is a binary incidence matrix of a bipartite graph with 2N vertices and 4N edges. Let c_A and c_B be their component counts, including isolated vertices (none in these regular constituent graphs). Their ranks are 2N-c_A and 2N-c_B. The CSS code has 16N variable-variable qubits (VV) and 4N check-check qubits (CC), with 8N X rows and 8N Z rows. Thus k >= 4N regardless of dependencies.

For a Z witness, restrict to VV qubits. The X matrix on VV qubits is four separate copies of the A incidence matrix, so its restricted kernel has dimension 8N+4c_A. Projecting the Z stabilizer space onto CC qubits gives two copies of A transposed, with rank 4N-2c_A. Therefore the subspace of Z stabilizers supported on VV has dimension rank(H_Z)-(4N-2c_A). Take pivot coordinates for this subspace and require zero on those coordinates. Its projection onto the pivots is bijective, so this removes exactly its dimension from the restricted kernel and leaves no nonzero stabilizer. The residual kernel is the cycle space of the four A graphs with selected edges removed, with dimension

    r_Z = 12N + 2c_A - rank(H_Z) >= 4N + 2c_A.

Every nonzero cycle is a Z logical. Loops or parallel edges are immediate short witnesses. Otherwise peel degree-one and isolated vertices; connect any remaining components by bridges, which change no cycles. The resulting connected graph has v <= 8N vertices and average degree 2+2(r_Z-1)/v >= 3. The [irregular Moore bound](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf) gives girth at most 2+2 log_2(8N). Swap A and B for the X witness. This proof uses the [graphic-core screen](https://github.com/Okidoki9903/unsolved-science/pull/4317) with the specific CC projection ranks; no color deletion, simple group, or minimum original girth is needed.

The same argument applies more broadly to fixed monomial graph protographs with a_A rows and b_A columns in A, and a_B rows and b_B columns in B, all columns incident to two *distinct* check vertices. If b_A > a_A and b_B > a_B, the VV residual dimension in either sector is at least (b_A-a_A)(b_B-a_B)N. In the Z sector this follows from the lower bound b_A b_B N - b_A rank(A) - b_A a_B N + a_B rank(A); exchange the factors for X. The graph sizes are O(N) and the residual dimensions are linear, giving logarithmic distance by the same argument. This extension presupposes the standard lifted-product construction with each factor entry a zero or a permutation and commuting opposite terms.

## Controls

Run `python reproduce.py` and compare stdout to `receipt.json`. The controls cover the [finite benchmark's upstream record](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/PHYS-0001/phase-shift-lab-nonabelian-lp-1100-226-8.json) and eight new label pairs. It reconstructs the checks, verifies commutation, weight and rank, and checks each residual cycle by independent binary elimination in the reverse pivot direction. The benchmark independently reproduces k=226 and finds weight-eight witnesses in both sectors; its matching lower bounds belong to the upstream study. All eight other pairs have both constituent graphs connected, but deleting any color disconnects either factor, so the original sufficient test does not apply. The five dihedral-product controls have weight-four witnesses in both sectors, and the three abelian cube controls give weight six. Every case reaches at least 20% rate. These witnesses are upper bounds on ideal code distance, not circuit-level threshold results.

## Extension: one graph factor is enough if it stays connected

In the more general product just described, suppose only A is graphic, B is arbitrary and opposite permutation terms commute. Write c_A = a_A N-rank(A). The Z projection onto CC still has rank a_B rank(A), and the full X rank is at least b_B rank(A), the rank of its VV restriction. The exact cycle-space dimension after shortening and pivot removal therefore satisfies

    r_Z = b_A b_B N - b_B rank(A) - rank(H_Z) + a_B rank(A)
        >= k - a_B c_A.

The girth argument gives logarithmic distance at constant positive rate whenever the fixed graph factor stays connected, or more generally c_A=o(N). This is a necessary screen, not an impossibility claim when the graph factor has many components. Exchanging A and B interchanges the conclusion's X/Z roles. As a check, the replay also builds a connected 2-by-3 graph factor with a 3-by-4 degree-three opposite factor (all identity permutation terms) at three sizes. Each CSS check has weight six, and the opposite factor is not assumed graphic. The code passes 15% and the Z logical witnesses are verified by binary elimination.
