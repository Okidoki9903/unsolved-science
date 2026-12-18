# -*- coding: utf-8 -*-
# # All generating subsets of the six-site 48-qubit seed
# 
# **Theorem.** Start with the specified physical 48-qubit, 8-logical-qubit code of Aydin, Tamo and Barg. Choose any subset of its distinct nonidentity stabilizers of physical weight at most six that generates the same full stabilizer space. For each data qubit and measured check form m copies and replace every incidence by a bijection of sheets. Assume the resulting stabilizers commute. On any sequence of these codes with encoding rate K/(48m) at least 0.15, the minimum distance is O(log(2+m)). No regularity, cyclic action, fixed pairing of overlaps, or fixed choice of generators across sizes is required. There are finitely many original choices, so the constant can be taken uniformly across them.
# 
# Only the listed base-qubit presentation is covered. The hypotheses use distinct original short stabilizers once each. They do not include adding physical qubits, constructing a different stabilizer space or giving one original check arbitrarily many separately lifted measurement types. Overall signs have no effect on this distance calculation.
# 
# ## Exhaustive division into three cases
# 
# There are 24 pure X and 24 pure Z stabilizers of weight at most six, all of weight exactly six, and none with both components nonidentity. Binary enumeration of the two rank-20 spans verifies this directly. A mixed six-site word would require its nonzero X and Z components to have the exact same six-site support. The lists have no such pair. Spanning subsets in either sector number 4,992, 1,632, 264, 24 or 1 when retaining 20, 21, 22, 23 or 24 rows. These sum to 6,913. All labels, including qubits and check types, are kept fixed in these counts.
# 
# | X and Z choices | Number of pairs | Certificate |
# | --- | ---: | --- |
# | Both independent, 20 each | 24,920,064 | Private pivots give transported short logicals, or a graph of two-incidence data types has positive cycle surplus after stabilizer removal. See topology/ALL_INDEPENDENT_BASES.md. |
# | Exactly one independent sector | 19,179,264 | The 4,920 peelable choices survive opposite-sector redundancy by nontrivial base projection. For the remaining 72 per orientation, coordinate restrictions leave a positive density of pure logical graph cycles at the specified rate. See extremes/. |
# | Both redundant, at least 21 each | 3,690,241 | The following fixed-length physical Clifford elimination and full census bound the size of an equivalent virtual-check presentation. |
# | Total | 47,789,569 | Every generating subset of distinct short stabilizers on these physical sites. |
# 
# For the special list retaining all 48 checks there is a stronger rank-only conclusion on connected covers. K is at most 7m in every connected cover with m > 1, so the encoding rate is at most 7/48. The equality analysis also uses 22 pairs of subgroups and 334 derived relations. The separate proof in topology/FULL_REDUNDANT_RATE.md uses only the forced two-site square relations.
# 
# ## Physical reduction for the third case
# 
# Call an independent subset of 20 X and 20 Z rows an anchor. At each elimination step select an anchor row and a data site q at which it is the only remaining anchor row in its sector. For an X row, use one CNOT from q to every other data qubit of the row. This sends the row to X on q alone. For a Z row reverse all CNOTs, leaving only Z on q. In a cover, each row copy has its own distinct pivot qubit. For each other data type, all interactions form a matching of sheets. They can be performed in at most five two-qubit layers per step. Other anchor rows in the same sector avoid q. Any opposite-sector row commutes with the isolated stabilizer and its remaining data coordinates are simply punctured at q. Remove the pivot fibre and its trivial stabilizer. A same-sector extra check with a pivot component can have that component removed by the known singleton after conjugation.
# 
# Track an upper count t_j for the number of sites over type j in one copy of each of the eight omitted original rows. Initially these are the indicator vectors of their support. An X pivot in the X sector, or a Z pivot in the Z sector, adds t_q to every other surviving data type in that pivot row for checks of the same sector. Every tracked check then deletes the pivot type. The possible physical cancellations are harmless for an upper bound. This is an integer recurrence that uses only the 48-type incidence graph. It holds for arbitrary sheet bijections. In the fast checker counts are truncated at 54, and only final totals below 54 are accepted. Truncation commutes with addition of nonnegative counts followed by truncation.
# 
# After 40 pivot steps, 8m virtual data qubits remain. The actual retained extra checks act on these qubits and their span has binary rank exactly 8m−K. The anchor has disentangled 40m one-qubit stabilizers. Select a basis from the virtual extra rows. If each such row weighs at most M, then total basis incidences are at most M(8m−K). A virtual site touched by at least three X and three Z rows consumes at least six incidences. Write H for the number of such sites. Then
# 
#     H ≤ M(8m−K)/6.
#     K−H ≥ 2(54−M)m/15 whenever K≥7.2m.
# 
# For M≤53 this is linear in m. The single-site graph theorem (asymptotic/FRAME_THEOREM.md) supplies a nontrivial virtual logical of weight O(log(2+m)). Equivalently, choose either X or Z at each non-heavy site so it flips at most two basis checks. The resulting cycle space modulo stabilizers has dimension at least K−H. A graph on at most 8m such edges with this positive linear dimension has a logarithmic-length nontrivial cycle after eliminating stabilizer pivots. Pull the logical back through the inverse Clifford circuit. Its support can expand by at most a constant independent of m: at most 200 CNOT layers suffice. This proves a physical logarithmic bound. The proof tolerates any dependencies acquired upon lifting.
# 
# ## What was exhaustively checked
# 
# Every pair of spanning 21-row sectors contains a successful 40-row anchor. For that anchor the virtual support bound holds for **all eight** original check types outside it, whether or not the particular size-21 lists measured them. It consequently applies to every spanning superset. Every spanning list of size at least 21 contains a spanning size-21 list, by adjoining an available row to any basis.
# 
# The checker derives the allowable omitted triples from the 4,992 independent 20-row bases per sector. It processes all 1,632² = 2,663,424 pairs. A successful anchor may certify each of the 16 pairs of omission triples contained in its two omitted quadruples. The four first passes left 2,533 pairs. For every one, a separately recorded choice of anchor and a 32-bit seed reconstruct the exact successful private-pivot sequence. The largest accepted virtual bound was 52. The random choices only find the certificates. Coverage and validation of every accepted pivot and of all remaining pairs are deterministic; no confidence estimate enters the theorem.
# 
# The smaller human-readable example in partial_certificate.json has maximum virtual weight 24. The physical audit in peel_audit/ independently checks all 512 binary covers of the original redundant graph and proves an inverse single-site spread of at most 12 for this anchor from its paths. The universality of the recurrence follows analytically for all sheets. A separate direct enumeration of 69,696 spanning pairs retaining 22 rows in both sectors also passed.
# 
# ## Replay
# 
# Run `python verify_all.py` with Python 3.10+ and a C++17 compiler to recompute the entire size-21 census and compare every unclassified first-pass pair with the complete set of 2,533 supplementary certificates. Run `python partial.py` for the printed 40-step example. The inputs X_full.txt and Z_full.txt are checked against the original coset48.json. The full replay contains the independent-basis census, mixed-list and mixed-axis proofs, and the physical Clifford audit. Input construction: [Aydin, Tamo and Barg](https://arxiv.org/abs/2606.17268). The graph bounds use the [irregular Moore bound](https://doi.org/10.1007/s003730200002).

# This public evidence file contains the proof, the complete replay and the input data.
# Read it directly. Run it with Python 3.10 or newer to verify the indicated certificates.
# Use --full for the additional enumerations. All generated work is temporary.
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

RUNS = [['topology/verify_graph.py'], ['topology/verify_redundant.py'], ['topology/verify_strict.py'], ['extremes/verify.py'], ['peeling/partial.py']]
FULL_RUNS = [['peeling/verify_all.py']]
INDEX = {'asymptotic/FRAME_THEOREM.md': ('utf8', '0f2f8325dcf623e374e82c0aa79c56552c258238d5befd04b7744287d8536c3b', 9761), 'extremes/ONE_INDEPENDENT.md': ('utf8', '3661ef140472045d1be06f8f19b7b7a7998bf3d6d783758b5d630c8b4c8b2482', 6243), 'extremes/coset48.json': ('utf8', 'e369d9510c38944c227541102030d2358e0d3f2d5d7623227a3effa8166485ca', 3532), 'extremes/counts.json': ('utf8', '79b6d0e921009251d7c6f8f953d9d9e3f6b41d05c2b8b2b88ca7fd356509eea8', 1435), 'extremes/make_cases.py': ('utf8', 'ce3864ad9e1d042c0a7189ff6809c851379fa082c97a1899cb9a72a9e5c14394', 2117), 'extremes/verify.py': ('utf8', 'b0f7ca5d36b2f7327e19c09191979e82975b61702b58b15cf82af3da785afca1', 2620), 'extremes/witnesses.bin.zlib': ('hex', '8c63d25d63beaa5b62561f8ee29fbe2f109819b7dacda9a933d834d8159159d5', 104949), 'peel_audit/audit_clifford.py': ('utf8', '51af825a9b169b5082952bc6dc9480a899064ba05a17a1c2c12e50a1c9521f59', 6784), 'peeling/X_full.txt': ('utf8', '396bfc8dfbc826040f41d1776238a697bf592c515fc590c1c31d05f20f7ceb90', 402), 'peeling/Z_full.txt': ('utf8', 'd1d206b1ba01b89a151a9313707df4f4d744d4e6370188395212b484f74e8ecf', 402), 'peeling/all_intermediate.cpp': ('utf8', 'b489ccffd9c89b1d7500ff510afd71a15e419891e6f9feea0fc7f24ac001ffe7', 4533), 'peeling/census.json': ('utf8', '729651a517e2fffc38f93f34b28489aefd3d2b8e7059cbda0e64b1fd95e8ea85', 1006), 'peeling/coset48.json': ('utf8', 'e369d9510c38944c227541102030d2358e0d3f2d5d7623227a3effa8166485ca', 3532), 'peeling/partial.py': ('utf8', 'c8673b7c91d73caa206f886b0051cdd57c3953de7af158998583e4048ef1a372', 3771), 'peeling/partial_certificate.json': ('utf8', '8eb93c08785dd3dd3096f6cde88bc93442f00982519c84c5294f2e1302e67e85', 2322), 'peeling/rescue_certificates.tsv': ('utf8', 'ac041532c750598a11410b5c6841c659f3d5a5adfdc0a0adac92b0339538d940', 106960), 'peeling/verify_all.py': ('utf8', 'ffd7f698fb6f0ef21de0a37c098aa64150c6c42129832801dd0935e70c6571d5', 2204), 'peeling/verify_rescues.cpp': ('utf8', 'e14dba8c53c0a61ff986511ab0a65497131ab01d463907784ea5be2aef2f0fcc', 682), 'topology/ALL_INDEPENDENT_BASES.md': ('utf8', '6c8574b2300a404b78ca844808c6e6e3c3a6cbeaabc1e4a311c5a93ae16773e9', 8483), 'topology/FULL_REDUNDANT_RATE.md': ('utf8', '18560e8e9e910ede290dd0f1be3a8089667472fb2bbc3b6a3eca24a7ab6380d2', 10066), 'topology/coset48.json': ('utf8', 'e369d9510c38944c227541102030d2358e0d3f2d5d7623227a3effa8166485ca', 3532), 'topology/graph_certificate.json': ('utf8', 'c0fc7e968b914ec668d764da53720737984c2efaaf142593b5333238a952fc9e', 3276), 'topology/redundant_certificate.json': ('utf8', '783ea9bb5063a5995648e8f1ed0ac0bb3a92aec3a41b0f81a66a758136fa8f09', 1579), 'topology/strict_cases.json': ('utf8', '70b210a2ab705a23b08f76cf7d5d5272901544644e36d82ef5274d2482fd14d8', 3424), 'topology/verify_graph.py': ('utf8', '13f63080c0c3063013bdb2b87fa0e01987f3a04e51e7e4f2383e298904f7ca92', 8227), 'topology/verify_redundant.py': ('utf8', '0449f08515a0ac1ada22c9c447b5b6cde4dd56b63ef20a74a136730bc1f0cba4', 9533), 'topology/verify_strict.py': ('utf8', '11ec7b0970cd2b74a678715ff17329732942015b39d1f49dc37bbe941c21cfa2', 2474)}

def restore(root):
    items = {}
    current = None
    for line in Path(__file__).read_text(encoding="utf-8").splitlines(keepends=True):
        if line.startswith("# BEGIN MEMBER  "):
            current = line.rstrip("\r\n").split("  ",1)[1]
            assert current in INDEX and current not in items
            items[current] = []
        elif line.startswith("# END MEMBER") and current is not None:
            current = None
        elif current is not None:
            assert line.startswith("#|")
            items[current].append(line[2:])
    assert set(items) == set(INDEX)
    for name, lines in items.items():
        mode, digest, size = INDEX[name]
        unit = Path(name)
        assert len(unit.parts)>0 and not unit.is_absolute() and '..' not in unit.parts
        body = ''.join(lines)
        raw = bytes.fromhex(body) if mode=='hex' else body.encode('utf-8')[:size]
        assert len(raw)==size and hashlib.sha256(raw).hexdigest()==digest, name
        path=root/unit
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(raw)

def main():
    opts=argparse.ArgumentParser()
    opts.add_argument('--full',action='store_true')
    args=opts.parse_args()
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        restore(root)
        for rel,*arguments in RUNS + (FULL_RUNS if args.full else []):
            program=root/rel
            subprocess.run([sys.executable,str(program),*arguments],cwd=program.parent,
                           env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1'),check=True)
    print('Public certificate replay passed.')

if __name__=='__main__':main()


# BEGIN MEMBER  asymptotic/FRAME_THEOREM.md
#|# A logarithmic distance obstruction for mixed-Pauli stabilizer codes
#|
#|Consider a binary stabilizer code on \(N\) qubits. Its commuting measured generators may be redundant, non-CSS and geometrically nonlocal. Ignore scalar Pauli phases. Let \(S\) be their span in the binary symplectic Pauli space, with \(\dim S=N-K\). The syndrome of a Pauli lists all measured generators it anticommutes with. Weight counts physical data qubits.
#|
#|## Finite theorem
#|
#|Choose \(s=N-h\) linearly independent pairwise commuting Paulis \(e_1,\ldots,e_s\), each flipping at most two measured checks. Let \(E\) be their span and \(W\) the sum of their physical weights. Set
#|
#|\[
#|u=\dim(S\cap E^\perp)-\dim(S\cap E),\qquad \ell=K-h+u.
#|\]
#|
#|Then \(u\ge0\), and \(\ell\) is the dimension of the logical space accessible from \(E\). If \(\ell=1\), a logical has physical weight at most \(W\). For \(\ell\ge2\),
#|
#|\[
#|d\le \frac{4W\log_2(1+\ell)}{\ell}.
#|\]
#|
#|The factor \(W\) can be reduced by the total length of the discarded pivot edges described below. A growing family with \(W=O(N)\) and \(d/\log N\to\infty\) must have \(h-u\ge K-o(N)\).
#|
#|**Dimension.** The pairing \(E\times S\to\mathbb F_2\) has rank \(\dim S-\dim(S\cap E^\perp)\). Its kernel on \(E\) is \(E\cap S^\perp\). Quotient by \(E\cap S\) to obtain the expression above. Since \(E\subseteq E^\perp\), the correction \(u\) is nonnegative. For a full local Pauli basis with one axis on every qubit, \(E=E^\perp\) and the logical dimension equals \(K\).
#|
#|**Graph.** Give each measured generator a vertex. Each frame element with two syndrome bits gives an edge between those vertices. For a singleton use an extra vertex as the other endpoint. A zero syndrome gives a loop at the extra vertex. The additional parity equation follows by summing all measured vertex equations. The binary cycle space is exactly the set of frame coefficient vectors whose product has zero syndrome.
#|
#|Let \(B\) be the coefficient vectors whose frame product lies in \(S\). Select one pivot edge per row of a basis of \(B\), so the restriction map \(B\to\mathbb F_2^{\dim B}\) on those coordinates is bijective. Delete those edges. Every original cycle has a unique representative modulo \(B\) vanishing on all pivots. The residual graph has first Betti number \(\ell\), and every nonzero residual cycle is a logical. The frame's linear independence excludes a hidden product equal to the identity. No independence assumption on the measured rows is used.
#|
#|Give each remaining edge a length equal to its Pauli's physical weight. A cycle product has physical weight at most its length, even if frame supports overlap. Identify one chosen vertex per connected component to a common vertex. This preserves both the cycle space and the shortest simple cycle. Loops and parallel edges can be subdivided with unchanged total length and first Betti number. Apply the Bollobás–Szemerédi–Thomason metric graph systolic inequality in the form used immediately after (2.6) in the cited proof. A graph with one independent cycle has that cycle's length at most its total length. The function \(\log_2(1+t)/t\) decreases for positive \(t\). [Balacheff, Parlier and Sabourau, *Short loop decompositions of surfaces and the geometry of Jacobians*](https://math.uni.lu/parlier/Papers/BPS-Final.pdf).
#|
#|## Single-site incidence test
#|
#|At site \(q\), count the nonidentity local labels \(a_X,a_Y,a_Z\) in the measured checks. The quantity \(g_q=a_X+a_Y+a_Z-\max(a_X,a_Y,a_Z)\) is the smallest syndrome weight of a single-site Pauli. Choose a minimizing axis wherever \(g_q\le2\) and omit the other sites. Then \(h=\#\{q:g_q\ge3\}\) and \(W=N-h\). Superlogarithmic distance requires at least \(K-o(N)\) such sites for every presentation. In particular one can take an independent row subset of any measured presentation.
#|
#|For CSS matrices \(g_q=\min(d_X(q),d_Z(q))\), so both incidence degrees must be at least three **at the same sites**. A single-site CSS frame can use separate extra vertices for X- and Z-syndrome components, with one redundant vertex equation per sector. A shortest simple cycle lies within one sector. Thus this argument bounds the overall distance and does not by itself identify which sector has the bound. The topology branch contains a distinct proof for each pure sector in the 48-type coset instance.
#|
#|For an \(m\)-sheet Tanner cover, each check-site incidence is a sheet permutation. Require the labelled Pauli checks upstairs to commute. A seed with \(n\) sites and \(s_0\) measured rows has \(K_\mathrm{up}\ge(n-s_0)m\), including any additional dependencies upstairs. A local certificate with \(h_0\) missing single-site axes gives \(\ell\ge(n-s_0-h_0)m\). This statement concerns covers of the specified measured presentation.
#|
#|## A second incidence test for CSS codes
#|
#|Let \(w\) bound the measured check weights and \(d_X>w\). Call a Z check broad if its support meets at least four distinct X check rows. Let \(B\) consist of sites with X degree at least three that occur in a broad Z check. If \(K>|B|\), at least \(K-|B|\) independent Z logicals have representatives on X-degree-at-most-two sites. In particular a family with superlogarithmic distance must satisfy \(|B|\ge K-o(N)\), and hence have at least \((K-o(N))/w\) broad Z checks. The dual test exchanges X and Z.
#|
#|To prove this, take the X-degree-at-least-three sites outside \(B\). On a site meeting no Z check, its single-site X operator is a stabilizer because \(d_X>1\). Every other such site has X degree exactly three, since any Z check touching it meets at most three X rows. Group sites by their unordered triple of X neighbors. Every group contains at most \(w\) sites and each Z check meets at most one group. Therefore every X centralizer supported on the union splits into X centralizers on individual groups or on single sites. Each piece is an X stabilizer because \(d_X>w\).
#|
#|The CSS cleaning argument now removes this union from any Z logical representative. In detail, every vector on the union orthogonal to all restricted Z check rows extends to an X centralizer supported on the union, hence to an X stabilizer. Any Z logical restricts orthogonally to all such vectors, so its restriction is in the span of restricted Z checks. Multiply by that Z stabilizer. Representatives can now live on low-degree sites and \(B\). Within any \(K\)-dimensional space of these representatives mapping bijectively onto Z logical classes, shortening on \(B\) costs at most \(|B|\) dimensions. The low-degree syndrome graph thus carries \(\ell\ge K-|B|\) logical dimensions, and the same pivot and metric graph inequality bounds \(d_Z\). This is the quantitative version of the check-overlap obstruction used in the layer weight reduction proof.
#|
#|## Certifying pairs in every commuting cover
#|
#|A disjoint pair of site types \(q,r\) can support two commuting independent Paulis. Match their \(m\) copies by an anchor check containing both. Each copy of this check contains one copy each of \(q,r\), giving a bijection of their fibres. Place the chosen frame elements on every matched pair.
#|
#|To certify syndrome cancellation, form a graph on the base checks containing both \(q,r\). Join two such checks when their local labels anticommute exactly on \(q,r\) and nowhere else. In any commuting cover, copies of those checks that meet with anticommuting labels at \(q\) must also meet with anticommuting labels at \(r\). Thus all checks in the anchor component pair the two fibres identically. For a candidate \(P_qP_r\), let \(A,B\) be the syndrome sets of its single-site factors, including identity factors. With anchor component \(C\), the number of flipped lifted checks is at most
#|
#|\[
#||A|+|B|-2|A\cap B\cap C|.
#|\]
#|
#|All possible flips lie over row types in \((A\cup B)\setminus(A\cap B\cap C)\). The replay uses a greedy disjoint-pair selection. No optimality assumption enters the proof.
#|
#|The correction \(u\) admits a cover-independent certificate. A measured row type absent from every possible flip commutes with the entire lifted frame. Restrict these rows to unused single-site types. Both Pauli coefficient bits there are linear coordinates and every frame element vanishes there. If \(t\) selected rows each have a pivot bit at a site type where all earlier selected rows vanish in that bit, the corresponding \(tm\) lifted rows are independent modulo \(E\). Each diagonal block is a permutation matrix. Hence \(u\ge tm\). This uses the original measured rows, and does not require all their lifts to be independent.
#|
#|## Finite presentations and certified dimensions per sheet
#|
#|| Measured presentation | Design logical qubits | Hard single sites | Cycle logicals, single sites and pivots | Cycle logicals, pairs and pivots |
#|| --- | ---: | ---: | ---: | ---: |
#|| 48-type coset used for 3,408 and 6,816 qubits | 8 | 6 | 4 | 4 |
#|| 19-type Heisenberg template | 3 | 4 | 0 | 0 |
#|| Selected 48-qubit non-CSS mirror | 10 | 5 | 5 | 8 |
#|| 31-qubit mirror, first projection | 6 | 5 | 4 | 5 |
#|| 31-qubit mirror, alternative projection | 6 | 6 | 2 | 6 |
#|| 78-qubit four-bit packing | 12 | 0 | 12 | 12 |
#|
#|Every positive entry yields a logarithmic ceiling on overall distance in every commuting cover of that measured presentation. For the coset, the one-site proof alone gives \(d\le42\log_2(1+4m)\), since \(W=42m\) and \(\ell\ge4m\). The 19-site example demonstrates the limitation of this test. A separate logarithmic ceiling from the prior round used a different cycle graph.
#|
#|Run `python graph_frames.py > replay.json` with Python 3.10 or later and compare the decoded JSON with `frame_results.json`. The measured lists and source credits are in `presentations.json`. Each pair and each pivot is listed. The independent cover audit is described in `README.md`.
#|
# END MEMBER
# BEGIN MEMBER  extremes/ONE_INDEPENDENT.md
#|# One independent check list and one redundant check list
#|
#|**Result.** Start with the published 48-site coset CSS code. Choose a 20-row independent basis in one sector and any distinct, base-spanning subset of 21, 22, 23 or 24 published checks in the other. In every commuting \(m\)-sheet Tanner cover on \(N=48m\) sites that encodes at least \(3N/20\) qubits, the distance is \(O(\log N)\). Both sector orientations are included. This adds exactly 19,179,264 presentations to the double-independent census. The conclusion concerns overall distance. [Aydin, Tamo and Barg, *Breaking the bicycle frame*, source of the 48-qubit code](https://arxiv.org/abs/2606.17268).
#|
#|## Reduction and graph
#|
#|Write \(H\) for the chosen 20-row parity matrix and \(O\) for the measured same-Pauli stabilizers of errors that must commute with \(H\). The earlier independent-basis census shows that in 4,920 of the 4,992 choices of \(H\), all its rows can be eliminated at degree-one columns. The reconstructed constant-weight word has nontrivial projection even modulo the span of **all 24** opposite rows on the original 48 sites. Its proof therefore applies to any of the proposed opposite lists and gives physical weight at most 32. The counts, projections and bound for those cases are independently replayed by the topology branch's `verify_graph.py`.
#|
#|For each of the 72 other \(H\) bases, remove the first degree-one column and its incident parity row if such a column is present. Exactly 36 bases use one such pivot and 36 use none. A pivot is a bijective incidence between the entire data and check fibre. If all coordinates except the pivot fibre are specified, the lifted parity equations at that row determine the pivot uniquely. Puncturing both the centralizers and stabilizers at the pivot preserves the logical quotient, since every remaining centralizer extends uniquely and a lifted stabilizer is itself a centralizer. Reconstructing one pivot adds at most the original residual word's weight.
#|
#|Let \(E\) be the data types of degree two in the remaining parity rows and \(F\) the rest. The only possibilities for \((|E|,|F|)\) are \((24,24)\) without a pivot and \((27,20)\) with a pivot. All types in \(F\) have degree three. In each sheet the \(E\) sites form the edges of a multigraph whose vertices are the lifted parity checks. The residual centralizers supported on \(E\) form its ordinary binary cycle space. Let \(C\) be the full residual centralizer and \(B\subseteq C\) the residual stabilizers. Write \(\pi\) for projection to all copies of \(F\). The logical subspace carried by graph edges has dimension exactly
#|\[
#|\ell=\dim[(C\cap\ker\pi)/(B\cap\ker\pi)]
#|=K-\dim\pi C+\dim\pi B .
#|\]
#|
#|## Eliminating complementary sites
#|
#|The row span of the lifted \(O\) restricted to \(F\) is \(\pi B\). Put \(A=O_\mathrm{up}|_F\), which has \(|F|m\) columns. The rank identity gives
#|\[
#|\ell\ge K-|F|m+\operatorname{rank}A
#|=K-\dim\ker A .
#|\]
#|It is the **column kernel** of the restricted opposite checks that enters this bound. It includes no assumption that row ranks multiply in the cover.
#|
#|A vector in this kernel assigns an \(m\)-bit column to each type in \(F\). Every retained opposite row type gives, at all its copies, one vector equation in those columns. Its nonzero coefficients are permutation matrices. Start by specifying the seven or fewer arbitrary site-type vectors encoded in the certificate. Whenever a row has exactly one unknown type, apply its inverse incidence permutation to determine that vector. Repeat to exhaustion. The verifier reconstructs this deduction with just the original supports, checks that every type is determined, and therefore certifies \(\dim\ker A\le7m\) for every sheet choice. The estimate improves to \(4m\) in every case with the single pivot.
#|
#|The rate hypothesis gives \(K\ge(36/5)m\), hence \(\ell\ge m/5\). Select a pivot edge per graph-supported stabilizer, deleting that many edges so every surviving cycle is nontrivial, as in `FRAME_THEOREM.md`. Exactly \(\ell\) independent graph cycles remain. Their total edge length is at most \(27m\) before unpeeling. For \(\ell\ge2\) the metric graph systolic inequality bounds the shortest by \(4(27m)\log_2(1+\ell)/\ell\), and for \(\ell=1\) its unique cycle is at most the edge count. Accounting for at most one pivot and using monotonicity gives a common finite upper bound
#|\[
#|D\le \max\bigl(32,1080\log_2(1+m/5)\bigr).
#|\]
#|This bound is conservative at the small values of \(m\). It also covers disconnected graphs, parallel edges and arbitrary lifted check dependencies. [Metric graph inequality used immediately after (2.6) by Balacheff, Parlier and Sabourau](https://math.uni.lu/parlier/Papers/BPS-Final.pdf).
#|
#|## Census and replay
#|
#|In either opposite sector the counts of base-spanning lists of sizes \(21,22,23,24\) are respectively \(1,632,264,24,1\). The complementary-site certificate checks \(2\cdot72\cdot1,921=276,624\) configurations. Together with the fully eliminated parity lists this proves the result for \(2\cdot4,992\cdot1,921=19,179,264\) configurations. The two orientations are disjoint since only one has exactly 20 rows.
#|
#|```sh
#|python verify.py
#|```
#|
#|Python 3.10 or later suffices. `make_cases.py` independently tests every original 20-row parity subset for binary rank, eliminates all degree-one columns and rebuilds the 72 hard bases. It also checks the binary rank of every possible opposing subset. `verify.py` reads three bytes per configuration from `witnesses.bin.zlib`. These encode the initially guessed data types in sorted \(F\) order. Each recovery is checked with simultaneous rounds of singleton elimination. `counts.json` records the resulting bounds. The standard replay uses no compiled code.
#|
#|For regeneration from the raw measured supports, the included C++17 certificate search and its encoder can be run as follows. The second search attempts a smaller certificate where possible. Every accepted witness is independently checked by the Python replay.
#|```sh
#|python make_cases.py > cases.txt
#|c++ -O3 -std=c++17 force.cpp -o force
#|./force 3 8 7 witnesses < cases.txt > choices7.log
#|./force 3 16 6 witnesses < cases.txt > choices6.log
#|python encode.py choices7.log choices6.log
#|python verify.py --record
#|```
#|
# END MEMBER
# BEGIN MEMBER  extremes/coset48.json
#|{
#|  "source": "https://qecchallenge.com/codes/48-8-6-b.html",
#|  "paper": "https://arxiv.org/abs/2606.17268",
#|  "X": [
#|    [
#|      0,
#|      8,
#|      14,
#|      24,
#|      40,
#|      42
#|    ],
#|    [
#|      1,
#|      9,
#|      19,
#|      25,
#|      43,
#|      45
#|    ],
#|    [
#|      0,
#|      2,
#|      20,
#|      26,
#|      27,
#|      46
#|    ],
#|    [
#|      3,
#|      16,
#|      21,
#|      27,
#|      32,
#|      34
#|    ],
#|    [
#|      4,
#|      5,
#|      17,
#|      28,
#|      33,
#|      46
#|    ],
#|    [
#|      5,
#|      6,
#|      16,
#|      29,
#|      30,
#|      47
#|    ],
#|    [
#|      2,
#|      6,
#|      12,
#|      30,
#|      36,
#|      38
#|    ],
#|    [
#|      7,
#|      18,
#|      23,
#|      31,
#|      37,
#|      47
#|    ],
#|    [
#|      2,
#|      7,
#|      8,
#|      32,
#|      33,
#|      35
#|    ],
#|    [
#|      3,
#|      9,
#|      23,
#|      24,
#|      33,
#|      41
#|    ],
#|    [
#|      4,
#|      10,
#|      12,
#|      34,
#|      35,
#|      40
#|    ],
#|    [
#|      11,
#|      13,
#|      22,
#|      26,
#|      35,
#|      41
#|    ],
#|    [
#|      3,
#|      12,
#|      13,
#|      36,
#|      37,
#|      39
#|    ],
#|    [
#|      1,
#|      8,
#|      13,
#|      25,
#|      37,
#|      44
#|    ],
#|    [
#|      14,
#|      15,
#|      22,
#|      38,
#|      39,
#|      43
#|    ],
#|    [
#|      10,
#|      15,
#|      20,
#|      29,
#|      39,
#|      44
#|    ],
#|    [
#|      9,
#|      15,
#|      16,
#|      26,
#|      28,
#|      40
#|    ],
#|    [
#|      1,
#|      10,
#|      17,
#|      27,
#|      41,
#|      42
#|    ],
#|    [
#|      11,
#|      18,
#|      19,
#|      28,
#|      32,
#|      42
#|    ],
#|    [
#|      0,
#|      5,
#|      19,
#|      29,
#|      31,
#|      43
#|    ],
#|    [
#|      11,
#|      20,
#|      21,
#|      30,
#|      44,
#|      45
#|    ],
#|    [
#|      7,
#|      17,
#|      21,
#|      31,
#|      36,
#|      45
#|    ],
#|    [
#|      6,
#|      18,
#|      22,
#|      24,
#|      34,
#|      46
#|    ],
#|    [
#|      4,
#|      14,
#|      23,
#|      25,
#|      38,
#|      47
#|    ]
#|  ],
#|  "Z": [
#|    [
#|      0,
#|      9,
#|      22,
#|      24,
#|      26,
#|      43
#|    ],
#|    [
#|      1,
#|      13,
#|      23,
#|      25,
#|      37,
#|      41
#|    ],
#|    [
#|      2,
#|      11,
#|      16,
#|      26,
#|      30,
#|      32
#|    ],
#|    [
#|      2,
#|      3,
#|      17,
#|      27,
#|      33,
#|      36
#|    ],
#|    [
#|      4,
#|      16,
#|      18,
#|      28,
#|      34,
#|      47
#|    ],
#|    [
#|      5,
#|      15,
#|      19,
#|      28,
#|      29,
#|      43
#|    ],
#|    [
#|      5,
#|      6,
#|      20,
#|      29,
#|      30,
#|      46
#|    ],
#|    [
#|      7,
#|      19,
#|      21,
#|      31,
#|      32,
#|      45
#|    ],
#|    [
#|      3,
#|      8,
#|      18,
#|      24,
#|      32,
#|      37
#|    ],
#|    [
#|      4,
#|      8,
#|      9,
#|      25,
#|      33,
#|      40
#|    ],
#|    [
#|      3,
#|      10,
#|      22,
#|      34,
#|      39,
#|      41
#|    ],
#|    [
#|      8,
#|      10,
#|      11,
#|      35,
#|      42,
#|      44
#|    ],
#|    [
#|      6,
#|      12,
#|      21,
#|      30,
#|      34,
#|      36
#|    ],
#|    [
#|      7,
#|      12,
#|      13,
#|      35,
#|      36,
#|      37
#|    ],
#|    [
#|      6,
#|      14,
#|      23,
#|      24,
#|      38,
#|      47
#|    ],
#|    [
#|      12,
#|      14,
#|      15,
#|      38,
#|      39,
#|      40
#|    ],
#|    [
#|      0,
#|      10,
#|      16,
#|      27,
#|      29,
#|      40
#|    ],
#|    [
#|      9,
#|      11,
#|      17,
#|      28,
#|      41,
#|      45
#|    ],
#|    [
#|      0,
#|      17,
#|      18,
#|      31,
#|      42,
#|      46
#|    ],
#|    [
#|      1,
#|      14,
#|      19,
#|      25,
#|      42,
#|      43
#|    ],
#|    [
#|      13,
#|      15,
#|      20,
#|      26,
#|      39,
#|      44
#|    ],
#|    [
#|      1,
#|      20,
#|      21,
#|      27,
#|      44,
#|      45
#|    ],
#|    [
#|      2,
#|      4,
#|      22,
#|      35,
#|      38,
#|      46
#|    ],
#|    [
#|      5,
#|      7,
#|      23,
#|      31,
#|      33,
#|      47
#|    ]
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  extremes/counts.json
#|{
#|  "matrix_source": "coset48.json",
#|  "directions": {
#|    "X": {
#|      "opposite_list_counts_by_number_removed": {
#|        "0": 1,
#|        "1": 24,
#|        "2": 264,
#|        "3": 1632
#|      },
#|      "certificate_counts_by_removed_pivots_and_guesses": {
#|        "0,0,4": 9,
#|        "0,0,5": 3,
#|        "0,0,6": 24,
#|        "0,1,4": 36,
#|        "1,0,4": 214,
#|        "1,0,5": 74,
#|        "1,0,6": 576,
#|        "1,1,4": 864,
#|        "2,0,4": 2102,
#|        "2,0,5": 1066,
#|        "2,0,6": 6263,
#|        "2,0,7": 73,
#|        "2,1,4": 9504,
#|        "3,0,4": 9617,
#|        "3,0,5": 9952,
#|        "3,0,6": 35842,
#|        "3,0,7": 3341,
#|        "3,1,4": 58752
#|      },
#|      "successful_graph_certificates": 138312
#|    },
#|    "Z": {
#|      "opposite_list_counts_by_number_removed": {
#|        "0": 1,
#|        "1": 24,
#|        "2": 264,
#|        "3": 1632
#|      },
#|      "certificate_counts_by_removed_pivots_and_guesses": {
#|        "0,0,4": 9,
#|        "0,0,5": 3,
#|        "0,0,6": 24,
#|        "0,1,4": 36,
#|        "1,0,4": 226,
#|        "1,0,5": 62,
#|        "1,0,6": 576,
#|        "1,1,4": 864,
#|        "2,0,4": 2247,
#|        "2,0,5": 921,
#|        "2,0,6": 6262,
#|        "2,0,7": 74,
#|        "2,1,4": 9504,
#|        "3,0,4": 10238,
#|        "3,0,5": 9323,
#|        "3,0,6": 35849,
#|        "3,0,7": 3342,
#|        "3,1,4": 58752
#|      },
#|      "successful_graph_certificates": 138312
#|    }
#|  },
#|  "additional_20_plus_21_to_24_presentations": 19179264
#|}
#|
# END MEMBER
# BEGIN MEMBER  extremes/make_cases.py
#|"""Generate the exact rank and incidence inputs for the complementary-site census."""
#|from itertools import combinations
#|from pathlib import Path
#|import json
#|
#|
#|def mask(seq):
#|    return sum(1<<i for i in seq)
#|
#|
#|def rank(words):
#|    basis={}
#|    for w in words:
#|        while w:
#|            j=w.bit_length()-1
#|            if j not in basis:
#|                basis[j]=w
#|                break
#|            w^=basis[j]
#|    return len(basis)
#|
#|
#|def peel(parity):
#|    keep=list(parity)
#|    sites=set(range(48))
#|    steps=[]
#|    while True:
#|        singles=[i for i in sorted(sites) if sum(i in row for row in keep)==1]
#|        if not singles: break
#|        p=singles[0]
#|        r=next(row for row in keep if p in row)
#|        keep.remove(r);sites.remove(p);steps.append(p)
#|    return steps,sites,keep
#|
#|
#|def cases():
#|    data=json.loads(Path(__file__).with_name("coset48.json").read_text())
#|    for tag,opp in (("X","Z"),("Z","X")):
#|        rows=data[tag];other=data[opp]
#|        limited=[]
#|        for gone in combinations(range(24),4):
#|            kept=[set(w) for i,w in enumerate(rows) if i not in gone]
#|            if rank(map(mask,kept))!=20:continue
#|            step,sites,checks=peel(kept)
#|            if not checks:continue
#|            assert len(step)<=1
#|            e=sorted(q for q in sites if sum(q in m for m in checks)==2)
#|            f=sorted(sites-set(e))
#|            assert all(sum(q in m for m in checks)==3 for q in f)
#|            restrictions=[mask(j for j,q in enumerate(f) if q in m) for m in other]
#|            limited.append((mask(gone),len(step),len(e),len(f),restrictions))
#|        assert len(limited)==72
#|        opposite=[]
#|        for h in range(5):
#|            for gone in combinations(range(24),h):
#|                if rank(mask(w) for i,w in enumerate(other) if i not in gone)==20:
#|                    opposite.append(mask(gone))
#|        yield tag, limited, opposite
#|
#|
#|def make():
#|    for tag,limited,opposite in cases():
#|        print(tag,len(limited),len(opposite))
#|        print(*opposite)
#|        for a,b,c,d,e in limited:
#|            print(a,b,c,d,*e)
#|
#|
#|if __name__=='__main__':
#|    make()
#|
# END MEMBER
# BEGIN MEMBER  extremes/verify.py
#|"""Check all 276,624 certificates from only the public measured rows. Python 3.10+."""
#|from collections import Counter
#|import json
#|from pathlib import Path
#|import sys
#|import zlib
#|from make_cases import cases
#|
#|HERE=Path(__file__).parent
#|
#|def verify():
#|    cert=zlib.decompress((HERE/"witnesses.bin.zlib").read_bytes())
#|    index=0
#|    by_side={}
#|    for tag, parity_cases, all_opposite in cases():
#|        opposite=[m for m in all_opposite if m.bit_count()<=3]
#|        assert len(parity_cases)==72 and len(opposite)==1921
#|        # This check uses *unknown* coordinates, opposite to the producer's closure data structure.
#|        results=Counter()
#|        for gone,piv,edge_count,complement,rows in parity_cases:
#|            assert (piv,edge_count,complement) in ((0,24,24),(1,27,20))
#|            for dropped in opposite:
#|                guess=int.from_bytes(cert[index:index+3],"little");index+=3
#|                assert guess>>complement==0 and guess.bit_count()<=7
#|                active=[row for i,row in enumerate(rows) if not dropped>>i&1]
#|                unknown=((1<<complement)-1)^guess
#|                while unknown:
#|                    next_unknown=unknown
#|                    for eq in active:
#|                        term=unknown&eq
#|                        if term.bit_count()==1:
#|                            next_unknown &= ~term
#|                    assert next_unknown!=unknown, (tag,gone,dropped,guess,unknown)
#|                    unknown=next_unknown
#|                results[dropped.bit_count(),piv,guess.bit_count()]+=1
#|        grouped=Counter()
#|        for (num,piv,g),ct in results.items():grouped[num]+=ct
#|        assert list(sorted(grouped.items()))==[(0,72),(1,1728),(2,19008),(3,117504)]
#|        assert all(g<=4 for num,piv,g in results if piv==1)
#|        by_side[tag]={"opposite_list_counts_by_number_removed":
#|                      {str(h):value//72 for h,value in sorted(grouped.items())},
#|                      "certificate_counts_by_removed_pivots_and_guesses":
#|                      {f"{h},{p},{g}":value for (h,p,g),value in sorted(results.items())},
#|                      "successful_graph_certificates":sum(grouped.values())}
#|    assert index==len(cert)==3*276624
#|    return {"matrix_source":"coset48.json","directions":by_side,"additional_20_plus_21_to_24_presentations":2*4992*1921}
#|
#|if __name__=="__main__":
#|    result=verify()
#|    if "--record" in sys.argv: print(json.dumps(result,indent=2))
#|    else:
#|        assert result==json.loads((HERE/"counts.json").read_text())
#|        print("Passed 276,624 complementary-site recovery certificates for 19,179,264 mixed-size presentations.")
#|
# END MEMBER
# BEGIN MEMBER  extremes/witnesses.bin.zlib
#|78daecbd0d7455d59930bccfb9e7869390988060a831dc4b4042e527fc54d1a1989b808ac590284a040c8952a40305c4
#|8c5264908054a88052b51fd6d684b68ace745a3a6d1da66521b4b54e5dadd2beefdbd27e5d0eed3783ce7adff6eb745c
#|d66fbdb3faae6f9ffd9cbdefb3ffce3df7264174ce5acfda6b9fbd9ffdec673fff7b7b0dc709799b90aff9e438ebd076
#|80b5149a790780ce9ee0b314bf599bfa9a13743091663ef2b64c8176ce310a6f2338c1c85222740a3a4d0eeb70f89b74
#|8073201d22e0593a722206ff11cc2b0b75b66d3cdbb6fb96631597981a60ab06389c21f9f1c77c75eaa4b64b418d282c
#|1d47f8cf95abb3804f61ae13b4f3bc9001da3639e19480823c08a9c6e133268e40d0393fc1444431a99160057dc70b67
#|8f329a276400395f513345c8f904b7438501ddd88428ae4e3bcd88136c3027b85ffcce27479da07382b514a8fc457b82
#|849d930c59ec020e252c53b149a31f9d60d605a2307a1f2c795736e393c861236cf8a4698a2e11d23b2b1bf00ede3f29
#|53c6ba3e61b45b478201d63695abe38a1bbe4d5451e0837fb8c281b39f9465258e6f73709be18172cf32c9284b40e9d0
#|39291b1b16178c9f93973731d59fe30620cceca47c2eddc67ecfc3e6d7b4b049636638856cd8f51e0d46581cc036f93b
#|3fdf872960e6773c381f659119068f31a36d1d5771cecf0f8290c198b1e34404f077fcf01498138a4fdb672ac3cf2674
#|b4133c41604875f4ec1e7510fa94f3ec67a714dc1d9c1d4fe99e4e3b5faa0a3a9faeb2a61e4181ca534a5be5e12c1514
#|25423b144e79b7d313815e4eb0d87202e991ee42c71bbc4fd0f687950108defa26fdf41c320f9d8df0e07f9fc5a78329
#|201e91e6feb7e602d1d96dc094d7f4a476d692d1fe59cb686f9bbc0ce7916ff118624c617afe8a93bc0a662e5b4a3a59
#|88615baa3acb70a83128790a4434e5e014111c0aa6214000a8f17e199d866caafcae13e22bdb7d1755290138611df206
#|d766b7972f4e063cab1cbec612417465f29f22d2ca3cfc6fc81d9011081975f0201cf6043af883c892057d3d922b1970
#|8716e4f1ec4979ed31276f1282313af267198dc2bbdcd170b1a13023fcf7773cc2ef604720aff9cd5a90074efcbb2628
#|9e75c809d396e26e03a64231a2163d6e2c14bd3073e95e36aea55c71b4c0f67ee66347fb76baf0ee27b4297d89be76ae
#|a3e2d828c0162f3a81657e8ba512da5293a62dd4847a414889ec2927330f2e8aae06bf2527b5e7caf391c71ff7947e3a
#|41bc59abf3f5225f52a59777c01308137b0454e9419a2ecf7bc459d35eca766778d973c6529c9c613676c26e632fb23a
#|93c263e56107e098632db94f8a8dbcbc844f9ae4408f4307014efbe4f7dc4d024ff1245188b3407bd26406c65213a70c
#|7cd939ea189285f17aa25f5ef4887d3cc69dc5c93da7dc566c571521b788ab4aee53ae2d4788ad95d4506cdeb4d5c361
#|df09d39c123d04c2c9c84b6804fd204b7a812fe325cf7886900b1468e97895971312fb1429a7cbe9a662edeeaa9a2656
#|6d9ee025a5386cdfc727296c9f40ad6e368ab8e6caee29cd3a21c2a88e53a9ca0e9a58e7b2903297019d1d9b3b85292b
#|408530e1a91cb584a9e9803e85d1933a680b72c01b8166472fac6c4a13f7ba492004df993eeea73e463bd8b1086a66aa
#|1777d64c31456e7a59d9ba66d74f63defaa3fd25e23ea5dfe223aef0d4231a2a1719eb255c2ce10bbb5f734db3ec0598
#|e1438e9a65de8e9162ceda5f1edeb1bf3cd05c33e0e56fcda24e28f8ec7012b511f55e9cc823aad0ef70fbd181ca84ca
#|39b5b0474a0d6983a022aa5363e439c63338662f3a062ad14f399ad8aee705570f3b27d0f14171706b1340b7c6890c72
#|9952a8d325e5b92b2696bb708313d2c39def78e1468f55928a853d27788c3aeaab27a212a383024e20b7f5775fdd4ccc
#|1a11c63f3bed0b69e074496f8b33bc6c90283de2bfeae36c1bb65e98f71595e56bd17fefc19a05e536f964813f2efb8d
#|536215be609ef3f37158c0e1691e6d2fbd27e8b7663f22e4ff364ffd147a5d159656a8239d3eefb059f16944368e1745
#|a153a3d685a63ad127856e0db94e23b8c1cfefd585b65e5e51c4c16d3c47acea8a3c6cc60f3e295086453fe34a9fcaac
#|58bbd555e599f1d1eefea034d8252377f966152b34bb4d340beebb95a351f864ce854ec60f4730e84430e7d15318ba58
#|bb92eb7465455ed40228035ddaee605a5d85cca0535396d1aa4b36699b31c7f4be98665c940d4718b0e89760b75d314e
#|8a0da3db8f6b7e188142cedf539ae175a23e1e54a0a0b1192d4d1778b48db5ba37abc24949b6b74db62edad9e24a2105
#|dba46e90f7b376c00f0f35e092afb14ecdaecb451fc60184c16f61c4b722e1501b16caeaf6a5d001b0a918efe8b2608a
#|736d91a975cba4c4f26eb4bc1bf1dcc5600b6b37b0a96ede0f3e9d90bec2403732781b6fd848bab9a974f13e1eec94f7
#|ed42a76871572baac40c7473c0c1e47e593e22a4082f1399514fa69bfc7015363f817f4765304e3f6f19191427751521
#|407f39ffa41a5f261bf05f83402af2cc509c2d7eac3c1e33dd4bd913f9d4361cdc46aa449633225be593fe35e7700383
#|4dbc43e193e521db78775875bf6b1e17c2f796fa203df06e708d2e4696b67794e79542c78512579a144111eea8088e73
#|7fbc420547f8de42111ed72711c5493723db15bb3289284b704d12a72051e8584f2a5720b91bd3b46d9203723774f842
#|b5b4f0adf54617ef34c9e5846e99f4736ba142424fa9b654abe8622bd705b58db572c2dd62574777ec42b1cbee6822b0
#|dfb233ab27e84edf5060e865e176d601cea5aa8c13ecb2d77e7af5d28b42ba806e88b131abc10a7335a89b9ca23e8abc
#|c0edc8b0830c3824c34f94e1b0e83247f1a94e4dc54096aa726c6e0a70dbc592b2e0b68bf70778f82d6f5854c73f4504
#|161b519832d1d79969b2dbd84a7ba5d7c9a70e9f2acf30d966189c616d2793431dc2afe31d7d6bc5a4293c814e97f702
#|4e64c00f8583130a2ede3a4d8108572654389b7c55a7389a810deb01642bf7af8c1f7e82736de5f660dc5a3046beeb89
#|713ab8335715667f27804e1e67f256e1e7ad8bcaea4b8b1c619c07c84c2cc97cccf1a5ddf3837e71e955d4c32b07516f
#|6fe19d960f39c3516f03acb5b8737349f57667e4055caf609584b555b3a82e6669fb5b3d91dfbb78aedfe29b6fdf5b23
#|6fe5a25cec92ef1d5db21c96f32881775478d6217b755a09e95da65b3f8edb9d65287bfa617455ee6b5b4dfaa5e3dbe4
#|f195a8248673c1d1ca47edc547837a0960654561cd8af80cecbd90db055eb6d79d257826eb5aa2534c6764f6f17af677
#|e17a2015751954120df9c4029c68b69a5e4ef46ae1f645d95e1e826c201cf0e37eab18ecf99873b82245a776b756eecf
#|ed7e21e5d2ce16d7702f9ed0330acaa4c3dfaf11830bdd5b9518de1907222b28fdb9469198fe4a13f34d26fe16cda62d
#|8ca14fdf42f1c76e3e42d6a531031934d5299bba580b96d38d5c800ad9fbcd18ec5c223b0bd3d26d4c396017d21794a9
#|e4ff99d225e7948f57787ad52a8a1f917fc5451ecb64a522135ff23828a594ffced5cd5a2a13f8ef6b7850c1b17d6210
#|149a8ba44019d846c856cf4ad906dd686b23ffb6ade32cdc6ea743b95de985e30204e60ef9132003c2f7d483471f90f2
#|569d0aeb3a1d0405f8a4c8db48bea5306b7fd0aee42340907e6ef5f2682bbd101900238b29fc1f766147ef91ddc52a5a
#|91091ed4c5652412411ff733bef41fa0c567c69785ef17e02dfa80dbb52975a16b35691db3286bd777dfce5476b93353
#|5f1261c674c90e8b6077d8f6524ea4fd760290b732bb85fffa3fd7359f7407f2a679c5182158a03bfa43f1c5d55d7c50
#|ea2e461d421adb2dc8db8bb1b46e79d576cb921d2456d8dc81daad5e88bfddcea11e99b7c50c596e601e385ecd55e215
#|6b2927300e9403e02acea4d85e1e9a22e45ae647dbc4616558ef04e30fb8f9a389480516d8ee149d5674459c44bf371b
#|3c645271bd7ef2e89a98d618c1ff76ee5fdb350bdc6e3266c86e3bb4ecb6c366bd852c90ee329f07dbad9e6490baa18a
#|8080c38212106cf9cb88068e2988773b865f7c99638563a819baedd92a4edaea36659f8c1f295e427ac813d189603bfa
#|ec96fddd58a8e02a65bb29ed2ad0f3725619b9b32ff8edd649ed97608a72b7f34403bad8ca35356b77162b0897255b35
#|9d6e45fd7948a7c26ca6a4ca9b35094418793792c00e94ef141145a80feb7187ac47b2b31a13ccba9fa70c783b2fda6e
#|71b76ccd1ca37271e0dd410a178a3b508816bf58ee96132e8c6fe3b9232f4f27eff522f082e48597ade4f26f0647f342
#|9c95c2c61c89db6e4762bbdb5e0162802b924d2fd11494ea45895d799bf155c5617fdc61b213059aed2e931fb494eeb8
#|6857b42c4c7a9bec3e210eca7adb78d4fd78cd681851eaf388ac67c8e06ee1e42ea6f4e0299dce09daed247fd8a182ed
#|96cf6d3cd193d67f9d45be9cfd651fcefe42a7ce9315cd28a1cc498796dccc5309049960959b07faa9804da13b8836ce
#|67e71a6b2193dc0efa13a3af78c641e0cabd7ee622678482b00329a866d79744451733bd82aeab5955d6eee423c33877
#|ff3654b753e6311111a8a124ab79330c144d8e39b63ce54d124b70b2e87bb847dccd69e78a5c0b1d1fe54da6db5196ae
#|c9f60542ab24e5935a49cf2bb4832fb91535175d5319744247f0f23b86e0845e26528c30aa7b7639db5026daca8a4cfa
#|e9f75c47c71bbee750a9ae77f215290ea4400df071c25a29f79bb9b8566ac94eb9f5e49738ea787064d0941ff461b0ae
#|32389ae8432737720cde0e38f75a2e03e63159f109234a54e9d9b5b3d974eba168b4a6a5c5400b7942f97f1545b94b5e
#|98a85c1b61dc1d31468ce7ef77dcaab1c729fb52cda6b38fd3b6ccb9e413e42185487455dc4d0adffd07fff2d0ec5b8b
#|bd217f76e896135644752a068113d042c147926e0d84a82b46f8067e1c95c988b22adcc5f25c83791035b991ced564a2
#|4dd1d187c5a7de11a911d2d76edcc258cf67fcfca16010b25259dfc3c617aae001c1919e11c4c2081d194d6bbb650ae2
#|a15b76b56e0f5ef67f445c36af75ad6f56369b1477135cf7d623182f7f028c7503584ec89568b04d5e4511c4674627e2
#|3270a228d4330a554ec8439b8c49e9b7710668e71984004bda8ae19f2ed1991f0f9c336ae3190e85b18c6dda8a4140cb
#|b0cf3b4c3b162b2e802e06114bbad0e7ab24a04f61b34c214fd06150124b0af258579298c0a4cbd7104929f5b252daf8
#|f2e59c66bd1bea91b65d4ce31739e1a0c001588370eee7539bd991e9b9e0ec5de2984ec82d85f98c2be85fc5165ec95a
#|6c30a062715e2c87557cbc4b134e1bc3a4e7bac809fbbae8c673fb87e577f059ba2ac31507926c63478b63d2d89baa1c
#|832b09d564b81365b82567b819c312dac214f023a04bf7d9d80e2b999f055ff8c86b5c655bd979c5e033b2dd3e834e0a
#|4ed16539691b57b790a1627ee2e0f5dc9cdaf8e9aad9f87237fcbc92b56b481ef30e3eb5dccd5b5a1732bc2e6e69d8e4
#|60f933f2f1bb4c321476d245a473094b53ccacde35d81818339d1acf14dde6841a0fc3578a2ca74ae19ff5bc03c87ab8
#|bb9f8d5cc546fa51b8a383fdcc3bc6831239ccb7085f1c198ef02afb8478453f6f7402225d7c0a8479a3139e1a048243
#|1010ef32d1874f400e3085f1f043192395d00e205ce9e61dfc3562f0f4ad283a7d8e47a7f95a748255bf62276d8348e5
#|847a8428f4223715119adab4b8040bdbb87ce8f25524cfdb332067a68e7ac71c94c6cba71bcf550fe305d39c50faf8c8
#|ec369f98e3240e564a52c3693723af057bd8aca76f94c87062b265a59868983798156de82928734186022929694bcc1a
#|b35544aaa2d2bb4fcb5398d55516f17671262f72c253e812c858d290a4f7f2006a95f2a6dc54def03c02a7984b0c49a4
#|0b659c45e5e14997f2b0796379388b2174cf7825563517be40ab46567a075f783ddbeb062798ad42e98f029cb49685fd
#|fd5c7455bc5fcdb8a5c46b195cef1814aaf05f2f98770399d0f65a8ed9cfd9033fa59dfd2890dec1b9125b2b87cda00c
#|0e82bd8381926daf34d5bac3512876152a14ebe5aa0997881b50e0edc219d0c953d09dc85a16baa5948510ab376835a1
#|b1206c43075c4510579a1b42a05602af720fead2aa4d0874a2fe79cda28b88ebc0f842d15538fe1a84a057985d68a3f9
#|bc72169fd0b98f1fa18b48950f2e7e9492fb3e5eb0e925b75e05e925901814a9addae1d2d62c7cbc4644ccbe56c8f233
#|dc08319ac24c1777220a3f676d1b2b5d00e0f355be7c39179462849b2de3e1a6ac18fe39eb2ce3c8601bcfe098c9cb9b
#|2ed95aba4ceedc0566e604a118963c832b7c27a4acd08f9337bbe47abb5e3327fdbad7c573e82a52fa45af8b48b73ce5
#|8aa7dcefe25fee949b5d978948c49d2eef5c8e242ea57e182bd70f7a70ab97839b2404372f8495bc8a9ecf63da7da67b
#|ae5e120467e4bbeb310dd715b8a85024200ebe0655d46dc855f19de535864043ee7487fc90f7d7f0ce6b3c788a5b409b
#|1356b35732841f0a153b61a74d8b27e2c1a10b6ddd851ca7cd31dda41ca936aee2fb82a8c51d50d8e43236129d62c6a2
#|85781568f673f8c5c3c96b5f5c45854950780d6dbddf912e8322d1c0ec1292f7af8b1c894835df05eead98e7154e30b8
#|1519de1ad9f53ee71aae36b43fdd09c7e793b0eca1f043d979eb990daf614abfde09752de8d085f773e66110c637b36c
#|482df9f32c002ee795f3af4ca2d60bb0e55a56c29e22063f6faadc5ee455c1950e2ac2dd30b6dccf477ec8f3e3b52494
#|9838a0b8cdd1762e5f7b3f7749a1fa7a27f43be506f7394b2121d50cfc45743ce77c95f04d271fe8602ffd796a95e95e
#|00017f15571fc07e9e089e41be9fe18f127770db5ba25d902fe217cc6a3e1211363362d609675731d135b2f645d60a98
#|87fa4be5a9a57c89028d4c298d1c66f0c146c6792302f8bc1b6142e7450b03cbe48d9659187891015df8006b5fe4b042
#|eeafe16880f9a27ddfa5f6535fe5a85b172b2ebc57cc250f58e82ce5d2d6e903ac40c281cfd5b210e6453263dc348e52
#|629eeb522780a5248425ac5d46f223cb64e4b91696e8d45a8b7c8cbab3f173b7c6806eabfaaa6bb511d8688dc523e6a2
#|cfbb358f68e20e05b0ce0fda7fa10b1df2159f7cc90f4ebac6c9237c9cf781c25aa6d0464667096b9b90eb89a9bbe339
#|acc25e93b624c2c167f0fe0c7eae8d8cbd190c6d069a82bed0e0c790a2a17f37d78e38dd125986779bd86894cf3e1749
#|9886cd3a66334b38dce0e7fb945a3b5a5eede4f76a42225d8b18c0236b65a12d9191672015e01defd624bf168dcf90d7
#|aee5e3c6b8b712f5f5a0171d6697d9c3dd3c0bfe96d8f16a5991f18a1ea4d71eaf56200a2b8821024447aa65764c80f1
#|2c3a2d232104d1c9cf7f76caabc617199d74212f8b084af2be7ab8986b07201e9d1f71720423a1c5e11f112685ffae19
#|1500a03d202b9116e7a2bf8651131a9ccf3b0260f90a464a0cfe3503dd2a1456e7f3137dc79eee1fb0b8c64ad93b8c35
#|c3bf30ca4acd402bdb156cf667ac9482feed7e505901c2e79c6015f4bfede409d2857fefabe360ba98551ade15ca10e1
#|d7a2680f47fea356fc089980005f2c54a8d852a470b45e34dbcb93081e7f80a84b80ec5a34de1be9e9116589c2ea3c53
#|5c5a66712b7d7913a72096e30aa4dd527e88c2036faa0f4a92740ce584927915c90852bdda197bd111b64496679bfde2
#|0ac51785ef208b7d917d82467a19dceb48d5f2d2425562a7f6d968578aad2cec94cbc255fcb353a67fe9a0036f743588
#|f7d50ba18281d7980a676875a3708a39bee423ab79f07c809b6ea75dcec65cd669e2139bbd5e750f61c91d3d8e1da457
#|aeb79b8aa9b7efe78108e02ffc001ee069e52e3ff08b07e4a4a35becdd91dab4952e004d96f18b7deb123ab531c685ab
#|d742bcdd74553196d320b16b89144c7a65ab8b4eaf024754652fa2480eb3df418912ecf63bc86e2f2e0feaed157e98d1
#|6855bf94f721c1e1bc4c9121b57d47ae40bec45de32f1ccead9f4f1c0f14bae4dee5483bae616814d6732ffb238b9f4a
#|329d87ca95799a165644de7c9746de7921be2d66fd15acbf3286eb19fd6ea929831b8303de6e29ba58cdd54e77ad569d
#|16bcf5d7b15b152e983b4da5725d31473386af462d8c749acae382213a3afb9fb79707e3d6380c3615f3ec0087a24023
#|4c1defd73aa176e07305efd43952b5a3f475c63a4d83fadd59200b63588ada4ebb546b1d83d0744ce568f18503e6b736
#|c616424497f2b782b53caeae8ddc02ab1846d6b278db69d2efdd762b555e1ae9278cb46b55257e1988238ab94c65a0a9
#|bbf90513ab5e492be221625ee45b8471af5e348eeb5bdaaf25171c54973a3b9e5c88c729f6ec239cf7fd292e64f19660
#|72c36dd5c3bdfbf8f3e81d890117d46cf5f0a8b8fabcb0515d0c0c89b5570f29e660dcb07aa889579b668b1266b17015
#|ff79f37814162246740a73501b132ec08030fe8352301405f5f2e73516555e3544fe98a87bb82149b51fec3a3f0e5af5
#|a0894420943c6503ba0400f7137bb8a0ae2a49bd9dc8e17d74b4eac49d3f40acce39bfba1ecc16738662c7829fd5f1ee
#|9583a49340f2049dbce0254fd0c91374520a264fd0c91374f2049dbc49264fd089ba9327e8e4093a79824e4ac7e4093a
#|797a4de4903c41274fd0c913f407ef095afcd0ba0ef5e15319890375919f452daf2b697941b8cdf239f8839f8755a5e1
#|ebb034f23302b9e493466839fec2d5f6b5f1b92a8df98b9d21b3ea384b56c433e9db0a59f220fd7708970cd26e87ca08
#|4b5b6833bcc1fb4284a08a8aa5c0497d3131709061f63d8c572b62600e490a3b9fd1a9eebc04a512e2495d49893566da
#|d5f57b9bc950eb86136e2be43bf5919f36a1d5a34f5b1f2fb9cdc4d26d32283cd49b04759b4676f0fe3ee4ce3e98b264
#|4872415d91a75b5d7c7c1872977fcf03efd224f00e2ef00ede2f969e9712fd3d2fb9075f6fc7b1e438688337e3920578
#|deae2aa5e5cda5c5202c2d26b64c2d92fed24283117e1187b2b2b6585114e5bf36212c2de6ec3185b334868e8c4b069f
#|4c07739faa2bd211067f615fad19c3d24246a58b25221ad4c5880f110a5a6ae7edc28f3c46f6567350fa36fb8cae22ea
#|2caf7c31a35cc922b2794d9d2cb1ba4851d88e5072655b5792ca2826409dbc2ac2e406ff7a9c3c41274fd0c91374f204
#|9d3c41274fd0c91374f2049d3c41274fd0c91374f2049d04dee4093a79824e9ea09327e8e4093a79824e9ea09327e8e4
#|097a304fd06d838625ef35852543b1767921cce5919f45edb87ce80e789b1d7fcd300870c950184c51d496c498bdadc8
#|854b22c775452fb7af5da2f597a0cf25e7d1a4635af29098715136bc64a8ed76c979b1bd8208b7c55b12dfd896dba5ba
#|64486d2cce92c1d8c98510af965cc0d1694931d48a0d4a4b222d277e70587ede63c270078425c39fb6960c91312c1986
#|34b45c83b6c8cf887014d34e6eb3849135838b39cb0797bfa2972f8f81bc1ca972b965b6cd22cfe5b1375a5efc19237c
#|f0363bfe9a21f5f12583a88d8bda25428940e1363be5e531765c627281e8c0bbdcf469247edbb005b125e725c40d49c9
#|7d7eeaed982587112d3e42b159fe366dc912464df96f8ecb4c98362d1845b70611c79d35fc5f0d4beaede1aeb7874498
#|c3544c62212c8994c0d0defde3e8b7ca299ddaf2240cc62ea74bf0a3686947185204934b4c659551d4fa886ec6b7f1fe
#|6d6864098fa8050f55aca75ce418eaede1abe76dd5e312fb296095185962af846db783f886679bc2c144f4cf10f24f6e
#|d00af8272f687fcde00c6fcfb07f833b8fe3e6c7f1a002cffbd2676365d0aef5c2cf3d1561e74d8e8019d0610b6fdfd5
#|788ec37f275f72cec47c9c839b4f5db2b83c15d6f2ce391091d27aea2e05b7a0236f73dec44200c087560804236f41fd
#|b7e4e5ba52ce980ce90c22253ecf782a2731c5b54526abcf6e612aa632847e971b766cbc01ac65eadbc1fa6f10ab8508
#|1bc6b6aa1ce14ff292374c7e61f3889e7487d123ce21e46cc347f27de77f7487834f1eaa0831cfc9def70738b51bb6f0
#|798eedf298b651690eab2c017cda56beec0bfc3735b44d8c6053a5812cf429f219d69e2601b52d1e994c7e443f01fe81
#|b50bc84d67642673076f16a4242893e4f06b384e2aee19dbd9f2c7189a901b74e8413acb020a00bba6a4682b489d96e9
#|9cf6029c26864971b22fa4d632979fe08feddbf969c03c8718800e6d291ca990842968ae716bde1491530e9befcad6b8
#|737fce18b8deb1389a1263c991996f88a8e5aa218bb6eeae8f88a9373982c20c0ee0f438467f7c47f36eead4adbb4651
#|ca82254aff1d4b827897052bda6f7db8c678ae1da6f42118233b379f31b973c1d48311ce58a2d3bb248c4e931a266ce1
#|833a3581b683219ce598fecb8bc80f2bc9f7c652046fe787dfb504a53f116b668c4e58f7b986d0772e32991ae2a496d4
#|6e280b33dab942194d24683dbc1bb3d8e57ec7af794cfbb51d6d52f647bf6652fdb5c9b444c03766ae95be356dbd13c9
#|70f4148540adac43f3d47d6e887f96dbcf1bb6428506fc8f749ce3d1fe9c9b3f97c0fc8563494331cb1b5f55e85b489b
#|ed656a7d72ce529c74bb052a937710e7dd6ed8a1610197256f30b4b7b59ae40f850a12c5ad006d9ba5088953e6d92ad2
#|fb7899711faa3794dd418fff46d2a08ed20a89a85a71a80b4530aaff8c5728e22ab1a81251a90ccf435918a123bd1a3c
#|5b523518117575dd198b7ce16e67d92aea1a95bb66065b78526ec5a4e8d45b0c99d64beff8120238ace14e118f997fe2
#|f4f5a9b52cb6d3fa877636b1cf77d88860c948f00cdf912e798b0f9e63a7ebfbf4244813e73c83844f3364b144aa4239
#|11e86363b65d79de74a559fdb27356d666a76bbde6484ab7dc6e6cc609b9008c132e2c11d1c678553913c3387f8df0ff
#|644a0de6f43adaa7ed695492fdd10d30bbfd6004c2f2db6c3be88878becd671d08e99e1a250a5e42cfc8f8ffe44a92a4
#|e272763d79967b68a7ab92129aa5e16be7e894482eeff2a4e3ee7a724aee26b1a3b89840490f7a7f83e4a9e102e39c1b
#|169f70e42d48806fb1f60c6f15bb3ae3198460bb629f91a78435feda544c92df2cd882f0051d61c0540e5bd8ee3bd020
#|797a0cedf47dba47ac828bd55b5a18ff133795772d51971eededc8b06c2cb6cfd8ebe4fbd8a54c54c8115778ec11a28a
#|fbc75ccef81e15e1593813e92e1c9da480c3a050f4820283f6fbfe35b7055da30441159052f0c89f307d2f7070dafe22
#|c5fa5ede12946a418cbca1c9b9605a2c2df29c8b17797e1d1979808d1da6171b23283c280c9c8dfd26637b2cd299a134
#|7bd2959dbc4a87cbbb37e5e2b4f7382cbfdf95f069e71323c253acf5a47ddf72ad4fa6ca13e81b08c77684b37295028c
#|4daef0e155411114fdfc3fac7d43a1e392853bcbcff1c7873fc902fc134286f78723152acf82f38fd78c7a53be84629b
#|ec19e18bf13f2136de4d7e059dfc0a3af91574f22be8e457d0c9afa0935f4127bf824e7e059dfc0a3af91574f22be8e4
#|57d0c9afa0935f4127bf824eeaede457d0c9afa0935f4127bf824e7e053d6cbf826e4ce0c2805acbf81efb948d4e6da9
#|3cacf940482c810b471df1ad17dbed9ac4f0deb730c8787525ea5f5568ed95919f8991bcaf6342edf0cbf0cad8838931
#|d84e513bfc95c99ac4af873ff03616137893ec3ce44e545b4ce45c13cf1f23ee147176b9c1f24fd8df605ab8878d1765
#|99b58530233e45bf96f5f758b87aaf324b6d6c450f15915a4df5b55a5f196c94cda9b474f95fd3a3af644213601ca170
#|8d69ed35c356ba94865c825aa75a3ea70e917eaf1cfe32efbf5a3957fb41c9e6b5b1539e31d62570a1c16d65c14fc769
#|0bb086c16d1adce7e511f038fd5cef851468dbed92552ec930e862b08a771e2461a74b9bdacea78c5bc467003e1b6584
#|656879c4da8207d717ae420b15a0ab68bb84312306abcbc8da32b2c10b84839101678317e2284be867135f5282404ac3
#|b7210bcc6532dadd1acd551ccd486a193f32508bc31bc5b98ffdef7bf77158cf80da95ae5cbcb0ad90d2d7309c35ec7f
#|21ec72ad74e0f3e58339fcb90191dae0e545443fff4cc2be708a123ca29b41f588a0dde286ed0e128e63d8e4851d4ae4
#|fabe8a55ac2380eea58c504c6a9f3bf878864337ef508299b2fc3806ba4a605213ed679d9748f8a920f7f3b3af8a7d6a
#|9b885669680f6887c29f7da9cb6cdb8d6b69a0edffeb8583d91fd4747109572ef0a83dfcce2387bfec030f02405ce253
#|a1bc3d925b00ef7b07a1f3f861d7b87c953c38fa70ebbd6427ddf7fabed194ab8aecc7e9e0ef38db1ddfcfc2aadbb4b8
#|779b16f796c926bd56435e6e0a77a3bf690e778d2c9a2921ebbd8d576b4c914a39d7dd32292116bc1ca2d3464e616bf1
#|d1e92eb73c223a1943d31a143ae207a59a1b3c8103b33822e170243a77dbf3a3b2c56d723282b590ddd6a2a936d6bf8f
#|d16fe4b6f15bd639ea057d017439a9a8a79de7a985a4d48c1011c3a3f378b16818e79ca6d3fb389dfb3991650840da34
#|4ad818dec2ed4118c3169eaafe4cc2c2203a19c116d16988944fede69f6bb9f0616a0b4f436d6c8a6eba41b62b459550
#|a888f125bc4a59e5aac81b4cc8d44d1e2bb33abbad6a8a89fc865b004d105c66c181526499696a193fa658b85c46f84b
#|44df5675441c4d94047a5d443bcf3a15ab904273bfec83cfdced3b452101a2def5908775a1045b63e02db91615f8ed32
#|7e1bc7570ce93e4fb50741f36e264023b54664544be453ac65160514b6d939d9c471c0d11e213f01edb4b3a90ddcfbda
#|d1c29c37878e2f277b61a3250caa1900b546be111666a34562f079d5ccf073893cd5c669c2928ebebbc4c1f53adfa83b
#|406bd3e406e330b88993c26aa57460840a7fd2e8318d5c802202af639d7e378ccf94435a5e8a5dca0e8e16ccd0bd8e32
#|d8c0e031863f8d5cf6120b291147a8e62024fc7b36d5c6d9b87c44c8aa22618508fe5cc293b2986df624222f64cb4005
#|c5961036b42eed0aa3a4ce5596cb0bbeddc4bcb38884db367457956fcc7494bb89e8c0da8b529e524ac5c99b00e7e4ad
#|df88bcee897dc5ec86222f7a7fb648accb55ef771b2c12db244b4c1757b776adc3773a202292a9cd2a96a39beffda68c
#|53b0aaacc8bea00b615b31c5e432791c4a9a30726a668385f0a4d7a197919bd88ee232bb423eb8a88b56b04f9c6a97b3
#|50838ff680a6df2d5cbf3bf8d140983f9395d28e88ac4469f46e1684dbf9d67a9ed5350bfdf5dc7f011334b5422ef6c0
#|cbee680d18bb1fe902fa1b4cea509e35da34b67f6f324e45290a11e5322266c7655f0609506656202277f59545449eff
#|536ae4592b479eb59191c7edb9748b25f2343c145c589e4e854b8c8151b0ddce286f40e390df37b1914da6b590aa76a0
#|fe7d7c16c208cc461cd61860159cb2297b0b3efbb495e5e1f79e75c74e149d443d8f4d68934c3fbb7332be2702b7b01d
#|665b097af4f3b42719dbb89e1456d93d2f4b0f5922fac15e7b9deb43cd7e28059ee5dd350e2e1a82e083cc9d71d8dcc0
#|c3e6762fa409d50b6dbfd19005ca545c139d006e61ed6487cc2101c020854f91705ce04c643893f9a080cd244f64a29f
#|271287c2644e6141798013fc3b894ed817ed52b61c6029dbab2c1d00c699adf17f1feb37a2dde96c231fc1ccf732a014
#|66337e3ec5399ccd16d2cebd7c04964fe668e18e7e0077c2c1bda0ede55321822775424cb6ea537c70a9bc24af0e36bb
#|999f6babac3538d41cda49ab87324a60225390108210056538a6ba3733cc7bbc80132af64fb1cf3bd9f1855800625a4e
#|23535f38e5e5c52b80ee8589e827550c43980a251bb16fc4b8a22fc109f0264e0a7039e7671632e6a0f5828e305de8dc
#|c05b6cd29db24903ce8de9c0fcc048ccaad4f44895783fb7e4a2cc38dcc5276b7c32977fdecbb6109f8d5ed0a7d0c806
#|850dc372dabf9777601c0c982283340ada6d23b22ec50eb1a626cb46b88cdbdb9a62cc6f3237bc655c0820cc08c30b84
#|800caf97e4d5075a5b16c9ad2de8098935fa92a56133bb9bb5ab598b6d6c32b7b12042f2b0a9038c8f4807204600f430
#|0b66d9cb0d922ec168c12e3ef96fb0911f7a1cfccbb62398f5d20e1da7832d55f9adc57621305629fec5e93cc25d76ce
#|e98e01ff0cf0b89e1d96727588291dbe57194a438ce0cca2a4955b147e7c559237c807fcef249c15e712f44574c232d7
#|1319a08dd0d8a0e3d4016bbd50059d265683adcb83c17455d08eaa92e440e3094e73b3994bce667e379b2b1dc2c21c3e
#|5b30bb297152206f3525b5c6c88c768b3dbc47873ee18ff1d12840f2ba8f672e401353716a06babc91272c0c9bfda8b3
#|2c653cd0b560fcb77037547631a62165a3d5bef489d350234a43bd245fe1dccf809e97f657fbe1a000ba0b05310568ff
#|c10472af860c9bfe07eb6f2592458139cd665b07124807163547b63a2a256c7bb4bd1f9b1f94730e79804772630ac301
#|1f172442a15be32dbf8a57208a481b791680b328a700971991cec71f4a44a1ff2959b0f71289f29dbef4493508fd6b9c
#|3cffa2ce146e08a4e6da6b4becb0716ad110992f5ccd5af1d9c8003ee7727f998b6a06d1870ee0fcd60f31bf5f19b47f
#|c93f2754867de514505d00576175e1317578a1f474002bb59d6b352b6084b902353a72aa32989d6b8a5dc086a1509707
#|0d02f49894bce07494326dc529eef4c32c0f51510989abe59048713673a906b52baebe9c50053440fd7f7cf03f90168e
#|38e45bec93b67fa4666faacfa7a5c9d5dc5fb632992c401286f25b406f64e8be97ff8bf6bd249ff7e9e0cde521e65cd3
#|15065f6df0a01ee814092bf536686a96932742b7835ac8586a06f6cc2a28e5ca634413411b221b88113a20468a30d509
#|47a40a53bb85dd12796711b5d052f9b6a223dbae7806e344f1760e8b30abd9c1717650524351791392e67d444d9a9b7d
#|8902edcf45b16e22af2e206936a22d8ca953f080af3622578ee065db523bb7732c975cf02911cdf0ee776a2c814ec531
#|27f278f22952e0f26bbcbcacb6dd79e5ab479c4b47904ad05557bfe74eb65f72211c5dc503ce1c62b8dbde8d2eb6a1c1
#|30e7526efdbf65717e867ced0223a19814b0646004bbd2c47498e38497513885eaf3654e3ea1ebf7bbbf944720b94c64
#|f9652bd72cedafe1879ac10f3599655850e2a7645de877c0d25e1e6e89fdf2803525b2cf9cd8cf0e1157c2208a7aa190
#|f32ee649771901c12e9ee1fe6b7c90d96c4ac77a753a19093ce0331dae8516ec5cafa02262a0fac0a585bed06dd3f9e5
#|c662183fb908952de717407191846bd71c7ee7ea25ea936319bb70e17b1604a8e59aea379b4a0e45bff791229e95246b
#|21253d4f990a9b465ec900fd89bca394a993f98d03d7b150ea284a87cee5e56167163283cd2c6527bf034ffe1047f287
#|381248fe10476278c91fe2488c24f9431cc91fe248fe1047f28738923fc491fc218ee40f71247f8823f9431cc91fe248
#|fe1047f28738923fc4914002c91374f2049d3cf2244fd089e1254fd0c91374f2049d3c41274fd0895f274fd0c91374f2
#|049d3c41274fd0c91374f2049d3c41274fd0c913f4fb0b0ec800d9fc402188c07934069147231160aa5a1eac8ec7401c
#|fef70cc3c2f303a56904a0ca91641847cb719475a0489a438563b38d3d96a93d45eab4a0968be2d028c3ea18428ef6a6
#|47edac3eca11a0c5b0471b79d4743afcf98a3cfe8a86ff390bbee80fd2b4e2603e3a38228f5a283c6aa11f615a8fc61e
#|3cc0e4a36ba704338b0e9b7b8a0fb336d7b82176bcaa2e328057dbe106d3a04efc513be59223cc2039b7f1565d4cfc19
#|aaa0546c1e790f335ac12cb667e892d79ea14e49056dc998a7f60c671a7aaf54b967a8753a787ded190a5d57db07f714
#|e3531788fa048c708a88f0e70d1e2d7ec90d458e0f39031f3c2dc491e10d7205f883d8343f37d481a8842bcfa3838b2d
#|7b067767a92ee9fa39843942482c420ed583b866c6d1483543d3c1560a1e185c1d35c88224a6d994fc1e62bb74188bc9
#|f8f78e3d856e7fc5de3b86369fee29e60a33e47976385e1e5e8de7b943fbec30ac91e7c0f0705b1d7bbc3a1e1da5535d
#|a8085746228cea86425becd16efa435bcf0f95b5c77c601ca63b5df2049d3c41274fd0c91374f2049d3c41274fd0c913
#|74f2049d3c41274fd0c91374f2049d3c41274fd0c91374f2049d3c41274fd0c91374f2049d3c41274fd0c91374f2049d
#|3c41274fd0c91374f2049d3c41274fd0c91374f2049d3c41274fd0c91374f2049d3c41274fd0c91374f2049d3c41274f
#|d0c913f4fbeb09ba9990a384cca90c3bcd32ccf3c229f129fa47113e1da730b54c1a049c8c47be52190e1ee5148e6a40
#|a6fd661ec3a444e88e14a6a658cb3fbf521eb4b04b385249468ee0c865c15441fe23985766b7696ceb3ceb0b23c4d5e4
#|0660dcd1d657288b29bc4bb446a03fd7cfe31c27525fe093ef3ac7e3a95be89a82f81440d55d97ce7f526a747750dcc4
#|8bcc8a9b5be82cf3c5591cd3491d06f25a2c040c9837bc24e3a9725384a9cb569841067dc25a65537af06f568612a330
#|73670b6de9e0b3ceee508c5c9e142d9b7ae42b4c44530eb782436126b14dea7e947dd5a5db8199c148375f12f26f32e3
#|a39a286c3670ad1b00f4a7a573622a6331e097e4c14c0cbb6de656147dd29a295f0e645b191c90224f1b11b414fa3d92
#|fe844b3b60335f61e60751651e932a856ff24e207937a0d654660e4a47ed86b783b98f1ecdaa1adc66aef76cd9ed9402
#|fdcc56f789f352990cf07ef6ba3160392ff1e5ce0b2dcaeee2739a134e1d6783d9d7d82cc399541d98d3d48b82434d1c
#|19b4d9f11e9c9186cd60f0a2f0c8a9eab0e35ebc134c8e9e82b6bd4c1a14ad299537540a147369ce05576de6b15789cc
#|2226530694808c31f500fed54a037ec79ea0a5a7204f5d413b14b639043a9455ca5e70a272923d7cf3d494941d306520
#|1bd264e7aa4ae7f0b928f887ef349e424f2b82731cc1a824a14f0701273012877c9575049f354ff6343b51bc414b0771
#|5ca590494b6c1879d3593d3c66371df4668fa29f759c82084410b123d29c9ee00a265325af154c64c624a850d683adf3
#|f5c091c55a3d854dbad190bf6cc92b70162d79397feb645876982f672e50fa5734a5cfb5303cbdcc9e9459aab2e529e8
#|57a476620146a7a1afa2f890fd375720c0e9c2bce9190a956d96208fb5d98c566df3cc5ad6f9dfc6c2b28269ac4c7698
#|2a93d91d35b473920f4298dde6455562409046308ab68321037433803e4e045fe1da9cc3dba9655165de7c264348010a
#|630abe5e6f28a582b245b367fd848e517dd86be2bb95a2351ddf7fb6a7b14252c70eac1a6eb7639c59c7ed94816c7489
#|e8955f2f8a431c57275e54b82cc4f6997734c7742e168d6dbc190bc2b0122efb148d038a709428a717f3e108ebd31a49
#|3f7884ee2262e67153ff78a1488ba37d747d1ec1ccfc48d92a257773a925b71e9a043fb6eb5246e35cd951b9f5d8ae3c
#|e0c2111569a8d9426284341158320f29b4ae839151fee488446053dc305d55704797180ec5bab8d2d37281d5958731a1
#|e6f02c4078a16661cd9747d18e579fa327a24400686d469169878694a37c706e3937a454dea230b7e96a9e1f1d950150
#|d6712d75921f7650e4e37c36a0ec90cabb434c1aae6bca3f23a87da4ac669e1cc6bd8f7740ba39c9b7086b6c8a9cae39
#|2a17fc742de08c19992be85cf8e6ab5c7ba3efbc11b75ddb5537dae96c1e878b22a540522eb6ca6576eac830b64f2f0b
#|4b2952b7b36a4460ffd3d9f80e5681543634886a36b7cfa9cab6d0599a65e82e532ee9133ee8cc08faf3f9d16cf60f40
#|663fae8c2b010d7fd2ec5f8f2a3af2cd5174d63ffc3010af4353c28545b127557a3ef92ab7e763b40aade0463e323069
#|7c2f50f21714ed7a850f4b828b035b22e4a66fad3f95885a343d23f8bcb82a00813397b7b8d4970242aa40e4692a5325
#|2fe2b0883c6145a4bdd2e865b01e7940e0f385713a7225ec84891b00dc9902bde037cb9121b83b3bc1c5f9245a2b1c16
#|fb72489c539e275b9a1e668d0116475763686db6947f194cdcb4a36ecfcd0c327c56d8aa31cd09a7ee96d9ce7852bacc
#|70d750f834e60e0ae38e98638252a6e230d8ec19d24d0609a1e640d6987d3284ac2241ab433d0d2dac6db22088f13ade
#|5925c31d6c8ab61be55d0482f8ac33b16164a0da31f4eb4cecd53ac1386d9be2311ff3e0b68525880b565dec462d01b1
#|501c1819cb0e55ef14c0afe3c4a716c312f05fe5046dbda55fc73fa7b23e86a9da603429014d1caa9d7cbf89994d13a3
#|d9548cfa14ab886330c671650b21dba9f2ec5484df240b53718d8cec110adbab6417a8d31c8a8e5ce648ae84fd483811
#|f6be799af7e9ae8707eb7da65f3faec352185b19b41b35df57604c65c0cc2595e6d98df2414050d39ca055a0da0b5a8a
#|d0c5601d9715c0a59e647e8242974ce432271cdcc86195a9bf4e56d32a4d264ac7a6cd3ad3e02aa4e28c4583182e9563
#|35ac5d89e8e0b89791e39e30ef6ac71ce733f628a1b8061057a216a65feb15885721b263205e305e6564a753e295d231
#|462ab17caa16a3aa1d4b7472c2b884a353b563884eba9ceb2c537591f8d54e0862b0da12f0c5f854f4399518f6ca98ec
#|24223fc64fa67a28a668b6a4a667b45a53465312991272f5dd853dd4b25f4cd53abce3069d7ad6170875ae9aa7a6220a
#|b063155b858940ff32a0e386a2c02661cb56b654155dbdc44f43ab22d3506628ca9b5a370ab93652958a42050ff362f3
#|a0bba4d1cd9b90429bf86746ab438c4548930936a27e84708ad2631d1245934cb3c95e48d4152a170759286662178a38
#|f0e28099411d98d5bd4c2911a7a3c09b410433281f0d7959585728500fa61a9caae91a2f19eb4841cfa6bb66bb16f2d9
#|df258d5c68f5cc01eb39e7f56ef839d16381cb0dc80a0876a13592177e1a250ce29de8596d46f83b96189e524a6ec532
#|b190f1a02207db67b8dc0b24400797b192631593092053d9ce8b61f9a199b1c03e960184fab16ca49af72959c586f362
#|24a18bd5f314031dba9696bb19276429c2e98c7956e9d45910eaec9415d1ad424213b1055792f35111a800ae0fe7b3b5
#|f3b8170ba0e6049df9260ac68b5e8614e7d13689d5d9079bedc8465f6e3205ba7c28f6a46aa49ea75101ca48c18c13fe
#|b49bb5f3d10fbfa98e944234a3653a63a15b8502028ec3f5bc9e14c862392e066cd7f30ca70604a77bfca4ae7434f80c
#|9cc56547f05423996a7a1f50729c325ef0794119513e9bb812c5d6977a799c8cac2ca10b01d3985ec479b12e3216b52a
#|4a5734a2b818560a5e3b5f166904cde0d30bf0ab11ce7c64e47a54870850ede4a7366a2940bfda88fb48b517cad356f7
#|2a9f79e23cf2503f1283530bbdd8445ca38cbe6c8c1ec63799a2b6c001c47811c3a5459d768fb35dbdebec37385c4b44
#|d03732169f8e5ec9e8d12f83bc0957ad42a1e2d1a6c914362ff5d43bbb1e7e2fd8ffd5ab31f6ffb0d678019fc20847de
#|87724ea0a0181bdf9fff0f668435be52d25402c3f77fbfde5048838d4506ccc6e2636c636ce46289dfa0fd6bb93744fe
#|5bbaa5fd9fc278ebc1a495689c88d9c6d85e6f24a20cdab4d3c85b8a706166c91f264efd5ea4a1235a675f3179615f52
#|9644c2bec165de41161247860dbf3136fe2b832e718f0c1aed88a54a39524c3d73a4a44d1bed8e767e9ce295f7dacef7
#|59b87af5c2a8b71b93ec707e63f520111a07adc4c64223b60aaa11751affab5e3a3e908e9078f4079ecfe84df70d4565
#|1bff5cfb4af5be1b86825a09f28f5e629b3d12b9d01848bfe0e46180902fa682ff7a4bfbfd8e3445c7bfe0a8c8b4cd68
#|9898483485d3260a03a47406e2f3afaf3dcdf6a5e336388bfa80799af5eb5301f17eb645049c66bc51e467d8e74f189f
#|9b180f007dffd897419fc12c093bd7f291fe2205f23aeb537839574edb8fe51afaf9483fc3a7ed46fee93b6d5f400b8d
#|ca8aaf948238ed889a82f36387908619ca59a638d781245fe78a06ce41f878add12ca32dd6688778d0686ccf95492601
#|535859fd9a55633e5f4f85dc467884d19b147129aa512c997e56909fe43abe7c929bf1696ebacf939ad71dc98c23e027
#|161b164076ad301af0b585ece134b1aaec27a9c246682415bd9db03dddf07a469f020ae002a7fa46e60ebe2024b0d7d9
#|4f3bd39cddb4fdd12e5f31b9d763b8cc80669f8ac52a47a09f2d65535ee76a1536d62edb589cb0a9d87069e10e47ad76
#|cec690c7abc94e076db3bb6647c4ab8fb46661d5b74cf12a4ea4cac82ab045a77e6dad53730d6d6f75760b9c71ceb4f8
#|d1a984f8a30ffed8c4ea80acb52f68ba884e7367658dc7c96e4a4c50921a59b7287e468b383b687cb7f3a1208b39ad8a
#|490078b9e9b6fc15277915cc5cbab405b893ae50189e797052b431d8f2144e2531d3d0aeec2571d2d0c65418f94fbb61
#|c7cffe84b6ff8b0441e90d3e78da217f609d3748682da0b566d6f95facdfcde420c27bb73d98d8c2c8693e48cafe7680
#|fd5f930ab2439a30da31d65fe02d5252d8697955bfc64686691f72df97bd5dca2e628bd5a47562b60166c9c4175a7393
#|697fbcd747090afc7f66c4f7914ada2eccfd08f682d9ff0cfe92193935b3dce844673974736a99b424046a3f38c0c2a0
#|10ecc71bb2a799273ee8042d85b90cea396ce49df9accd142a47f53cfe3a374e88c0220e43e7b46cc3af73e2df467da0
#|2366fb2377afe7c83a576d882bbd0221570461762ec7c1bbbc6ee753506be808bcf27ff2f171e4bf6139003ce34ac2e9
#|e783fd6c1068eaacfee3aebccbd4b3554217afb332464445b2f7971121715304907c3f2475d7c730a91d8cd45c6e3673
#|196633426847db651c355607b35ed85fc567c7383f720e3e0ebbf78d7a3c7bd768daefbb679758d82cd7001979c71d5a
#|c0c738d7a2adc5aa6b65b16c429c4308a2347161792d5a782d2fc34452783ad71751423c3bc189b8ec142c5de2a489dd
#|1d07e3540571b27fc957959da45ac90e4a6a789d017934a833692e782c1db4e05030759a8d53c83e3269efc272a33c1b
#|6ecd4eeabb9c76a65c9f55640e0893ee0ac69d5b660229b262e1988b7393bc2ff5ec6a580598411d75230e3eda15f59a
#|bd13cabf5ceeb91f9ab48921fced04622c065e483b7870931877d2d059653a82ebaca09f6f66c3080c8377e51a36320a
#|4d695e698c980242fb96ac44c56c14bba291ffc74829df96cde65f1cb28b3c2d0adaeca867211c3d3922af85e00a262f
#|a1ed31d61e8f77efc0e5071e8125af23564ff33cdb8f0ab082377adb757e2499263eb37daf88880dbeb0d15227373b85
#|9f179411fca97015141565b3716d0c5ef0639961211932721ab03465424bfcdabe9b8bf1b8c664b7a694b39aa660848c
#|7ab4df52730eb02c20aa0531b591a175234df53c9e05b6c9cc369a8f56099e535191a76f6cb91e6128dac1c76bf47b2b
#|086ad2ad0e0ca6b25707cc3fbe1fae27ce888e16f7eaef79e587b30fe1c853d6374d3039a5eff2bd7b0fb68e9a02eedc
#|33ead4777976065193db9f12a20eb376aa428c9c65aeb18a7b075d721df9306d73bbae10fe0bde4d9cd7af4de5e303f6
#|203dccead7f3663ef263d67f9d758e3b6a446d96e947d4f303f67abed929e259091bbf4e47d4c3463ac2deda51ee10ab
#|323c4e02b774a4d1cbe23255185e40309d674cf0ff69b772813fe5fb93dc7e54d3c24291ac8374131b32b1310fa15600
#|ddab3a25210000e7b4b32f159781fe62d816509d2a65557e5f3f3f0219c1883c80561db2d3341e365ac28b1ec929c737
#|6e71dabe45a618d1c51157bf05adbf78c5656268e1907d49353c87fa447905edd7ecedf598f6e697682d6297c7642319
#|3079c4f8944132c2237c67bcd19b842b1dd2644e0fb5af82ec1b69d80b2c93ce6253111c1ef2832587900dd33ebd40c1
#|6030eb874406f8599ea89076017cece002f90946e7e1512e50ab15641db277f768e8eccf5d3cceb9ec10438e79529ba1
#|6204ba7049b92ae47e7ec601bb010b2270d801ce303e543587f11c22b8b5053d2ad89ad1370735f9b8bf38643a824086
#|8ef3d4b87e7e84fea0666888b6649b234f9ee0530acf6807cfb0c145a90e63b8ebb708aa5f1bd99f1bad2ce9e692e9e7
#|c2ef47f1ea697bbc32c68dac333522fcea0ad57dad3f76801208037e81e8248a1c4c73098b4eab52e18932a650fc7ae4
#|6143a3f5f36d049a7e968884259db150d0cb67b7d8e131932a4caddf94026c892c661e2f88d66f0f1d8ade8d46752015
#|b585ed2c61aaf2c3a0210248a67c58d29091da6996054e23566924c71b09957dc1278b72f7d04e5947ab40a6c945e7ea
#|a9942374fa0cf6083f2f816ee1b9ad9742e719c4035d787851439c4aecb49667f570a4233cc323db63e5e6e5d1659e38
#|0bf66be7c90ea5e4e807617251bc2168320804eb1bfc117fbe8e8a87d7ed9e1b515ee6fdc50f4d37e3cbc8be7452815f
#|54ed3a2057fb8a4950031be0e39994b42f644f4018604f28d039ed4805c6696e8a0ff54db03a4285c6aa2ff139917c5f
#|2f0bbfe0a3aa46ae7cacc2f4a39c1107a82ff8d208fd0c4a3239f574a3ed4e6b265d50c5d81eda5351a1155798987960
#|e3d4ed358f6184624a6e7aa26be5927b3cff41c2805c01f6a3d2f709d35e8ff4a50a4ab827f72163e2c88e6cc5218bee
#|f5ef8e53c215a91a9767e59266c36c9e22a7724ff6330e45e9d5cf8b962eb40b4c75174a0494722d1220fc57837f76f2
#|85318533bca3c8ed740ce3c438dd9cb1d37ce434db2bbc2f14995eab538622d0560be1207f20950ff5a55df46a53eafd
#|0e42ee21d4023c911ab2a4f9a3be51455d7e317459ea87679817472caf4e59235258338c0cda765e3fb417ba25e970da
#|2fe54a0bc7d1af544ae5197134f66b81a9c29530e0a389fb54bf85137cb47e549ff7cb02efb7179cfde85099180629ae
#|5d19c4c9c15b3cbdb60ffeab1913d131e402220c3e63a9defb59f0c1e1c5a688d72d05cf6ba9bc7c32c5bc9640167072
#|f5ca16851f49fc41bd8dd4a6885e41e11838a0c5c04c64799c41bacea02b6d46ce74d5ec3f64d3965ecd6e72c6d5b2fe
#|4b8e81193ad2cde27fb7363bc0b31ede42bc121f926f76f002602c394ecbdeeab67e5a59fb442ad4c800ff94227fa9cf
#|53060af4b03e4b137e71f1e1b4a91a373e85e9f56df28738923fc491fcffcbc91fe248fe1047f28738923fc491fc218e
#|e40f71247f8823f9431cc91fe248fe1047f28738923fc4915c52923fc491fc218ee40f71247fe022f9431cc91fe218a6
#|3fc481ff50fc7462fd1bf2f161fa795fbe6e28b69e2ec33e6dc408fb8642621f544884539a55af1b9c49eb667ce0036a
#|c6fb0acd9ee773ad7befbc637af17c1615ee3e598c9dac1b4eb9c5c45f37682d0c7e9775a57a7d348c7454cc7585365d
#|67527a41bdef4b32d7072b079550dec4c4df570ce57d45f2b02f1e4e04c464fe802557ee1bc4e0be785bdbc4b8ef03ea
#|89497198a8209161228a4414efeb33ee2bfe5256ecd4bea110f23e0be7f8929818f08503139dc223e7f9e63ed2299d5a
#|625a11d0c67e25759313741458ce3b0738da7219a18aaf1ac13a4084f6dbf9bf31ba9cff048bc206f60f322ee7533008
#|9d46fe191261403bfbcb829642552a987ad8214fb941bf2a158ec3146d1f361da1ca95f85f8346dad8a30a8c3f27238b
#|83d31118540e5ec50e284e8db7037cb1dd875c89ec0679478095ac7d8db597db25bc8777bad06c41fc6235b89c9de255
#|d6798821b73358ce606f597e1c0e4bc14613088a7d1551506589a97686463baf32b207f84d906af6009f7a8cc973b9ac
#|26a0b087b594abcb198c60c63002c14ace3f056a3fbf629d7d9a4edbd849ab1d837060509195fe0970808f887603b26a
#|6cd29f74c8a36c049b741b9f12260d2ad840c2fe7437e83fc7c7dbf8f8066e5705bdcfe87a1bd8c20fbb2129b10b8cb4
#|23363003554cbcf0af09071cf24f0cd359dbc5c6f770b42e0d0d30f770ce3fccec702bd3549b9b572235c2ad5c7dc0b9
#|1255aa90eaabf9c12935f8d769c5381cbc8d8dbf4aa4592aff46860023cf3136dad8a90168ff39d6d9c7f455cdf458cd
#|97ac24666ed57f7639a5fe13ccd3f98ef808584d429882b7463ed5cea40ac6402d2aec3367799e77da59d0cb0ff230fb
#|791e4bab9d30967e9e4f29e3d88cc150f704ff0f7e68c06ddc7adb981e3126f0f3431ec0db9c3cc0e701d63fe09a033e
#|66063ce5084f1018e81474bee806a41ee5470b96a4026a8aaf41a72a65c82c38ad5431525fe408a1e278ff51d67f9ec5
#|16902d5df2491ea99e679f9f4d91c90cf3610ed09f960a567d8184bbd3f621244cb1c588545e50785f9dd59b90a6c4e9
#|46a4f23855280e57bb52dac2f9b1da35245325bb09643daf01f26ba6b46b4356303f69ca9562eb36398f87f68cb21285
#|cf897e59106da827d6bbe4b3ae84b386480269679f8fc5ab19da592b12d674dea1838f459e652d9ba5708eb1bd868d03
#|7e3be7a1cdb58af793bc5a789ef3fc18faa46c7c928429b591b1f43c5f0b276d67cac54258cb0b9530a13801423b5b88
#|cf0e32bfdc092b169c2295e2a4ca351427a26ac295894861d125d672a2d624cb51128741ca73b55690009d114ebe56c1
#|27bd89cf8a85af222d543b61071044ed01aeb1877d42d5f130cf294abdf12bdec1cc40cc6f972b07fc299282e041d4c6
#|d8b3a8c1d4bb857db02d5e2d5aef863ce0dab5cd84af3bda8791a3ed37799930306ce1e0380a631b64ff026faa77a5b2
#|5077b4080a949346e6e66b99bbade5be46977cc80d1334f481e736372cb1a0df68a78c05025ed38e7cb0cdc93ba01072
#|97a56e1795e401a7c07500df1ada59fb03b6a48b8455073dce4ae6622b4918431487557c966e44eb871f33e4d7d827cd
#|14d0a1084ac9add8ccf778c97d394b67d0d9c3da2e5472ef2d0b3f0f987cbcd131cb41bfcbe89f500bbdc68934f27345
#|5f91aa153a6e800fab3050b661b08a8bb14b13e31e444af22f7ebb0119da12c14348800256a2ab4a57e455657a6cd161
#|b46a5e46b6710a7b18fd7a74efc397becfbbf9180bde31c2c48f7edd6b4359f500ead0d95f3152e0c58f592e7aed72de
#|c7b73ce58aa7dcefb0c4da91c6f1e5ae5abbd91d305debaaed773aaad3e5aee18e4c0320be20ef7378782c0ba84178dc
#|c712caafd8715ee5cb5f6500cb5f655370e95889aede70ae7d8c31da3ec42cf0210eb65b92b8bb5139e3bcd6ced0da39
#|da53f21642e99f670c8b112593e2b2e1806b48a6f9989f0a67d730d155f1180b616a8f9bcfa797b3032a2acefb455920
#|ba7d7296c73ac59fd838953ef802d8f301868f138db0c96aa7408a01755473b36c44c5005d55cf13cd536e9868f6c11d
#|d90def9e41550f97534e1fb66ee39a529e4a6e623ed22eded9f88505587d8c854198c5d5e934ded9c33c0ef32c007401
#|46f82b120a195744c0aae0561754bbe6cb509d828f877719362eda871ca912dec3da9596e79a2ab88209d1b986a0da8e
#|1e85a6a10740d0f21e3ebbd409f2d743ec6af633d601870ac24b2a68e18a0dd6f88ac52c4730e487f54164b4383b2b09
#|31f43bf98c5f20f291f90d910ed2bd7e853c54b176e5094b097af0e050c5b4dcc81194772d312208564319e398ab565b
#|6cc415ac1a3653f9879ac778659bfc0a3af91574f2df82935f4127bf824e7e059dfc0a3af9157492dd925f4127bf824e
#|7e059db85812e51248649888221145f22be804925f4127bf821e2698e791955ed0ce73c97cd6cef3acb052eb88cff9ac
#|6dcd2ee84244562298873a756975904297e0a15406e6bb6ceb92607a8a34031119a6a783b6cbcbb702e05350989a5269
#|cea9083bc75d2e138ce00d014c4d1b06b7952ac038c83a661cb438fb46e06c282487681e8cf656e3ac36929a1f497f9e
#|b055d311fa1a6661221b18e6756eaa8beba5588f9854b15018ccaf5d923d756b43f649da1feb8daed97bb357f3777470
#|e6fe3e984d2dc8d24eda9f462d795ccbe12e4601a09977ead3d248371f07e39ce8966d936df86dd760c3c78bb4e1dcb8
#|4fcfe386dab2bb81ca61cd248360b7796adc9867974f97264cc051108c425e899418ad8208c36b96395c1949aad2bfd9
#|46a40eb9b07e04857220c09a11f0d9cddb2e087d28bc8082b669516e1b6f2918c35db35728dc0d0e1a2a17e9916a9b3d
#|64c58f572b4d9d8238f32df40b46a78f3ace60a293a0bcd2643f11416952c7c2824149102733a78ae5108b2e9f45dc9a
#|e76ecc4da206339f653d6873a3afa79d912917c62934a5a48c363157a127cde3b67cea59f29d3bbc000c63b6dd913d61
#|9fe6e254c070ea62d776906d16af893aa309aa2abd38140a6e77dcbeea380bf8c78db31566fa378e2435635ba9ae1568
#|76c9ac944b3b277815d4c4069b99241795b734b3b0d01c38efeea06dd945db53557d627ce48d6457ee6188120759a765
#|ac4bdb53e48645e53ba7b20aea1b951e6db7f38aa5a8122b1a4df437209c2e6d49f4727d1646e09352eea95c4847c491
#|9b1982915b9161457a9daf111461d678908f96e591c51428714adf4dc2f6e654465963a5fb6c542d6a729cf8b5ebd454
#|1e52577bd0a198c73dd6bac4bfbc27e6ee624add45f4e5b5a36b5e1038e4f22f475390f6f5a44d7fcdda49a30fd23680
#|94f5b03058de370d8f889342dfccb9bddad7ebf66dc527d3e3f85323b83ef28e50f0125104a4cd34572a5ba449cda83b
#|0b52db560c87dff0762bd5948e19f38a34737f4e3d142c2c8b25a5380a55aa9d9ac35fd267291d8079ac5dcf3b71a4b4
#|4d2e0c602358bbcdb4102314bcf2ccb74cc5bfee0dfea2b7d2c498b1de4eb734c4bcdcadb45feba04336b7ea773adb49
#|c1ece723935819294ce3f20da51693ba1c3cef886e9cf335a3c5ab9432f22fcac8a94953a811461f5c3fda7a13e6062d
#|626cb3d0dc86088247844cf2ce6acf2d5875afb4d7c693ea435174d9ad6b9ebd202ffae5013aac1df52167689f1d66d7
#|b460229b64ccc0869fbc42f4b37f99d379dec0840cdcae731d71199930cd339eba296de6f6239c136cc61be4cbcb063e
#|b8a1504e39ced31c85a0daf18a7bec9ac7acb759bb71379beeda14c8c1278c4af12e1d653c6c17dfa2b2728a122236c8
#|1990f6dd8eeb4756b1cb3e8ff075c824565606edceec2ccc0f880b8e0023b9f23be1ca7f939cf8a26d497c667fe9e191
#|8af2166c0375f1ca80fcc1d3a4efd53efcfc8b0def0a6fa1316ca6c6943d4b6e1652a2f0bc23c12197f75dd4e7237b52
#|2a3e85a3249cd589944cc1c8c0cfe5e56fe2e51c19f37f4c2318b175b107c70bfb594b617c2aec50f839ef885980d12d
#|a30f892d94bd0ac98776fa65def6945bf14f12465c863d15ea08907d8b7528f15f44f3ef87080579a6f075b718bd5b70
#|eea949853885b4a09e8b8d9f63ab1478cc27afa4342d5bec1006dfb4e01c439f60875859309227c5ecf3ab314cfa0f46
#|938e3466dd924b33639b0de75e6811e3b9ec35878cecd9b67025bb3d8aec964ae3eb9addea7618658468d3af5bccef15
#|0b57118637ed23ac93b25bb86675b774f8cfbba51b9b626978f62522b16db3b1a3a6b8d7ba68971a30f1be9161d61863
#|f1926864da198f44f7864b065cc9dabd830b009fb234004b9824b31fdff53c573dedb47e3368df44f1ea97ae07b67aeb
#|cbc1bfaa2c6c239322ee84eb59982d1b979b8c8f76ea37de638899ffc95ae0e717858e1c7022fbe92da93e2149b0d208
#|0a3f674077993ddaa59d779c70042ce41037156af907bdeb317b0a1b94f2c2ff2b3fa86f4447de2581a0846f8a294a7c
#|e1f822f2a358788cb77b46e63f5f2c63a42ac2cf434c3ec23c8eb985d3ee5bdc808ff9c82c652f16018162bec5b57f0e
#|f5853d1c2cab08faa9606b00ca217480c9007c3ec2e97fd535c4de605fd7ccbcea9bdad1c85515b6a9bcbfcbe0758c84
#|4319a3d3d7e3a5a1a3f6340423e70a152a4a95e237fab84a8988f0451527455526b82c899b0b220b9208e66d0bbd5b2b
#|f42973d561aa3768f037a7ef220b092c84017b7936e0e707837f9cbd9c9c61fd3b52ec3315f45ff283b69f854ada3fc3
#|8dc196f76b164dc4f47ff48910d9fb510a075e3a42feae83763a2eca8e4a95d1ce5cb6231d87dd0156704e68fb0b94e5
#|692797aa82fedc724b155d11f6a90b5f5b1eae35cae1f611f9e514c82fcb6e4b059d77fc70e4900cb9ecd496893e9600
#|16e6b2545e62eea2d974df5bdc2961319faab88cdc05fd9a9b1a7eb9c8b0bca6e5e251e46ec53b6cae7128865314f488
#|332eaa330bd6e72684cb9e8a5531024bc7e295dccf6b555044bdfdfc20eaed7edea740430ddd1a7f8afe1fd8e731ee20
#|a062ec20c79855bf1579d53a490a2834e27676c65513df9f494087c2a3e56127905bb95435a999511bfcba13aa1eca2a
#|c03946c2ce51de39c90502f5766e645a58546d4ab2a87e9fb4dee81d42f95798e5d7f9e05ba8ff3ccbb946bb55961ba3
#|bdd1ec61eae7acfd195904837b2bca801a062ab18e85bb0fd9e97fd5b4e3f3725121a6848dc1e71f48984c75b3f9bf5d
#|c96c20b80938263a2c61952d6ab005376b58f3f353145ec9e620a6f913533f8fcc8ccae03139a62dfc7896a2fdd40f2e
#|7703848c6d716bae2b83f0f50bbee41063bb66c4e834bf4a444495b7226f555f77a3a6ce70f9531ddd53d69737181643
#|f6a1784283c98025b1e20affabfc8e292abdaff3b807ed51517a99b8fad785458441a51278ae2ceecb83310c4efaacab
#|d77b6fc50b83ef1273099a9bf269c0f985ccf0df951982f680edde6a2a8c1fc956626e2b1ef704ce4b44e213c6673a0f
#|89a2b4e08b8d2e34dbdd397e8e081dad2c9fac7fc1c38bc24c3e3238f964f745cf17b35793ef9f43f83fedab7c8798eb
#|c07ddaa10e566595fca8085fac150847fd60f68ba43522b91c8b5d55be89920516e0d7450621d2ed8376de34113cc663
#|e3a84b5da174b1fb9f78d8144bc23444aba3caef57a78980762f689b1c8207e3002cc4fd76a7440ab453320383d99ab6
#|e4be1cec4e5b0a8b2bc30e854e8f4c659ff06edf8ea0646ee9c2602f064d4efe7303fa34403af8858c20551bb9c57484
#|7c9af1f99a430ea40350f1e553d4ca2215305d1e991ecf24aa07872638a935e18bd9e991568179a6d069daf780893e1d
#|6cf2a2786e8ab646de9e7686dda4c592f6143251d98c3741bf8c77849d97c69e23c169de82257f1d4dd9ecf640a43d80
#|c6a38d7030e6575d55a2e189a9266d89ce2d36b619e8e054f28aa56df2e29a99625d4168728a53df51276cfb3edbb0c1
#|14eee88831dc6de00011e935dedf608c5d9adea7a313893e88223a5ee1593d5ed176ef845d58ecddf122d5d046a77685
#|4f36bb418b4e30dee915884bd38b0f4ad32da622eca47c3ab1a539c8719bb0c68b34aa263920d0cf4db42d0fc7f1ec26
#|112b62e411c52aaae3e5afd292577ca51708c29654d514496d897dd341a6a1f2297b4b286f667b3d47d97f127567f534
#|8c9b426e7fc1bd7aef6ca72775b54fb3cc517625995a4e165c1650ee646405e508b29b18cda3cc24a6a427a42ef3efda
#|ebc32725bb89478fa9e579863b1908ce81e627fa1a9656e6d31cde5d6c0a83001419225bf508b2be929c8ecd304cc519
#|a45b54f45db185330c389b18c19fee75697f7da5a402f16b904da8afd004c529e562815af17c158ad59a5bb5bf178137
#|6659a8d784b682b0846ab029f252b309e9abd3a23b91438fb2ce5ef217463430834e1e4537716300d88462ec0634853b
#|9b6443da64da6513db82fa6913abe58ef2f18a1bb3b46de6537ade7f97908e86064ab6b5e691d718110a13dd5382818d
#|e9b0931a77b0c07d47e36d530c7ca009856877a49bf41caeac65da87b68929b1813cddc43fa7f394ba6861e574f4399d
#|152dd3912334e9558a1795083a4d53c0090618019a9fd44a0b65c7e81c614b0de25cb7f4eddfc442c763e9fc60504a39
#|f9534f47c141206c72421e8eb2f850beb042440f1c4320b6d0f6317b6ca114ce38e4f75e985c4e33e819d3739a9b5cb5
#|5c076ef74886b1042d05726587e0f035c48633f3761814239b1c6b646b32f186dbece3638c174cf1592bd7f34a5ddab7
#|6b62c4726190c20c6efa5ef80979a79d976add2ce344543b628ae694cf38bb00b9da740dc1a1bb09d97335e379babd80
#|11b0c92b5c595136c8d85b3720e712ae244cb1e0155e376ce532853f6d21da485ce7f93413fb514f128bd8a2db2b50d1
#|894b1fe87169a521a74cad2caec23f80d8986ebf1296f05a324c8f24b6c843b71893fb925e561963e03de45905730692
#|0396e126aff0beedbcfaea44b5250e7a424ac6e88ad511217f373d5110074ba04023d5d79025649800cbd2a3aa919d6c
#|910b3350076ef1e9c4d903ed54e6af120758241736137143111a9cc157892574bcc92beebd4b416eb2bb5e70eb647f8e
#|a39afd9d9339fa5f32617f5c1a46607635203812e6e6082288c23c3b85594e486116ff4be91446baf93e855ad64e4c49
#|8300b0cac6ff54ce18de7aaa23313f8775e67098900a68e2917b19938036cbc9cfe2ed9a08b9c83588ab8918c4b54efc
#|894e27ecdc8b3ec520c0564da4468dac97b7b069703d927f1383cdf1f86f429aa214e6319e9b583bd591800ab089488a
#|3302286ebde5ec406a33eb4b87d54e0acaed25642e233597c166a474a30a28e65d5e804077594b31bd80edd59af095d3
#|519e9b345230b50e1933b49b99102e4e994d7a191d49e54d7a0903e88f4d05fd59d84d9031cf63ffb68e62ccb3b855f4
#|725ba5c759e684e60a23c28c7b8934bece64c3f3ec36dc8bffc62c3d383bfb037603c6760b64d79aec168ea0f0106d84
#|0f982c109b1f0859c87c09eaacb7f02c14bd8e73bb5e36bc59fc20f4730ee3611e033a6ee3368eb1e1532866d66bb731
#|506544d8d463e62c6693a0fd8b5d921a91370680517c760ec39cc3c761f9459e1c93d32a7da3c1170ce023537103fe1c
#|60c30d61248389ec9f240b46bca05dea4abbcf4e05f467a72433588236a24230721581904f3d4c3546394fe52aa875f2
#|304bd30b9c7d16e37322403aec38230c9447a5ccac0ae154a3487211270e8e0f196d96a3a63911374458582f67372ade
#|26146f9bb450bc4e780ab7d55ed9b984b56fc5c479fa5e8d6285125d953cbe1e853e9cbf0487737984114ceac9ab17b9
#|5551990b2b5d81cd8ce01c7baa1279aa97450c91a7e8e76a163dd6b225ab3589f59ad2902ea8a98e14a3441aea45c5cc
#|1c975c5c662e6f80b7394e9e2bda99920edacd9c4e2f47d8cc3a5bf9118445cd411635474e3762d389a9fc2e8af90159
#|813c51a68959bd921b6a3a156c8de1c314d2615f8f6ce086737888c3479bc53f05c35814ca29f4c17bf99185135de304
#|8314f35e271408e667b32cf06b383f22fccee22510c046542bf6a2f1f504a533ee0e23cbccb59c5e281a6bbff572226b
#|e2791f2363caeb10ce45cc137189b8911369e2142e61e17a44198fe45e18c0c7b2115116ae76f3f471c95a4259b8598e
#|5db88a13097a8e1726e83bdde073a32ce17be55388342d0e2e4a855e447c3d2a337ae508b95e29f2f9a02889d7a35000
#|9d8d44ba32e0918da8a4a1b0da14a3285c910e293f203323fa5b119feb88ca27b0b79adb33eddfcf43c1bdda42006923
#|ce060d2ceb4c72c0ac5ee348a4b66a0c5fc30e02ed56cb15693d2a35f195073b88922f44b2804cd1a445609129e6d8d3
#|c49c78c60910812cb203686d3d8b8aab4901d1cd71c2e34c95b383921a14dfd71dbf97e4f3e6bd26514c8c77dd335ab5
#|eda2b71e256e2c31e58aa7739b9798a5de0ec4c576ec35d5db79f3e036d6444249cee2c50615972db2812882a2b42c8c
#|6f79f0824a2c3ab8c1a5430f6b4de8d2a1c4346c6611f78e395e5e08385cdc1b19cde0f34a271c013dbea25da9a0904e
#|b34b2b15da57447122fb0bc87c1eb79f79bca553f378e808a287175058cd96dc2b4b18ea3d703d7a2eb831ade6c4d7c9
#|7b613f85fe87511fc6a1b48ea8f46a9d309e188bc05af66fd2e1da5e94f7ca7d4154f836b9c5aff08d0cc3c895bc34ed
#|45b1623d7231303c7aeab03673c2008e63acc8f5386263d9aed3f2855e9d8a3e0ed7b3d0ac28abc098e7c92f36c61878
#|452a2c8fc18c71e8ebd5ab1a7b31ac3f16f57266e8b50b870b90e4030c406273b9d3cd2579e98911687139b19607a28d
#|447d5612f62c228cf2c0924ffdda1184f1df4f426b0f1284c7f282172848097aa04410dd5a1216c64ab2d01f22d6f133
#|1aee1df28868f13385123625f3e095703331c05f7b641bef0ff0ce3613e6830c28be9108740eb95114ee770d1406c940
#|cce5fada88853bec0ba3b79beb9b175eeba838c603c2aaabcac30e5d4b61807566e5c6d1f625127e023c88d0b6319ade
#|5d8ba003709c044b68a7d70d5ac0dfca8f10ad2cc17c41a508b401467380f727ec6a11fd60ca0f49613a4262585cd1ea
#|837335f3336e71a543c5b4582a966f574a238249f8bc698c8bd76252d0171d0adb3d837585642d426e72a33c225a3bca
#|924f96859d93b2756133dea199b15812eee2e731c5aa2d7e7ed56ee7c966f64b98c672c495436a52f788859b9c903885
#|b27f0b5ad2f251da1ea337d0c37d9f4c0723bb47baf7fb8402a0c53c69f03fedba06042a408120fecf6500f26803fd74
#|26f6f43dbbf3a4e2a76e780aa040e1afcacc0c08fa60758ac945e8a549c45bf6ffaabce4e507773f5c8347c8f71750c9
#|2811123a217b7eb06376c1e1f8814837daa2c2dd83a6a86573ff27b3ad7abcbae75922e2d583f678751605abf8f1aa84
#|48f5203f380e50189edd951b88977a8a8a4ec6d0648b4bc22a94a0748cfb26b9a341094a222289cf98096b87cc4c0946
#|1533a919335acfe19938972986e1b4dc18611271f2574c933066ae19a3889eb6b6c5b6073c15274fbd44a2d2d0ec56a7
#|b43414c7dfe7b2f0be832fc93d9bde81b5e9188283d81a94759275b6b020f97f50658223bcf074d0200045ee703fb668
#|cc2eddcde7bad6d014ad534038c910a03dcbfff7f30126e767bc706daf1b1237961f625f45cb3b343d6227dac11702d0
#|addf600b1756ee8aa3c1fb992e7a523be9d4fe9ad1c6c0ebcd3a850ffb91aaa0f397bb4339d77ca287b67bd30d1078fb
#|d20f190bc55e20e8a881f7413602b390f7f38ee64b72c642336a8422601ca030e0e76dfb10ef074ad1ca4265b9ee68b6
#|d9e35c470503ef5cf94427793558f37759d89d7248fe6ae733beb97c2a10781d32b32a4bc32385b929029ddd552e7400
#|684804fbd9e2e7b540d928fb5b6e574e406d9b165d85c991aab1f7fa59b001ecb03a081caadca0ec71420953e8e9fb0d
#|353c6026227483c1907f9d423b3bc7eca63c1cac9c74559575d547d352e509b504901a31c1af797814ed64981c6acb0d
#|0eeecefcc8a57da9c9e53557954b562488d01676b93dedd1cecebe1b694b5e9e5673eab280cf3bbff7208a8ae05c7d63
#|aef05a9ea4f42fcb8d09ead23b3f42463d1106abcad0355e42d1ec25127e62c069a2eff0279434b1fb59d796d4bcdf8c
#|86bf8af020a34f6161cda536e49744d1c8811a276dc96af53e152c94d73ea85923960344e351fb1decf827517adde884
#|5e33e6d93e11ae21052bf937f5485f2ab5f33f29270ed999de4979db930a829e7be7ce87270683620b7a703a3ea6b595
#|52e875434e3657aa559f421fd7dbbd29b29e31268a811db28fd3c1ddbb5a4f42c2e5f5f6712e3def37a76064d24f08b9
#|6c2c244a38b260063adbb8b5ece0c994d23fe45a6b1b7cf51090ae0f3bffc0feb4857ef510c1c776e928aa98b4dd3bc4
#|0d978e404a057e60842ada16cd4415a1dfe8cb1ea9d1aff3bdae21354494cacad1d63b61562d783401f8e68e8ba571b9
#|eb7006c787fa6b742871a263be5ae9d96e0761c2e22a3e8994fe0f9561814181a4fe0aafba6cb70b1df7f1490aa99d55
#|59853e25921ebd90b29ada3b253dead415a31c6556e787b650d54457a7df6277e75e378c3cd197915dd94f4367e6feac
#|30a13e779d529d82a2672e6aa16bffaa32ac241f2486ba5498d3366ec9b64ad8782d7a4953b7d078cc6238a20857c245
#|b3937767aa566a993b58485c9fceaf85ce762f6cf57700633d7f92580b89a29e95b0b5e3db22f9761a0bea25defe0343
#|9eddb79362422226af0437aff2513b9b15db46b55980d6f103b1f50a92c265ea0ec45804cf4a0a86a93de40285c67868
#|239cb898170e1c791fca398182621c2a495293bee1c2b0c6574a9a4a6098e00662368c23c5b8b312301b8b8fb18db191
#|8b257e03f72301fa08866859c5d97a3069251a2762b631b6d71b89288336ed34f296225c9859f2878953bf1769e888d6
#|d9574c5ed897942591b06f7099779085c49161c36f8c8dffcaa04bdc2383463b62a9528e1453cf1c2969d346bba39d1f
#|a778e5bdb6f37d16ae5ebd30eaedc6243b9cdf583d4884c6412bb1b1d088ad826a449dc6ffaa978e0fa423241efd81e7
#|337ad37d4351d9c63fd7be52bdef86a1a05682fca397d8668f442e3406d27dc5c3e292560d2185c5efc5daf3b9505972
#|60a8b7581c9b3285a7e3115c2c535e6cdf77f1e0ceb2b8f8a9a78bc45f6c8282ab0e0c422f8bdf23d31aa6558be3596f
#|7cb24fc7b3c0c198dfe2a113c2d38333b608fc03c3108dcfa7c601560c5bbc7abaf848659c3d9fd1a9583b19e9141194
#|8ada7d986ca9a88cb678484de2e9a1c85c2b4a8d1b452d59fc9ea6a1c5c3e0ec3f2895ec81a188ae36854687d962b5b9
#|38067b3135585455565ae05d9c04de4104dea2dcb0d8dd0f148a0311d49e2e640331eb731b91c5c54f3d1de374074c12
#|6e93cf7bc0bec50179e4403c1b184cbe50c4b8781051c236f58341578fd1c679a0c81bd38142fb1eb0fbefe24271b8e0
#|16b6d90331b85d6c3f729b2c2e7c843679eb039a3c17176f152b0ad9c0d3c54f3d3db87bc70a862c60710c83595c7c54
#|89908c2d0b1b0dd8b6d1e24260438ebe0f2e2ee4fef1dd7345e4168b8baff0f50346d77b45a5c5f724f22c1e5c8d67dc
#|3d4e313cc82d1617da627121a77b7a70f5fce0ef05053d08e2e40a8ba20f58f889e0f980269fc5f8ef44d9a1d132d818
#|6fb9f85b5b25434c0666c45e1e93f9d2169620aed2243c23363e1d9f4ec8dfc4c38fc9cc9ca1535c630c285698d363cb
#|b33186a2e3f33cdc1e31e7825c3248072f99e69cc15198a30128118f4c7d4f21a645cd88b1b6a07d360e2e6a5d38f1aa
#|a848d578dea3d3f4e2e34fc94149570106186994071b658492955eac39cd88a168c52a1a6368bfb4e4d538b8b43523b6
#|7ca61723dea14d434529a82864c5788af2f4e1d0694c572ae8e08d963856941e07afc124f0beef02af4d1db6ed8c5a28
#|caa463d6e71748c95dac84e1ffeb019c918e99abe9f1345e948314abd01991d7550cd3e365c0e133ce38a1788e669645
#|d9ed95843c57c8eaa6dbe16f383cc7da9889233a4cc549044352b71795718a0ad7534b0a6b4a4a6a8c6730312f6511b7
#|aa0bf026f5fe0d838d8588c7812b8b411e5a88aea01a8bac194a2ea5a6c71e5166c101b11b4e37ad1da67a7ef055657c
#|c71f5ac3c3f8a719dcbcab2f376a32edb4bbc1e71936087da5f3ba13c0692201e0b7b4b67e7302c144e253e8f483d6fd
#|ec28efd206e27fd7fbd2e899b90ff9a99f3ae39ef56a6b5e48f501dab777062da93d78e7c1bed69b9ddc82d6ec1fc9ef
#|093998bd74d494dde4ef5b7a6ef4ca66fb74eb8e5d95b92f4d1adbe0dddbe793dab2338c9f336ca396ec5db9bff1761e
#|1c43fe660c9935990e925e0f1fa4dd57d9a323b653d313898e0071d825a90094a9334415724c099fb1c0b272f3b8209b
#|3f48247dc1e47e6f918dff99e996383a3d538ce5601c5d5c6739c2f5537c65f91f640aa74d3cb8e96f28342994b997d2
#|29d80e18a330694cea0cc97f0aa0e2b5f1ac7f2afaa5ed6553162d7ad9f70e5f54d373e3c28b73d9312f8ccceefc6c8f
#|b78999997fea32ffd42563fa2ebb353b85fcb6cc9b5d59de3a869af4a897478dea49cf9c52d9ed92efb7b88149ef2c4b
#|4f19b3bac601e5364c984919bbae66d2c2512d2346d79c657fb3115b724c3306d70333c622dae4db6dd80f9572a61803
#|167056b65bca00764fccc626465667a05b0e2cfaa6e250d15c810945181ec8905c3716ac45acaa99f2319d5480f9d465
#|07730b1452b9c3d37463bba4ccadd97b4984a575fa0635299f6779ff1ea7a5ac3edbb7f7ea09decf5af7fb8f941f9ce8
#|8f3a35ebd44cfff6c3e51dad7bcb7ffa82ff50dfccd1e96f8cfe4ccd9f09799b901ff5f8ef12f2097fef2ee77167cc37
#|26906f66bd7d409caa3ef729f760f6a91b2bfbb29f3d78abdf4a0dd239788fbfe8f6ecbffb4ef689aa861c95db7e2708
#|05b9d68b2a1b467fbfc3f527fce696966cf692bd14f98f1ef1175e9d5becd67a59bacb982fd580d2df653cdf5f4e0e5e
#|e7a46abe41c6bcea2cf3dea1d6be6866ae65c4e53533a72c6cb829edecf53e039c3c991d47dbca86453555bbfdeb26f4
#|dd33aef5169fd2bf3997feab3ebfdcffc6de53e5803cb6ac86b61b53e48505e4b71d64834b2ebe8bf877b6bc401eff4c
#|f660782ea6563ff7d1d64515fea2cb2ecf363857efde7b67b0f0d6116caae1f1f253631639dfdb5d514177e9bbb363d1
#|62f2981baea51d726f997ffd944523fa6e249fee591ea49e9f676b72f7a440682277fc819bd6c19d1dc6e8d472ab034b
#|2a477894f266b273777a34e5b9e79245948277f5683aeb8db998b6d9838f2f381820fbad9774ecdef523f230e9b8ea77
#|0e712f79f611f299bd2d637a6ece5236eeac6979a4a5a6afa38af6c9ad554eeedef25d876bca9fa49f5eadb7a87c27ed
#|b48c4991b193179c0a8249f6eaca0587b33d0bbc59ee98b3c8fb7255a7dc4b2a46d4cc249f1deb8e6d20fb6fef701650
#|84dfd6e4a8d33554d5d0f65edf6ffd6c7642cdcdb73829c75b4a471eea08f4fb362332ab21476aae1d3331b77366abf0
#|ebc3decdce939376dd5cf373e2b9d757c08e1db969b45de0edc4c10147839aeb66422737e1d96ccd479d4bf2040f92f1
#|a3a69c224b3b6a164e6b4d1f0ee2e16c9f72922a3b48db5313763b4f75641beec956ded2727b8ee4e6bb879fa2e36e7a
#|f60d6564c2d5c159f08e7dd92fe6fe7ff6de064caaea4a143de7d4a9e674d3d8d52da4218855202a8ad8682badb60d45
#|8369b4a5bbb56dda0e8f801a8203419838c637f1e6594d30600834893a15446892988bb98864c628d74914d4183424ea
#|8c99706f9c4866bc193326d1bc3073f3eef3bbef7bfbec75f6aeb5ffce3955d50d98a9ef5bdffef6d97bedb5d75efffb
#|7475d5d62ce1ea9aed59728abfce64dd4ba60b082b6eee49b4cf9f56f577d96c6a9c5f4ed8e3177c2573982cc98d7fd9
#|9af0cb5bb2f3eba7b593c70f48c699304d3dcbfc8dd3b567c4830b9301ce9f6732101e0958978e2153fdd57e789f7a96
#|cf64fda2f1e33393089feed4f5d625f75dd3e0bae37d49de3ac3b392bf27085317ae684ffa52dd90fa2841b3a6361ed3
#|9537b81352724426116371e21a2b93d7ac624a2ccf870da9fba1df551d8c00ff375eab2165ac310ccc03d4d56a788018
#|bb605a4ead3afc8d6c7910b307608af0f10b89634a85a64dcd5a5d1c67addfb1230a45a9768d2c14739336aa6cf4b42f
#|e238a64a18e76ed329d631846d4a01806b0082c68d8107de05139d20b97bd60f531989ff8f380d12b5055e02d8e0303b
#|39784b6ac5c2d44578900884c85065557b6f3aa62b7ec241aad84d750bae8e408042bd714332667d8eeb1f6dd57d5ea6
#|baa892fbcf2dbf24b0dcff47d5977ba52b55410d7b3668ebed637659f5b61e6ce3d4fc5bdd028e198d44b390ab5638e0
#|80ff47716ae3c4f1f8f1886b75d4ea4be5d43fb92a11c811c76cd416cf1ed7d1e11edf73871477b3aeb935dc2c8fc5bb
#|66e2d9d70c91d6af7cb69f25d5dbda9401e3edb766246ec7380d6abd5d7b8eab1a5b7fec682cd918d92565ff5e1bbe96
#|33af1c5cef6add3335d57fd3b279ea466d70e361ed3cbb1e52ccc6097e8948a07d2b297b1e51fdce4dfad79345f6a3d2
#|46edde587e7b224036ea4e58dfa84dbd661706c9c89ecc657c8973e3441e5ebe622de06104b89a5ddd1333aaf856a4dc
#|aab87e53f32fe3c144f3e2c59643e88db90dd2d1f6b837fb9500d2ef314b7834e5d963e60a27240c8eafad2de1cd8377
#|ed78350cce9f7858324e727b1a8dd70ebc70c23c1fe7e9c3b35ef736e2e5a9f65b056eab7ca5f3ab31e70a88bc6a5b52
#|5a7ccbd6c84dad2b8e8badc41e66fb5c3779d87e61a5e31bff3be40e382eab6272f37bcf2e5c90df17b31b1e5950ebbc
#|cfde8d24af7071019c686fd0ebd72e00be8347ca9f8865d1f3d9acfb7836f36be26576ed835862fe48e6f7523de31f9c
#|09df79c4c3451469179ee34b20b1bd9ea0916b17564abf1790bd29e15a37dfd85d5d501637adec5736fa6d6a138ca436
#|5e2159dd926a63ff985d9ce1454ee164dd48ff88bc8d761ae9577334d23f31f33e86b176018d005f3585b6439635407f
#|321566093286e0574111e42d6b3743838584ce1994190247aca00300e347d9635a9c9d42f181932962478529e22ce9f4
#|593e33fce0636cfdc1f356c0333eb5f63b4fd214768a83db58670adbae117500b65861121e4b7ff6b4c30ebede730c15
#|1def003e3c12fc0e5ba3c1c97681789e096d9372164c13f39fa798927cb456d1578ce5c4c4e108696a2db264d8d49022
#|34809dd47eb0bd99f69206fb98deb9fad28a36b9d136220beca76b5ff602ae8ed2960318091edc4d01fa3ff27c6a0314
#|96b20ee1b9d30bfa04c656071d827c94765e62565a6787011c07fadc67f7d18570a8bd3a1be642d84bf7ca5373cd9b6d
#|3e8f3ac4f03a511c98cc943253d14b873968103a4f505218ad4e1752e050a6b08389870425226a496e69667b03963cce
#|8529d99bc4ad1af448878f10854a47d8cd143ac0cce3089d3d4a678f52ca2f319b24ed4f20b8d93e3c82621dc0230c48
#|ff6cc73adbf6a991d04ae06c3be89c41c99e810e7b3685292c261fa16c80c1efa6c6b94d81344503cc57e9c8d9f42c38
#|800f29011ca0ce2ef48fd0034a2347e8318f88d941a2bcdb2a30aca68f21b63b47a8b335a7809f990e4f3dbbac408647
#|9924c112b0d04cbc2da553af52384a81c40a6d7623421852780305ed66aa3f220a939f6e1713da6b4a7e94a2749f9819
#|f963376d97311f978c6a9738ae2260c0b3fd0636d4ecdca76cbd8c758e2022e3ec00381aefef02a76021ba9191c57dc8
#|087d0a3f9c259c74facd0cf7879ea5111d471ac7837d22575c1d58087da26cf9e34f10273c0de575c083761e95377996
#|e8f3baf269ac23d74270c03a5d71d2c1d24d9d2d54266a89d5c8ec39cd74946694c7209a40a7b0bbad2948ea6c81bdbe
#|d0426e4abc320fa6b455873458474fbd1365198999dd4cf25398ff6281ef66011017127d4a4ac5a9562a4ef2a8badb14
#|9ac7393e47de8454b089b578f627d49c3619d8d8860e125209f3834853bca6da251ae7a6509c9d56c172d22850482343
#|687c27839fb3ce80b950d7eebb5b29ffb006b9e441b6cbd891fbc53a5f2d3ef39670f3ea7484729d4f01d946c707d579
#|a7d0a9fed03bc556e5d22131b3555ceb57028e68fc8eb1e486ffbd05c12e658f03e271b619eaed7ebab556c26abdfd33
#|44642b5dbbcc5c6a42f57584392604a24606935127cf7274875d804ed4394253769f550877630db7301eb8d24a0c1c2b
#|c6b43176a14adc2796c49d6c0a134f5b9a417e55c16704b9f5a34b0a8c43dba7dcfbb8bd81b8f2d4eb718c9d6ccb57c8
#|3ed16ea56ba6f43241bd846e4297508e8073c11496231a950431d90e008a1cd2f93b8ac9e977d8ca2597cd2e430c40a2
#|3c82a231af36372977ba903bf256f623232a024489ad94bdf0e5d82ad22cb78239e1f1219401b5f78e3a5b7f7f97f8c1
#|a1431bcd7651311e89baada74311d228414b17f93e657c08d9957a85c747e32f1ca4471e43fad085bd8f1df008e3a74f
#|64580a83e9117af33093f527d99a370fdad70ee9d8af1d80e014b6aa5f544438cf585f6ae4a933cb240eb7b830e09187
#|17a5fde6b26aac1dbc1b91389130d36279ccef4453acc2955cfb4e86678757d9164b1929498958ad7dbaa262c8326e31
#|56ac03254ba8ae2eb8ea64ca4007bd45eea4af6206d8cdf1284d735c08900efe4eb1f6dd62c5b50d3d72f977d8725589
#|55d68756f5b1253c0eab65ea6e141bd3e8e05cd7dc4af1d411640600952fe2a87c1147e58b382a5fc451f9228eca1771
#|54be88a3f2451c952fe2a87c1147e58b382a5fc45109bc952fe2a87c1147e58b382a5fc451f9228eca177154be88a3f2
#|451c952fe218a52fe23809bf5435e2143a4fc5da93b930fe8f378df6afcc6ca9fc1c61e5e7082b3f4758f939c2cacf11
#|567e8eb0f27384959f23acfc1c61e5e7082b3f4758f939c2cacf11567e8eb0f27384959f23acfc1c61e5e7082b3f4758
#|f939c2327e8eb02f06f4a23604213e85254552289381f0e591cc0fc4935239dce2251de25487999a8adf61d8a2049606
#|ca3b666f31fbf6c683d228c439efca5063e88df1d851e4d94bf608bc704931963c50860d9bd85b6230e0258a416a25b6
#|24ca6e23d9ee3530d91bfb14f10d6f493cab33e96589c1d89620e80d35b3326d2ca6a90c146324a61074f2e3553991aa
#|f71445a7f073951c947a0db21d91f8d05b244bbdb1331ac6ec309fab7724f25724a9989ed55bbc728bb29fd14e43c5e6
#|858151c08c8f3c501ece4031e28d192a31f4165f2baab0b21278ffd403af84d6a1e8ae374a6b714c3afc4e21c9a7c3d0
#|0fb1b15e7a7fe4989d220553c0efd001afaf2439843c4ad2eb30185b4ccb8f79d9e9d0c950cb12b67053529384168edc
#|112aba8e280b0c91556fa9f57669d7bdd23c3abcde2ef9725766bd3d505ec20a617e2076d2899f7756969d9b46a42eea
#|1d9d70dd1b4fb3bdba3876cadf3c8cc66b871187dbca58db1103e74c3b5add717c79825d96708a3a66e7a9aee7b9fd48
#|9259a9d059291a5b6f94cb7418627e2463e1531da13c545e41575e41575e41575e41575e41575e41575e41575e41575e
#|41575e41575e41575e4157026fe51574e51574e51574e51574e51574e51574e51574e51574e515f408be82aeabc0e904
#|8da153eaacff3de7c5906a3cb9c7d954d1e96960518da71f5721767bd2bc09235cac204ca9184f7942feb0c4ab4a8c6a
#|3cbd4353e38747268dff01f4bee5340bf2a5f9786325f09e4e85e29fb6a3a90c379671ccc622711aa388378e908de129
#|e1e741d1cf1a96a6cac6d89c37c600ed11b40e121fa1d858d7a85b827fc20c4363195ed01825b4c691f3be4df1683696
#|11d922ededb4bdf27c4861ca7f806a59faa9dc3ae5b192fe2a5081110f2615a8bc82aebcdea9bc82aebc82aebc82aebc
#|82ae68b0f20abaf20abaf20aba12782bafa02bafa02bafa02bafa02bafa02b5079055d79055d810a8cea2be87d4e009d
#|3585fe7ec79a59e3b77c6aa638cbdb2d89606a8d8e48b1143a130584350ee22d61ad458ffbc4e5eb1cb6bc4680a5d07a
#|8596c0961a196da046d8d774f09053972c2e8e262dc18097c02e04c87108ec770af00cebc00149a789e21368a523ad5e
#|f028c1d8b141a7895100644c9cf33f9351069e67998f090c2ff58ca218a0bb7034ae8e9e73329d8a8e364c29304c56cd
#|a21db20a0e758f25d0d72a48ab82709df24110afba96cf36b13e1821e97726029162ab3e209af43a45d74f4499f41ba1
#|c62c597209661cd386f7a155e106ccc502c4076a04bb7d4267b7f30c7668324235e070f37bc3607e03350157d8f06c67
#|2569ebcfca629166ef6fd01a1eb63ac9e4f629dc461a9bd6d25433c336b643b131028367b9a45d4afba47d9180edc214
#|8121d6c9edf267e3845935c63e8396706393e4c0919ba8cd1322df73ac7b2d7dbceaaeb13eef040a85b3dc432913fc35
#|4e00647c9d5338e93a36083baea1c85204001e9a42d30761d5b701f114e0a44b194d82603f584f28905dba2990fe724a
#|737eeebc17c6fa986b287d808b2666c942d2596e5bd0596c1d96b6e6f2d10ad9247969f07b3a81efa7c4794422238461
#|0847eb9478a2e647393926fcf64511f9c51ac16b268f15e30f428e937601f9088b6c7efcff722a9bf961c12b2f5b98fd
#|c67889cf1769dac2d45ef76a7c9baf61501b7476d2963059984af85b130a375767316fa949d3386387ef77def08224fb
#|a64757d196f4617c80d2017c42caba7c3ae724757966fb9460ad3369fc8609f652468aac7abdd633c56d55f864641b45
#|26907b2447cee27c7d1a5e75f8d15cb0e9a58b9cd91fa94b088a03b2f3ad8eee44c1df4b286fa06f8af091c549699589
#|5496c4cc056a41028114d72178b95a81d85f98af961fa9d95f9dc9f894aa8e90a282876b8cb6bfa44202022f2e17c30b
#|c52b63148a3b993ad651cab38a2f14972a4ac11ad96f2e1183c0eb6972372f0bff92290582c91a5db4599328ae2c9472
#|aea40bad0bac8b5d0d620d72f511d76ba26701cc67c4533fc3755713e814ce12ee14dcda5b3dbd3f3e43d9e8a40a35dd
#|29d4c25b052cdb56836cf7194aee385378f009a5885217f2c7f07a9b74aeac092c9f1fa1890e72f176324b8611ad8340
#|2d3a402dcd84d0c45c8ce73b42cd9bd4c0033e742e66d2e3e31f58024130802647d808074cd2fead6e9c0f0ed5587fc9
#|8c93c0518af30cada63871dc594e45770f8bc60b6f71b9d5b52a86d74a57b58a56a19a2598476b4d0037cdb7a103e3f7
#|88f6569fac27ad75e983d8e49ccb53ad400401afb7b5e1480b5cb312f21a47bf9c1f014ff1c120f2201bdb8f62ac9492
#|f673ef5312d6f79c60d077bddac2a9b78e0daa14786c4a14dcff6288cc540e64c7795658bcd5664675700db2e12614d0
#|b873e168c6c502071f30dffa0798ab4ef45eeea4451d298d12996f907ebbf522446cebaf1b66510ab3a83f420768fea5
#|a3b9c59baef06a49bc4fc9b3ea4d6ae1fc040ed11037fe12b9f0e057fd6a6df6c4f6f6c47ceeaa45a518fc5a43627b29
#|9ad216213c0cf2c4fa8c921371da9d47fbfc260b452970b5861dea46eb2b1b2e1722cfeb990dc1ddf69b85372db9ef6c
#|e0491603c9b0f6b44f76eac6dbc7a552973490eb9bf5dd3df677dac9dadcd7aa38c2fcebddc38fbac146b4808755becb
#|7f773b691b2e4b1dce9ca12dab6632c3c0a990dca4d4918b691f0442cca98d56fea0264227083b567070928b67d6fa8f
#|7f697e5914793d976643d250781dd814fa5a694d6835b8ce895b55b64655957fab9440db12be5439dbdd35011d32fbd1
#|69395e5d4804bbd1c1b7240a6193f4eb1241fa8091ce44d081ab34490adabf07a5d1a3f4e27a2e853a8ac3ff42b45447
#|64a948211d9bc250190cc0d6636cfd72fe572dbc76816d7553b42908392d2e24fdb3eca033050d4e61e2e2ed1424c334
#|e396cf72c9a4c55500433196a4196fd021e38db6f53971964f8130f141d26601a6e3497b297a1c62eca93c2f65d4384c
#|b07d19068fb63015a920ce7c9e029e4d336bc93356f154b8c190f1a711f384c2e7d8231f9c6b05e295d66239a7c5bf99
#|a651bb9499ca50a91ec14d5a5aa8ca8a5b729e5a0574a6205bc5669c67f4df6046bb54b4e1bcce86f3a241be81ce9e37
#|1b304889409fed2f598aec163ff2be74529311e691d8014732bf21c5fcf80877a248c34b8b86974707af6362c45a3371
#|1b6e6caaa5bda19819b6b146aaeb37187d303053dccb2b471b532d843853b84b231171b90db17648d4381e1ca5783514
#|1aafe68a1120703d3b2252710b69a416920e8d4e433a49aad169282a3a71c356bd3e32280d4505251c91709c91ec648a
#|1af06de14fd5cb28c2025b93dd86a8b8a4244530c77882b40389799a8cb6c0f30d9810f19921a46887c0ad7640071e17
#|50184222c5deda2d863e296ee4157d75303489c94d289810524750e82071630a8b1b9bec4080d754fbc2c1f592544e48
#|536991c92131681013e25c7dd1632c79c1e35c3675abadd988bbcf0274b4230801da5ed1a4d3626a067fd7cea691d7c3
#|c82e22935a016d29ea4fb205873ab33ae84f16e9ab3107fcae4e5786a50d95585a8c4b9b50ac066a3038c9369cd4d654
#|7ddc05869450090beb947c2a0d063104496f42d21f1c5febb737dbc27638424e61fbaa4753cb4518795acc7ae18522d1
#|8529f072fdc6af5d31633cfe63826954d3aad4d2dacad016c6f97262489a006217921120a4a987e22348bc61665421e0
#|c00b7d29f0ce1503af2af0a5a29a5481e091464fa38b348a4b21d5143e8b7a9ca548f82a9121b1d81b62215a8dcf816c
#|3da38dcdb1837c848b01d51e305758c8a4f3079d84ff106ad24b45516cd2cdcaa236971ce195c9521a3d5484a5a8a605
#|5b25956d3d0b1452ac23ab1a6dfdeeea8e30c24b6212b7793f002fe8107726ed1fa8417e8eeae20f96e6984bcd1dfe38
#|64a8a3d2e8169346059e5af22d15e3589ae54d29cbd4a174acadb7d3868b5e1ac5f63ab1be9a6bb0ff62eb6d552cf865
#|8836606a4b4af5e61b9271a4aa72889628a67a32b2988cbc77e47531ed73badbbd744c6e06d8ddce6205739a95d993ec
#|c2125c5f1d61111bac252f1e6d083975de2a143c5c98a6d70b58bf9f531e2564357a2c652d68641935da34aaf4a6d04a
#|2f3c494953ea78902bedc02f9632939840bd985405136855405aa8133e42eb8429ac54e0db2db3742912bc4c29de42aa
#|d3b46875f89238245e5ec014795dca154a2a225e9dee3557a769b174811de14ecddb34aad2d5bbb6e4717956a593f6e3
#|b6dfee46defd0725f485f8affab26829f22c1e2ef2e8ce0523d2cb256ee7ea6b1fee777944c774834b9b5f2b0da12b3f
#|e773a9cef8b91c608a6807fbfbd30cf94caabe3fa0a94d2cedce65370e3c059925cefb2e6dfed546d4343a75e3e90775
#|a5ce9e7d5a1ea7d8b38fb13ff4a7389dc55b82c98db6558ff6ee679f44efa81870a466eb4647c57527858d12be69a1cc
#|7deb4614b31c37ac1b69e275bad9a284592ccca1a6c2a1517c5447540acda88d09a7614038fb4fa560280aa6888f571a
#|54396784fcb1a2eed1864aaafdd3aef3e3a0d5954d2404a1e429138c617f6ac4fd8a3d9c5657954abd5d91c387e86875
#|1577fe1362b5f9e4eaba9c2d9a4762c7c8c7ba78f7ca32e99c72e8a06d1b91aa2d8fb7d04e0b7d7d6dbaa76ca26bb544
#|30851633851646a14df9cddf16d66e62237368fb5984c3195860e0bf83fd8d40cb3c99bdd2f629ac623c708071029fa6
#|539f1667dbd8b95ae8a939e0c73994ab399630f5b622fc16c49e563eab58a79fedb84994aa74a855456ab0032137db46
#|e44decd492525a50db8fd030cc412d87b618bcad45129ea3505885e86f123f1cdb86a8cd6172e0f6661a971898a393d5
#|1c049f62536d4844a0026cd5fd8aac5ad0483f3369aee236fa31bf0e3b600c1b33fc656d8ec86a0bc5e7966c32e36eb3
#|1987d87087d9863ba21c7c9568b72d66bb6d613ec8edb045d16023329b0e5186dcfc5a62985f5b8ca0146278dceaf2ca
#|a1b4dc86189bd6d25a1433c336c6f9e78ad6864dfe21840ed6e280a902b793471ddf4ebee5c808fde22e7914933fcb84
#|df8fe2f92a5dbce2019c533bc2f4ae0df87903ff1c996807c6f7229cbda291e445fab0bb6a249f3544a790d4838de44e
#|cb074c61af213af19870b7e8f55228e06ce4196fdc1e248174530400a2be7eb605ecb596b6d7d2cfc4620dbe44db6b6d
#|166d286607d2cb025b035fb0addb68e787b6802325351ea954e7caa303f63321e7a31293298f1785b60a25a9236c7013
#|1a043a0becc06c70dce0cefe12da22af300c9ff9e146bb8a15271df4c30c79254f0dd14f29e4599ba70ba5803047b7d1
#|1c940b781aea16390106aea4117b2ded00fc196aff99dac03f5bc2d4db746137f3fdb5962689acb20a85d32a0a6bd120
#|af9a563168439efe12b3b73646b08311ef4079336625b616e11084bf3067c09794e57fc666573af4d7c31d0de5b79970
#|e011cea2464835c3c2e3a7291df574300e537f6108cb3841df29266bb51c7a9bb6b72998b81695f05729516b15b3792d
#|3e50bb0d550bff4231f9e0af503ce4389fa1389f61c5032e36e01452758139077f9c631b71b472e0cbbf80567d93f63b
#|28cf52c183b700f8331adf3071d29182de111422fe5964ec6d2b005cbae79552a1118591c8eb4007c3592506cc39ba22
#|2a6fa8cfb98af3e6e2079b4148c99d47002593a9e45e656035bcdece9bebed5588489e8597902b528b123f61ed5e5d89
#|b857acf15689d9aa5f1c948a4c7530fcce02b0d78cacbd3aad2ae6aa8285b609b5b8de5e159a375b5042e1b5a5943443
#|e025dd45cfa411550eab904e71ea6c34dc83b4167844d97d8ee15ad72256323899b631efde640965e75e546eb5b0cb8b
#|f6dadb46e3b3248a3cbaedf2d04a4e0d616a156b795529159371ee1dd20d778e52577021b4209bc197d91631537c968a
#|34a4606e112d0797ca24117c46a75faee23caa93f93da2036d248d6c1239918c9317f67fc12affbcf20ec7e4c2916f1e
#|54680b7de3a1358939687c8e2e0ebc24ceae526eb2f84a086cab67d1469eb5e2159e23af45c8d2b81a795aa222cf5ab6
#|d7265628721fc1d7256cf692e5e3ecbf4a149424bd7f56cebb8ab5909d9f566eee6d3a25e645994b457b9e59d126f4da
#|07cab939a258da94983687f280a353b738fb2971adaa5fe9e5008e7252bad4d269d3e58e394a125165fb29736c5c858c
#|932343cb83c92a144fd68ec25f2e4e098566e5133e2761eb93b9b0b9489ce65163a9f9a4a335c7989d52a455341733de
#|5ccca3f441c1e69368d2cd27d18c9b47e7ef9e236536cda31cd64c56d75c9eb135176975cda3194fca31c838c8cd6558
#|7b4cfa913853467997e6224353736ce466338e84dfccfe47efca93f801864858727203c248a59b9891a1d8a413c7f8cf
#|b4c30438e26968044b82922b93e6d1cf05a52dd7c6ff12825e4c0d367fa80ac593731d28ad2c2c36f016550d9aa69acd
#|9f606f1e058f8b13829aa33e4e5f54f1d35c6ac9dd1c23358c60bddd5ccc014b43688edd9f62ae469a8b21280d361b02
#|487319a9e14fb5dec629b5cc7abb79f4f3d128c5b4f8c656f2d19a47ff68aabe9a47e25025f03c526170345e3b44469e
#|517a49626272ca08a95b7a1fde1c63df296c2f7e398a64a63934d3c14873ecabd608ea7744aaca256682cde531d66c76
#|3d024d76010ea0c79909b93f937eb334c6ac4b68f0df13699a28bc67a0c079288101ccff6addf2c8ad39aca368efd03e
#|69ef700b53ef590266c876f8b077e876e42cc53c2096494c7c0efb6cab3961fd883d12fc99f487b4600a138f6406338f
#|d19a5c192de6b9de6638b0e41dabf0f82e6c4471f82a55982f8a6bf1a1ea28100dd6b17e5dd27253e7d725220c090faa
#|7a979600595944c9a0a33a454c8f38605ea85dc5b70358c7faef5b562e773511029f7a8f19338177e339ec1d06970f39
#|8e8ab96870e39a187120e649b98a55c3c0e6b7313346cbd5bba2e191d9d58ae1bd6b30bc9ef17bc09bda1fcdcd4c08d4
#|047b4b5a3dd32706c6666b0efb9e684b5841ef8ac82136161e88b4722e39dccd14252c7178aae215a61c3352e14d434e
#|31e2d1098726292e6dbe3037224189db61e1984921cdbdc7f44e22c321faf83f5140e038e1467587231f16234bfefbbe
#|c8ffac6a7f0a53ce4dfb88d190c6faaabf2de1337c1b7d5ccdbc958cff866ebabac8b841da0bc6b25d92c6d08199ef36
#|982b0f1adfa3e33d89cddef4b3246358070bd992ffc9f2d46fe892db507cc09141122f44721ed2a5d0b13a2a0d7169ac
#|a3307d432d79fcaceb1b218ff09c0782c0e300e9bf6307c16175d2181c78248983f93bc71adf33314eccf1778f425bc7
#|0e75c2b6fe3569ad730b23b0fcbadc2069dfa3ec6db6be8525f95337f70e25feffd116e01005fef89eb223f162223ae2
#|f84495072dbff30ee310801c1f3a12b7d2e954c9bca71b943c6b5f222ce0ac165d721f8a9676fd9730fe7e866f5dddb0
#|86d921692f1c2b7819386093ced1702ad77ad9b77122a08ea60dbcc60a59ccce69da9fc7a66e4fcd08a1f0d5692eec4e
#|34459cf7ce64e06b1078c9192148120769bfcc214b6a1ecbdda14bd0aa1b120323d10fac8890ea4af83877701f1403ef
#|b71372b114527c86a43f9e3bd4a4a696e8ad31eaf3cdd37b782e4bd85f9829c6b1324bee75626a7bb02663627564ebed
#|d24a086d653233513057ad18c3b540e06dbb20c0ecb42f41ff8cec1e535500e2ea4272bbbfda9e59de5545129a603f3a
#|8949e2da87ccf2360adf464bd6e8cab6a306bb7d9bcee28337330787a966da2139711f03dc7f9122905577324cd8eb47
#|d49d7f44fb6b927ee747668d93413ed29490c58591a1b4c0120036b466235945a47b86549521f564783129dd3be67be7
#|c4f43849084219c9bc8c9b4a785469420801be5b78cc5db8d1bb2ad7c4907f6bfb3f92ced3d060e64c58f2472b88f33c
#|5c1338e016fc22f7e5194059d85a7c24f187a41b32483a444a5da2d6022526e46ba05adebf1b1a067f141506212d72a5
#|5c7f991547291076be9c9df83eaa0af6d9b1c2605332303082ff2e0d4169cad5db0c24137a97fa911479d2492bb7f1d1
#|26e447383534e904f50ecd860750d504534d8c6053a270a74ed95348e704e587b44f22f6ea28ce10e3e4378c821afdee
#|106b72c8c2eb50225e274a781d95496ac2c62dd48f4855b085fe5c3b290c5e449e859548f869452350ece1039ea0ec71
#|7c1038c8f3805dd03bf8260eec39af998c0cd1629574a0900866c7f9983f426beb924c0849df13abbfe2ca2ecc6e76ef
#|c7b693994af4eb52de36e09a07e794f70d652a448fae64502e4a890678989944f12469cd22b5a7e5b78fb3f66f2890fe
#|62da5e453b57d2be09aeb2023a8fb31688bc421fafa29d56faa1ebab15789ce1b459d67e4ae7bb96f51462e099180cb4
#|31e6093c498174ee77ac264a997460aa89e13c4ef7824e2beba807bfd609f67ddc7c6abedd2b56b0dd2bb455776c1277
#|84ed5ea4e77d85f6fd7fe2737cf81bab00df141f5fa4dbfd8d01ff4911bf580d2ea69c2c66f00a95c0624b03ad51345b
#|690ba2584ddb56da02109dee438f783bbce3fda83f8b6e870146aea22d88b74de461b58eb1fd8c3d49a74d6cbcc9209c
#|988fb3e8d1f8f85574c7ab995583473c433b6d068fd8cf70da98c1fc2dd1a6ed8fb75299ec875338b231b7b20e68ffc7
#|ccb37ec4bcef71b3eb8119bf42bf82be95392c6c3417d9f05c64c3fbd91230e027e15f5f4583046b24534799dd6ad1b0
#|dd024d0c9d8e7f16003ef813c6e75a9d005be9a1e0146b688bcd6f1f33484e9fc08fac005ea14286a9a3943e506b659d
#|fdac4f3aff89fddfcd7edaae11650bd0ca74dac6469e60e3573bb22ef8e3550c9f4f71228fd323ec673840ff190afb99
#|853c834c45856774619687bb26738c7d8a028f5abf62aafcae15c0379d8032c77c8aeaf42984fc1442f8267a2c36e0e3
#|78a5460f80486a64e1bf32e971d887fae544a76768dba644a7b58613b5e982529ba8112d669ba14fe0bfd885719c1f1f
#|768384453a8f5b7a3025d3efa37486f31ae07f95f83205f0eb6627187f9286b26fa247020fb0478c49d66234d87a8b39
#|8fb7322601b6d2762cf45d6b87539822445ad971f653521cf633d76ea20857516e0b71c32ea4ad56fac8b7c0f4610bcc
#|e47e914912b7bf2f8eef63870298e5041d6da112f988c9ee67e3ad4895d732555eeb140a95f02a8578f46f59c931c715
#|0a120c47a4e2c41522fcb75c4d65d26d459758d8ef3a91d3c120b4ad2c7c3589ced244a78ef23ac4118a10deefa6cb3b
#|e946ddecf16b6eb075372b3384aa836ab90d39dd6a548562d598aa056d21d1a42b24ae42091a5a9e43b98f486e7504f5
#|5564093f4eed8a6d584ad0202548ca47d920af229a14000b7f45a90c05ffd2d1872d8877f35d1e1729b4b2b4d8ca0ed2
#|6405ee06c759231e0d9f4be5b0d510e54c8fdc079b9003c2f8dfb054a8d6edb8f8019ca386f29ea3715110fc0ec7ef40
#|1fc65f64fda7c404fd14cad190917f82ea9fdf32dd7d95895ae5f35b8899db1c1ffe40d1dea63449e75db4ea7237e810
#|b8a4aad0e7e37c90d3fccfb4ffb7ecf15baef12ac40bcb6fd14c81a75e64561de78a74947a0a8891c0afd8e31b4c8c40
#|ea578a073d85dab7cd0a0506220508d2e3dc86cb4d15dd934c74da60cb99f9264ab5d23df128ae9a422f7d21d7bda386
#|ebde3ee5a2b79806d5f8a514bee599ae788f23661e172b28d3e5eeaad8d73ae94e175976e2cbcbab543247d1e0d1a8e5
#|a0916e9d164c4b60f028736a1c3c79460b163a9a041a0edd68777ca5e200a1bb951949089f5afdb65a41ee6e13cbd735
#|86e2bf5597e54d8fa6fe3e3682af815c53fc0e189ea45653263fc73afb586735203885c434d329ac6ad581f6dd48f823
#|5ce55ae9e03e34d5ca8aa56ea63bee62dda26aee679e8893ec5847b69fc574762c32216e54f73b8532c927e81636e2c4
#|bfed143cfd7ee4fb8f8bea5e8dcc035c7e3f6d5b5101d6c4465a690d26bd0852fb578afe0bb3b82ad88f0a83365403ac
#|410609f0b9d0974b70cf5aadccb629759d701d505e49e147be763fb51f5ccfabd62e4539fcc8e934513a4d4c8021c1b0
#|09b9c955c5bcef5265a24eed63b35755be88a3f2451c952fe2a87c1147e58b382a5fc451f9228eca177154be88a3f245
#|1c952fe2a87c1147e58b382a5fc451f9228eca177154be88a3f2451c952fe2a87c1147e58b382a5fc4316a5fc4517905
#|5d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d79055d7905
#|5d79055d79055d79055d79055d79053d4aafa0fb62402f6a4310e253585224853219085f1ec9fc403c2995c32d5ed221
#|4e7598a9a9f81d862d4a6069a0bc63f616b36f6f3c288d429cf3ae0c3586de188f1d459ebd648fc00b971463c90365d8
#|b089bd2506035ea218a456624ba2ec3692ed5e0393bdb14f11dff096c4b33a935e96188c6d0982de50332bd3c6629aca
#|403146620a41273f5e9513a97a4f51740a3f57c941a9d720db11890fbd45b2d41b3ba361cc0ef3b97a47227f45928ae9
#|59bdc52bb728fb19ed34546c5e181805ccf8c803e5e10c1423de98a112436ff1b5a20a2b2b81f74f3df04a681d8aee7a
#|a3b416c7a4c3ef14927c3a0cfd101b236d27c2ec142998027e870e787d25c921e451925e87c1d8625a7ecccb4e874e86
#|5a96b0859b929a24b470e48e50d17544596088ac7a4badb74bbbee95e6d1e1f576c997bb32ebed81f2125608f303b193
#|4efcbcb3b2ecdc34227551efe884ebde789aedd5c5b153fee661345e3b8c38dc56c6da8e183867dad1ea8ee3cb13ecb2
#|8453d4313b4f753dcfed4792cc4a85ce4ad1d87aa35ca6c310f323190b9f525defa0653d4bdb379ca043a0dfb64eb03e
#|0cfe823d1e64c80487748e51e0e3c728110082c0fb9c02e90fd396505886283ccb06cb61802cf9bb1a7faa97b602b87e
#|fb247b24084f8a08c0c032baaf966d02df4855ab3c97cc2d5e1573496fc21f5c46a1b7d6ef1368a41d722298027c983a
#|6169801cfc04a57fc3d88210602a0eff078b417bca93f55e9fba6e19350c2cc37ff0a2cf7e8c6e374c5b7276a040d4fa
#|0b910d3021c92c432cd66aae6aa1e3c3144cc8aa45915577db055193ce71abb0e4185a7bcc29d889567ac36cd3630a87
#|7fa4cb6570fdf6207bec4f14fadc013f81bc0f6b81c0ffa2ae07023c6e85392c59f82c5bc81df68f48717c89c9c1b996
#|b9ddf673f0a8dca8a897c3a3174c4934d58881f9c49b4a08aaf91d13b9e28637cc346532bc43b425b387d808e74d3239
#|13b7c3943e319b61ab0092c53e4b7dfc1835b063cccc729fca11c92ca30bb18dfd11ad028f0e8f7b778a41ef200b7726
#|8f3e11236a61088957bf18897845ec3c4ebce2f28c8c54380e60132a333add34e84446a7086aae152728b55f63ab4189
#|fbd731251c81f312b9656bafe1e2fd7f61e4beedf0f8b6e38735426a6acd22c8a7244d9016803046da5b6ab3a42531c7
#|4e9c4566492733aeda727f4206650b8c4abbbd7449cffdf60af779d2b1af580823d36aaba1134ef03685601cb45f3638
#|a4fd0dc5394847de16b3218117ac4b73ffd5259d9df4d1495e30edf10079d0fdda318676eb18fdb90803d9ad2e696fab
#|b56ea9cff9fcb8d6dbb4e598d212f2b861f64662e40f5459d6a42f3ea9931839c8dbac0f1d82cf05f50e1db1ea773c29
#|e2f00a27bcbc81bc70d0a3d6e2c91591846c8f9b28c53708ad043e4121557b2d3ce62e4a06919f4678e863dbfb0039bb
#|e5fe2b313fe09f8fc3ee6fa1dd0767d46b7301e7f0b07b1f46789a2682e71866e69204e4c7b7d8c8cf908fdb6e97ea92
#|e0c8cfd208fcbf2dd9af8f8901e77fb12c03e9d5bae206cc0c89abd3eaab13d37a08dad4cc02e2b3d5b7e6b8647c9777
#|65cf7db6d4c04be08671414098403bc4ced5c0fb7f7bd185e2b1f202ef5354c2ff5453084d30a209bc9e3ef00e5a5787
#|075e72d2910abc79d7cad7061caa9844206fb0b8f44f35b1022fd708ce836a120cd702cf7d0775c2976aef38f53996b0
#|7acc512ab9337f9de3d96d34ea6d226a222ba24ac233e9fb05954b3b3497f58e0da2a5df4f186f52cb9936030faaf63b
#|c483fcc7fadc32e65c41415b1dc43792044967b957887584f8dd1ee5a4d61f870e012246bc23378029c9c2bed8430966
#|eebc2ad21204d20290be6a426484e46e9c3df9d4712a348e6cb23af58608e3b98b664b381242aaea7a8eb0930e5ac959
#|504e04e32e0b20e64b28c031fa4804758226cd3fa27d71ead4d6871cf385d44618242995d8c0f71ccd72bfea707ecdcd
#|8ce0bfbe2107e6411edf74340506a4249373a9375f02ceb97b88d89f8b5155aa970e627e87e2c534531c702e5d18e271
#|a4bdadc658461eb70a973eed8d7e6afd661ebae31ced1f3c3962c348e4d1de518e862fefeaa178c084420802c83214a2
#|7fc130816172344267a1fb7a5f7521b03ce50961b09f9df484780724ed63873d29d6056f3cea6bb87cfe882e83d3c6d9
#|f3c4cb60eed12ae9f641644baa854cfd97663cef118fb0a77f6c1e3d05ae16a0c6c01efd47ae05d76f7b6922239d37e8
#|e3cfc4982f05676dc46eaf59787975292f4978c43eae0bd7929081bd633ce324e58cc305452a8443b42365a596ea4280
#|25cb7d3ab496e094a10eff4554e6928e8971a40386a4215e4ef08a4e233176d9c7f7fdb8af95d025f1208da82f34b8d9
#|3a175e1091a9169a2988e25ad0ab03381a296f866978e9ad312659d89aefc8f3268189633c829cfd52cf31dde5eb6e9a
#|3d5b2885bb19416e0612d963e8a5fd64f11dfe6465240e4c0e7d2c6af9e4929647429fe1b1fc839f8455a5e1abd01bfa
#|18825cf24943b45cd49fe126976d2da531cfff4257be55c759f2f17826dd1765c965faef082e29d36e47ca084b5b6832
#|bcf27d21445045c552e0644a3131b0cc307b0ae3d5c763608e480a3b99d169f249094a25c493c92525d6986957d56f9f
#|ce50278f26f445f9ce94d04793d0a6a047531f2fe9d3b1247d7042e2618a4e507d0ad9f2fd7dc49dbd9cb2644472c1e4
#|224f775bf1f161c45dfe9407dede4ae02d2ff096ef17bd27a5443fe52577f9f5761c4b8e8356be19972cc0937655292d
#|6ff61683d05b4c6c995924fddea8c110bf8843595a5bac288af25f93107a8b397b4ce1f4c6d0917649f9c9b49cfbd4e4
#|221da1fc0bfb6d8a31f44619952a9690683039467c085150af99b7d33ff268d9bb8d81d437d967781531d9f0962f6694
#|2b594426af992c4a6c72a8284c4728b9b29d5c92ca0826c064715588c9c584b4edc372cbff8b2ae9e4ed60043ff2c110
#|c82322d2783a1e10cc65ae4f24129c8673b5e364f78728033b927e1f1e790bb0d30eda341a3c1afbe03b0da7db49fb12
#|c0546afb27f3e2927c316259ee049deed84bd2e82ce4ec3bd8a939f06312c87cda85c1eed8ea568fd9585d580e8ff18f
#|a96292febc62c4952f69ca0484f982f0adb864254c20029cff7766d5f79a4dbaddb980b40b93f578f0b855d0d70ed18c
#|4dc67c348acf9da1666cb2fc86f56e69b205eb05d3ed8f69f0f128ef546ce38776aa5f349b743166330fb5267f2fd9b4
#|76468d6b2d2daf13e64e716d9e45ce3789cdd0d6b737d71f9160b9387e9cda58cf8a456fd2ce9ba241de6bb0583c02ca
#|82fef8aae91baba6fb7da760bdf71a6c3e97bb72b999727db286509e7499553fbe2ac0ff4292b40dd6d5a4bdbd27cbe9
#|73368e5b0617f334bb5bdbaf34b9e18d0d997b43538f562cc3b65e3e21a25b5e3c9a3561d2df2702917ec4997e637d2a
#|84482e37471d2452821862ca8f3bc4d957586c21ed434919826ccba2100c62e3dc89d2100e3b6f7ac1e0513ab2831281
#|16a841c222b6ba838e1fb535596c2722cb431fa03d141521f129268cb3165de8914ece9b43701ac7696a062e165c33bc
#|c28e4ffa6da21084542bae5a2c4ee1f1da0d537d5613c188f7f20a42f3e1844ff94db72016a96ec1b387adcf10a1a5e9
#|78707c8646b81db6833ca22d540ea2b43bac84d6615dec9a985bcffbdd51d16f9e18b57865b2031d2765fd96b43dd9db
#|09826df7c1e0f399762998ab294c3d0e3f0b2f45e22cdf89d60e47951fe18352c0b706fb204ca9f8a9c18fce63feb2e8
#|3ccf5448cc6334fb296f5c23d9af4e75121370a1788c9d5d4db85df3f5097727f29d1dccd7082ccc4c22ede12fd8a4b5
#|6ebf0606c7dbafab55ee41247915fae941dcc1b3785f5a7efd9888f2f2a04ea798424dcf545349a9f2a6b5d279866af0
#|0ceb96b3139675de3882f042a6fea3ebc36ad7ecf6dbfd60ab54c2e16ec275175e2de06a2a0c1201ce72bbc0098c587b
#|1687d099a76326e665a4b4296930bbfdcc90859bdd6bf8233f825f6fd04fabc2233fb895dc56fe956a9ee24425dcc24e
#|0e5c7fd88e2eadadc21196a37135bde21b22bf1eee60090e12e58fa7590bad2b419e6470fbf40d3b78f4485a93c65993
#|921ee93f3fddf1aea9279d5beab33c29ef64010d5a4201062fc8f4601e821bf4620718c053d9d9cf87738b07572c16c6
#|096c1f6cc092c98cdbc8679dcc64c9dd1679cf838d014eb7129de6a1e81412642657cb97176e66d2f2c84bc7bc789791
#|9de61b2e896991f79a45b5b3a58b867470eb2b13f2cc47d4b04c46961b24036f0cd42089df24e0f1eed0ab3ae9c0c2f1
#|eefac31ba6920ab97d81a712079bf7729f0647805592bed4970f7c3b67fe1931d5117e3d8c544accd70ecb19e64edd6b
#|07ccdbb0f94d4b5a418e931c612318bcd79271f846f3180827aa2ebaac0a7f51c319389cac8ff94ea6e42dd4779e256c
#|61d26f24e6ce78d4f02bac105170343cfb094718e457ecf8efbb70962190db730d5ec517fa4ba825d45915388da03174
#|4a9d1d6b1747aaf1e41e675345a7a78145359e7e5c8db54fbd3761848b15842915e3294fc81f96785589518da777686a
#|fcf0c8a4f13f80deb79c6641be341f6fac04ded3a950fcd3763495e1c6328ed958244e6314f1c611b2313c8501824663
#|1996d6189bf3383f7ba73d82d641e223141beb1a754b605085c632bca0314a688d23e77d9be2d16c2c23b245dadb697b
#|e5f990c294ff00d5f22611ea94c74afaab4005463c9800f85f7ac660af2b3c12d8e95a4768e7081ae1ed414b18d41229
#|8ac2305acea7a4e518084e1a3d36e9f887c1275c1fb3c9bcf55e06ef5885be161eb73634d14eeecb7bf6962d2efe187f
#|09ec1213ff81aa024b079d60040bf069279a7f492380b05344e340d0a0035b1fa1b282ceabaef51aed102137b1c19867
#|d92be24b14f2a2e5a475d6221d01b39da97fb0c92db0ad32b09391dd89d8db8dd89bc7beff27ef06bb73d10d2b4e2109
#|7937ebfc555598499b8c992c7fce12047580d92ae97cab56b05eb2f620edfc910a702f7bd4db406d5c833419703e9edd
#|1eb2e4412ca2dd060dbe86768934bfcdd63f73f36b2adef05e63f8ef23c3e35687b566e2762753d6214a011bdb73a2a5
#|e59dc0d224330bb1b1266a66c39438749a580ba63263da74984dd3f1891baa70b83b600e77b72f72c04e164e1ddcab73
#|a29080cc31ed1fec9102f8b0169f7eefd63b166be9e373e2f7741d42fdbcc14ea448654a1f6936b597b57bac1743a253
#|c8493985d76244a7486a7016eba189e0e3074589c511388f486937803c0b1da05630e3733383b36afd0ec0132c44c063
#|f6f506c97f9f6044a08d8c0907e8d67b6304108ca941abf219ce53b6e7398128b42ea6464880e710da01b4230e1d8750
#|e8686272b07e3df5098afc04135a137d3c206e2131cce5c9573dc1563531db9b276a874b15d6dad7d544a6a1e162d210
#|f6f7192b7a4cfebe71e320f8fb8a9e86bd2c5368310fb2a983a16804ac09eb79ba797ea3076c1c70ac5f797ee79a646a
#|d18a1ed2799f7e8de13bb4cddcb4e71df62845a72758bc821da75e9021adfb7202e31084cd7b0e3fbfd959d1b3e1fec7
#|84e5d9ea17202d5e7bbfff28e5c742dc1b17309ccc5eca0737e75e80c1c31bebf96066e1d761f0d76e0a5368127926dc
#|3ec184d694f407dfa45353c765c0ef6e99ea2fb77f6ce71ec980b8562cf47591dbf3f5838a6749fdd12814f362a178d0
#|5c28ee2cb244e4d9195786659685af961a78d56a504dd071aa41c907f3aea60a5505a29e08ea736db9ce6bf59d86a426
#|1de708cb1d21f57908336ac9bdd7245b2738ec70ec92fb815c3652c27973bdfdb4530874bb15cbe7b55fe495e748d465
#|0710860d6294ccf83545507be309301d5b6e07e3192716dd6e643f20345562d8f743ea6db2231729009464d08773bd9c
#|394cdadac1d9af3181d40eeee1a78ed4c83b0e9515121ac90b7ced73f4e71b08cc631d13b7fe1694ab5fce763987b02f
#|df91d754802031e3cc5e0fe222237bc64fc74c1ea560bafce645edf37b8735f8a229b849fcc3c277d0a52332a685dc3b
#|768be58db64ec6114c1a97a23a81c37b067db56eb540c547a99aeccd0b8e2a4753fd05bb002c24d9f0283a1abe1aecd4
#|f9c530ca0804367c2385f79aef3da88d7560f6d08710ed4f55195db8c9d5bcbe50530ce4f73d991b485191b97e2a247d
#|eba77bf686bef1f0ee3bfc1ad56fed8ffdc70bec0db0f5ab54d74fb085afd1c703ac4fe0cbb90d4f203ad91f0cbe6305
#|c4ddf57b24c6e2bc2d891f79eaaf738b4d8bbbc5cb08bfad4845e9fbe2bb0813dbf8f6fd26c27942d7f71f6d8b0be780
#|2b6bcd748f3bc498f91e4323238d49162ec44c87cf95d6097337ba23ec8e7783c33954ade725bdcc1fac7a82dd05f248
#|3b0b131b9f408ff33c2b75f3c2f6f6f626764be24ae47e012f22786a780ea55709cd67c6291c7ca75b705542935fd877
#|d3b57f5555503739ce3c6406d06eb18a864eab94552348a1f354ac3d990ba5255b477a8bced894093c1c8f60a748b9d3
#|bc6f677967e92c7eeae122f13b7510b96a6b197ae93c45a6354aab3ae3596f7cb20fc7b3c072ccaf73e484f07079c616
#|82bf7514a2f1c9d438c0c7472d5e3d5c7ca4d2ce9ecce854ac9d8cb58b084a45ed3e4ab6545446eb1c519378782432d7
#|c74b8d1b452de93ca569a873149cfdc552c96e1d89e86a526878982d569b9d31d88ba9c1a2aab2d2026f6725f0961178
#|8b72c36277df1a150742a83d1c650331eb731391cee2a71e8e71baad3a092f16cfbbd5bcc55671646b3c1b28275f4862
#|ec2c234a98a65e2cbb7a0c37cead45de98b646edbbd5ecbf9d517138720bd3ecd618dc769a8fbc5814173ec26271ebad
#|8a3c3b8bb78a8f47d9c0c3c54f3d5cdebde3e3149943670c83e92c3eaa8448c69485b5066cdaa8330a4cc8e1f7c1ce28
#|f78fef9e1f0fdda2b3f80a5f3d6078bd57545a3c2591a7b3bc1a4fbb7b9c62b8cc2d3aa3b6e88c72ba87cbabe7cbbf17
#|447a10c4c98f1b14bdd5c04f08cf5b15f9745ac17be9672dffb5f63cdedac1e03a3405b0ce2af4e7895312114ee1fb6e
#|11140076d941e7b76e613012d274a3347c998963b5d956b723f0dfed300406c000e6011f7c9e01d2ae86ff6729fd4368
#|8474d659fa1d2521c7940f59f27cb5bd8eca0796433b0f7d310bee6b0f12427f3f9576eef07591a2267a2187bd971194
#|a0db093a2114b299f3799f7372876314570870217098cb15e4849d1798bcc31178bec3d123873f4a7dad5573d17d9fca
#|f99038fe7d37cca4c17a87396557366669dfb97417f0bef8662cd8b06bb4e1b9aeece326032e8cdbfef8212b609eb40b
#|6fca809ae68a1cb6d8be88b2af6f1c76022164aa1780700411b9811186981fd96ee2146be2f83d64a165affa3e950981
#|ccf697bfef169809333c37c2f638ac48d46bfd2ba6b1c531ad101b8380092d897bef5bc2e33c5b08aa1c0ec60cb3b626
#|32bf1f232013e454cff3efd3ce2eca06b487e8c853f4f1109b7dca8e4b9603c42bafde18afaeadcefc96fee97cd0faf3
#|fdd46030cc4ac6ddee90a571d8613b6c499b2d4b4c06276cb9f5500326f2bf15668a031bc51366d2cfbf6c75bb3495b8
#|8580c0019b9cdfda7276d3c71f9479034c3b2cedfadf373821772f95128ee7522293f2f87203b5a9c9c149de46afe7e5
#|dc7d9b090fdeb99b09c3a9ad99dccbfe230019b96051169257130d202a10faa0b54cb67346f5a243488fb307dbb9f6d3
#|ead16c4d39614c55b6757d22c3f3146c7d87132456d319231fb1d6b4a1e3108b8d694370c301b9c50e8b69125c3bc9ba
#|c3b5ec852fab533e1db788120bf3403c7747d6892c48d6599a82a4db8da8439e35b3a1950f2e2dc207d5e5735dfd9490
#|88dd0232e94bc9f159abe0596a6ac68a062d0fdb96561769a48e166ad8f75a827787178abfa3c83c411f5282d2211ac9
#|09ab97baf54d2c4d63175bc7564930ec14fa20cfb4135db737712929326f529568909b3641af8be186da36e838c8f169
#|09c4bf33d35a7f5eda66bab0848add54ae73cabf43c2d7a6a74356acfa9c4bf88e22ab6eb5e49e3eb8a8d8927b94ea6d
#|9073cc2b12b94f59d97f7d397b38dbf33c5426af545bd92b6dd2df7ebd7d9096529029d6d1f60eda8196c02a5ababce2
#|e648fb79da7fb93a4bda15e3eca0e63127354180ae103d4cc82f2f746f6d4f7123775e68e047e68369e6dd7cedf85f3a
#|982084f416fc3dd22b3271ea8adfb91a5b8a73ddbbda71a4307b47a8a2e3981c0f8c71eaedd4c27347b6defe76ad9f95
#|304049f93b9aad88a09ef10ac787be3432b5bafa5aeb85d47fcb667eb099f8f2c42badc3c9c1d90b93dbefcf9650e0cd
#|7f3d178ef0838536ef7f3db7391c39b5f9d1670d05e7fb56e1bcb8a226e3d5d52ba073eef62cc4fc3b94ca0a94752f6b
#|01ecc3ebef658358a710bad739467bd3dea724046d9fe7a3e54e60b7d64f7d996ccebe5c784131f579ad70f6642685d4
#|f67c2af3634f9af212674823bf765ddebfa03acbfb2b067b30da358342f18323bf75df63d0d9fe4b27f39d9a153f7070
#|4923e43e5bf0233e954ed236614c0177380520121b93b4ef30e40b535a943a5a67d756505af7e798c460e63a72ad38d7
#|95f1a5856aec55b716463ce31664f6acec1e90de5c5aaacdad62ab904182b18d789a53ad1d172da0a3756ed0497d6136
#|e067eeabe566af0d8673c541fcaa2784b179baa9b9ae46ddd2ac7f91f428f39e11c8ec5db4b3c6b3d652e05377a1fe3e
#|4f979e984c3eab24af3b9491b56533106779fcb5ef95b4f0cc4c02afb2aa26ab0bbb6ae585fdba8d08acf70ef3256bc4
#|43c5174851028c83bc261e1a217837d5ec7b4cc5efe90a984cae992cb99320533a772158521b74ee5436923827f03b8a
#|b3864ead61b08fad52814cfd163d768b7d690be9718df838e3820c70eedd348885b98fc9aa648f50c5252d84551c9374
#|0ef05d9c40e67cc96fbd6009194c656772a51cf0acacdbc8975ce626b356cb3a5a6f1082d7b9d308cdcdb973d6d996f7
#|6822d09abd24d8942e6977bf425a2bf3d462faab10cec233c7cf9fde656700b9e65c679da32f5ff5a7767cb8db093a18
#|d6d6a08e4e8c980ecc62f3c3db9d919d7ab7eb27b21933a67d9676484b60156de1f1f35e18fdf780b8235b3869afcbee
#|5191d5c33ac91ba5e504e7a6d4d43be86507ce28d9c317ad4bf023692f1bccc48c7b7799e37c09e1ae5f41ceba934f55
#|bcd27a6e78a4e2312a244035b80b46293a9942d38804a5cdd51bc91277cc44ccc39a28bd772bc29146dc1fd4dfc5a6bc
#|8673d4bca626b5dfd076880de61a3ec691d78916b2c62cc038793c26da9a78a4ee16dd590dc899dc67ee8cb207ed59b8
#|257c9e75de45c9689dd9985f658f5cce521afa9bd98189f65c9b91d2d0bba21608d4be5410c27e510843a84aa9c93d26
#|9528eeb42b38b275fd7daab3bf67e9645babb1abf763c79c10b457e9f87ba1e1eeb36e10ab7fcbe23069a77be7c2e097
#|0fdbdcc75585fe1b9d5a6bf0ebc87a639fc28c5039ccd8831f9d0b67a7563ce66bf07a1b1f7f4d54e09d6d7d5b1b7817
#|6f0f8810e4cd67e6b8017c1ee170ed9fe909b5eb3a9d4678ed4ad2160fbcd75f2fa0119c8b522bb6cf10a865ea2f9503
#|2fcde30dd738fd29cbb3ff07e97fc3fa4ad5f3a9af54e772b9e60bad5bc9f2ef51a59c7b99f514d2cb72dafe45ad3f05
#|c453674e53cf050a5a27badbbba28e36372478df3af33b047986770e0896f42f4b4de5427e8af9c5b65a59206bd0c15f
#|f6aac8468b6ef01dd09b7fe17ebaddfc9ad9f8ece31b0bbaab752e702fab97e2a7e93ad08d8c8147578c933a630f0fad
#|262237d93338db0467d8b30e5b3373890bfbe9233948edf5763f357e69ed226b263eb224dbd76867359dfa74ad5f52fa
#|7ab9749a357d0788f7d3b5c1123f6eccf8eb4fd3c37a3725d6b25367aa3ff61a92708f7d21deeefafa4c77752171903a
#|d3fdeb54a0ee6a7f641b45bba3b6b8924345eb42fadd17450710deb38c55624822d88f72417849b03faa2a48361aab02
#|1e7f363893203b3c6a4d525343fcbc692a7578d27c9f25caf7c52b0fb93e984aa9e55e742985eb281c724d97bbdfe924
#|b62eb48892f2293099bd61a1f64e1762156b2451f0eb18efd8becb90c3e6d64f5b592b88225c086b44b3e1316d0d3a20
#|6957d6069dfd6c040625b3794a317849088b9c0b48ffb1197637db28f246bff9be8c49cbf1f51ba74edea7e857357eed
#|a1365f9823c82bbc4bb936c9a1c84df09a9bfc3ae16eab7007843e3fe3fbaa83db415de14fb9853e697f6307f2516ff1
#|0dd66daadc483d460c03d6722085ca8c8d83859bb22def0e9d1cbb957fc93a07c6afcf4dbdd3ec6207a976eea4b09c75
#|089fffc3cb80d692ebfdcedd1413ec13e4ec5db0073ab7d7da12e57fd395c1d077d64fff0bdac9568d23239f67b39fa9
#|8d554149af6b70f41b32a89bc025991a30bf5b527b54fffd1db2b7fdac032d8103ace35b63adc0de5d62c4fe1d1db964
#|aac74b8b35acfdade120dc0d7f2bfaec5ae5ec8f65aaa173ee84422228a0d5fa1456d2542b4b866ef1e51e5bdd9de08c
#|5b64afad2e3c9a04f879f3544d5535c8d6997f9154a6ae615eef5d1a887d1d6bdfa55384ecd44b5c58f21b8abfdcb2de
#|b2825f2a54611e6bd71910de521e2598c75ae250c76ceb67b60607e067761803dd74f65efad86f1b192e8aff90834f4d
#|bd80f7ed77f50ba5f162c5c557cda37f4f8fb9a48562c6dc2292252cf6486489e726dbf837eb16bbf0c79a483e57d985
#|ad25687382bfdf758be17715fdcd4d62091326ba7c0b9361e0f16f58b74a5a0b51cd5ba142784bb7cbf583392e55ed46
#|059376e808c5c92e7c9db4d6631761cc86e92b425cc9e444f8f1ac4187b4d3739308be0f6e610a53f8995ba2c342a77d
#|cf46e298ff621bf161105a2d9ac08c1df7a4dc488ed3f63964366476fc77234ee1537084e58744c37b8bfe122e59fe2f
#|76a12a78877ef4d1fa37070e720c99d6a28d8741f51c40e63f338b513b0e34d55932b8ccf1b97d8b792ee8ee981d6563
#|5621780a8fb63eccaeb30bc87d768ab43d8fa652ad822bcd63abd498fc9dfa2c7e8478b55c0ae0766155eaf74e69011f
#|239b30232395e9141c42d60ad18946245246f23ea1b9d40ee3ed5e1d980e0b5300b758d7f723f960551605b07c9ea38f
#|6c21d9cd941025b1af8b1769ef8d8aae3113537c34f8740dd723fe04cebd5658e67a4ba1a3b707fc1737f61f43d94fd9
#|eb6214306f959786c012bc3db743882016a8a6a149d9f6a2ca1bebbcef989039261caaafca6f2135634cf2f8735b20eb
#|4ebb10f320c171da2e65466e42e3d0962bb839f1be599ef768aa162b349cf980b8638dcb6d1014ca3e5e0827ea6655c7
#|868624eff303f6b32d00d6d9418723bc6590307e3cceccc3cbfd9e48ec8da4cc360f5931dd6aa40ac5e3453a1a0fbcaa
#|a71cce3e1fe714eb6cbda3f5e46e98672e0b176dee216d75fb8cc8b2106045cd78d52ade8a77d9d1127c39bbc8cf98de
#|8d909d3171920a57d9055309892adaebc0cfd8c2f02b03a7d39428d87f8bada9cf4d8537c4b16eca2d863d373a8481f9
#|63bd55b646b63cad4be32f380b797c585e4c287b2b46bd6d6fbcfd2d546fc360f815e967a2fcc3930521d592f0f1ef85
#|3eea0084a709b0cf55accdb6df4848b5efa9c6c6d96f0b12e38f29ef33255f55deb2346187d70f6f893794a2f26609d7
#|3d7ec72cf9a2b760d00de12dd2b4d4770bea0827f2335b1e5cb47051904c1de45ca6b230eae60b60cf7f412f0a9d10a0
#|203f5c53bd2eb452ed2fa9088c004a33d6c19919844b86cc92b844da19330efb7d0a139ecf40b092a0df2eacd5166978
#|eb7b7506c93f6e3d8fb9b3c40fc4e4f030a87df3b0c1faa7a2de3c546d9cad75e71179edf082354e7aed00d17b1d0bdd
#|4df47f00bddf57af5232f23287e5629470c9d997db4699603b170679d5c444dae6881d3bf8a70f2e5b5c56f5db72c05c
#|983d6b95ad11fe4f6b0b235ff66690914c730a66c916f39d49e035cbe9d989f6cf4c64e0224630bdef4c04b9f13ba636
#|9de1a406bcdd8b9ca2dfb0a437218f3b0d37067a6774dcb326e284d8eedc840bc57bd94b217cb3031bfeaa756b7f55f4
#|e52bc44e52ebe7abd1ef2d43e22030d159ff96e9e608656af515b8b007de60af89bfcc4836b9cc09661deb29efc1c330
#|8e7f4cf6720aa473a5f8f3b2756884c0d50cb38e3d8610019c315e340558f5106d772a0cec40cbdb2c2b4d4162c0c43f
#|de9d6f4d06a5b52d74e14314ea187b30d222f27c397a24d04a996941ab80bdcb11668bb2f04af1a77be348f801cfdf0b
#|90afa4fb4a1d98da61fbed035e70766841b02db4dd453b2d6c361f2aedb90c998c3f62feb9e11f1b7e0433ceb942e86c
#|4374f0616164175350233b17b78a4762d89b899fabe9a9af46c0f53e573483b948b957b39613d9cdfad8aab94d469a74
#|5a34e97063be1ab900b7e4adf47196ce8c9b74660c2601045b75360cb3920d83c1433f2f32c6fbadf4f826bbdd81ecf6
#|4964b43b14232483bb9870eae82301b0907fb40a7d1fbc02578d06ae76d12520f97fa4320182047e0c5b78b2e16d658f
#|bb1859aeb55d3a7b0b37b6cb4533bb9ae90b309f62029f8bb45ce7096b77d38e14365501c21961bc0d061d1f9f87bb87
#|98e33f4495880df221fa0898931dcdcfca730356e3d54e3ab85304a0cca71eb6fd363c5e61fe43e2158f004545aaf053
#|c4894e3bd0d176b2915d4c9e26de1a755e6fca6e30d88620cd5c6f2e5a92467d1c8ef2ba3427c5071c0dae56b29b3632
#|4831012735ec7d9c5a377bcca38cb613f917b4ff5d4c64925548292c6f367b356e34b2b831c4c2c58fa930712419e345
#|30cfb74bd3e552d018e3152206a1fc132555ed42c6bccb109d781afa4f6270588bf28e141fe098ff494c073c0db5b008
#|af162a90175a942a059690400162817e8b5812f03ea8b2891d1ce019162d9b44851239eca736b08b99e2439e0f40ea1f
#|e8c82e149d7068c2bbef4296ccbd724874d2ade60c8863721d1df9b1e2ef64ed262f50a5547500ff7522b79c3d2ea8b9
#|0cae6645825439488f73453eaf46d9b985318653738b529c3cc09cb495a9b85504d0e60e8af680175823b4f0d8425761
#|2f4b531df142b745b49fb922f36924c3b4123cd3a1a7c04a49eb026f1aa9189f8e0740f0af075866e7e9639758994b72
#|bb5a3778b9ce0d5b74d520d77b9a055e988204ddcc34a2d63f307836abeb9a688a6ff60ae98f9b13646d9e92782ec61e
#|71962344605c0e49590fa70c69ea0c2f90aa894f608fc014a790aaf8d6314b6e6dbd3dd72c61b5de4e8b44ce7602e3df
#|e20515058666d6c153ada82c511d0490672211bde251053178c01314aa56b338a9cd146320375ae8902a0853abd3219b
#|c6c9236f79b0bd8a690af0c11d76b05d480bfdf8e99597c77514eef30a89af898588bcee9ac9cb8f4de2f23a44e18bec
#|f121ca5b9ee9e8299e201829a90e6ca17930b07fcf7a9af5f9ee4d8c01ee4d0fd16200da1611c6780102f49f16259067
#|9bc6b9fcee8c7d835697ef104be5ba78c5a4ba51dab03be4a35dac23a5721cc61f610bf9c1717adda5448f740cc9cca4
#|f0b2278c6cf2c296ecd285a9b412b57e6c05f01311add1d3073a9e2ff86c9358dea72dfd05106a80fc48bc79087fed30
#|abf830b89b6136d178c58ff332f55355ce5ca15b3dcdd566ab27c86d9b4eda92c0cfa01b9d4f176e63b2dd86844cfa5f
#|f482189b56ca2a2960c238c4ba99a2f05b699fb7526c04b379c02b50dec58a4fadcab8256025c220077cc3e20e883deb
#|11f33b90efebd29c56bfdf37bc56c2577ec95a6615ff7aea7254d8cc65ece16215d3d796a97847bf432f23694aaa0e21
#|7f9f4554a0b31bdd4a48fba61996da42873f9ae08432d29c0806ef8c4701e00d57d8f74428034b3deb17b4f3011b39ea
#|c8fcc7dc9d2fbccb163a778a0b8f5bfe3f11a8cbef2c723b2e22b2afb4e46d47c079dbd32825ce16c56a9020107e96da
#|1ab876518eb477d13ee6564bf384559c28d4edee818e57d8319c8896e7a5765c2d8c20a8b6412cf3dfc1aaddc0234e50
#|bd93f19b6f0e1e01daa7af20ad75fd27ff1d64e86aa4faa4132dd2e30c132f596e6b70a47e090e4b9690a349f8d73c56
#|409830dd21adfdb1c1135176fb73b74013436ad18d1fd0c137a97d5e4e074fd83eab7752dbc032c410790a580ef0017d
#|bc87f689c4c82e3ee55013922ced6e2db2ab0f8f7f0c8d9c26c9fc3bb06dd92a9ddf788278c971ce9996518fcf03e6af
#|bc42947bddadfe7716eea0adb62f84ed6e7eccffb71a58f27c97f51bd75737289db4445c6fd01112a37e4e3b1f50ca60
#|ed85dddd5801bcd8801f12af206e803d9ba811526057f7201322ac92f61ed7021ffc204674021ec2f95479bbc7a097f0
#|ec561874f438ffce37a5a723ba239d7b3cffdba43f10d39c94b0709ae341ec6da7b8ec4688137892b62768db4913dcdb
#|4e30c5331a7f94925458688d7267ebf72b5a13d639f5392e6a481c35992ff0fe3d761829ee89f744edf5018a1e04f9b2
#|195ef26b19fe182768dc2332193314a86cc44c4358ef270c7a57cb1b501351df41dae916b579dca04a6dba598ac81655
#|62119ccb1381e3381306efa21dfba68dd0215377d313a9a4381d60466269d16319cc2dd0019af700e59a803e5f289d62
#|39d5dd9fd9f45f8f691f63a6ae69d01e4a3addc6dc7d18ed2effad8b0b3804786afe0d2a17494bdc8a7be86f98a68442
#|315144a1586ced7aa75dc8ce38871248e4ceb9d3164c4ba276c22a985ff84612659e9d5b6bac3b33c1485165e19db16b
#|c21362822e0a4e181c90542f47cdc5db512fd675e06daf5020dd6307ad5a1d41df0fbf630287059fdd78860b391a1eb5
#|e2e5c54f814f47e693ac0da4caf22fa109f50f58a67485f995a7390b1e7cd7b2fda3511b56cfcbd9b869d0e6be00cb21
#|af81f1036fc55d91129accde7091cb4f17874e78b42feace72926f2be1f73e77cf7deaa52f246946468f322f7aa74a62
#|aa2f6bc5f5268a333c3c9203b62664f76c15974f4e08f58044bce7f6146997d17e6bc258e8f29145f3a762adc160c2bb
#|541a7c132d77ff4b4e9a25896cd18aa96fd2c13b599ebdd30e0be93cb01bb56cd0ef09837eef418617fea2e984f911f7
#|ffe015b8fd40bc27aa61b0b94a0983316cf21e760de4779948ebfaa57bb85883e4f7c10f58c17f4b7d2ea4cef40dcc0b
#|4ce84e493b5ea0e2107f348dc3e0e49ac28d46c2b9877e43fe3d7817cf6aae2998d3c87ab4a9185ee615f1be480bf7d8
#|066ed961fd7b1693c0dda31097eef28a78ef1a49e7440cd3f2df44fdf293777a45c7467e097d7922b549aff08ae92e2f
#|b835c017f57c40c717970d5da79a42d748ac1d88c21c087d2c6ac781913b609f197fe52808b06b240ca6286a5d3166fb
#|8a5cd8153aae2a7ac0bcb64be977a1c7ae9368d2312d7944ccb8281bee1a69bbed3a29b61789d0176f497c631b304bb5
#|6b446d2cce9272ece47488575da77174ea2a865ab141a92bd472e2078781931e13463b20748d7edaea1a2163e81a8534
#|34a0c0e2d0c7907014d34efa0c616465793167a0bcfc15be7c2006f20052e5806176b1419e03b1371a28fe8c213ed867
#|c65f39a23ede55466d5cd42e214a040a7d66ca033176ecd2b94078e01dd03d6a89f78d5a10eb3a29216e444aee93536f
#|c72c39b468f1118acdf27dca922e4aad4f84253a4c9316b4a25b8988e3ce4adaff54a5de1efd7a7b4484394ac5241642
#|57a80446f6ee1f47bfe3ecd2a90d54c260ec72ba043f0a977688218530d9a52babb4a256475433ee63fd3e34d2c5226a
#|e4a18af594336c4dbd3d7af5bca97aec329f0256f1912e73256cba1dc4373cd3140e26bc3f33069c6f183c3fde7202cd
#|b131cb61e0e2d8cb63325fdac212c4559a842f8e8d7f3efda0feb7e3e1c764a679e414777e0c285698b362cbf3fc188a
#|8ecff3687b44f369b9a44c072f99667379149a150025e29199a714625ad4c531d646dae7f9e545add3275e1515a9ce3f
#|e9d16956f1f1a7e4a0a4aa00038c9c2f0e9e2f2294acf462cde9e2188a96ace2fc18da2f2d799d5f5edaba38b67c6615
#|23de914d434529a82864c9788af2f4d1d0694c578a74f0f30d71ac283d96afc14ae0fdd0055e933a4cdb69b5509449c7
#|accf4f9392bb58098fb10b38636d3d57b3e269bc28072956a117875e5731cc8a970147cf38e384e266c52c8bb2dbcb2d
#|eb5b515637cb0cdf66f02ddac64c1ce1612a4e221891babda88c5354b89e5952589352d2f9f10c26e6a52ce456751ade
#|a43ebc61f0fc28e271e0f262904716c22ba8f38bac194a2ea566c51e9166c101b11bced2ad1da57abefcaa32bee38fac
#|e199d4316b243c7dd6495fbe7a24b69692dd96d05488d16656c00015e19466d5abcb3369d58cb7fe899af196a8d9937c
#|aed5a7ce3b6615cf6751e1eed3c5d8c9ead1945b4cfcd5656ba1fc5d5697eaf5e1406edcabcd1bad0e255e549adb52c9
#|5c7f5a39a884f22626fe9662286f2992872df170422026f35b0db9724b19835be26d6d12e3963f514fac148715155464
#|58114545141fea336e29fe5256ecd4969110f21603e7f8925831e0d307ceb1a3474ef2cd7dac5d3ab58a6985c06b22e4
#|9db0c721c707fc38ccfa471cfdaad22884f0c3973756f900cb5f7583e54f8bf84f2bbb9bb68e3c78c8c2a769bb21f37a
#|9e76b400dcae9f9ee123dabde2c827ef15100e590584d768bf80ef152d7f49054f28c8f8d4120c3bd65f5505c7241c4a
#|6734edcb15a7c5f15e5888cf8e1124ce23a700ea12d6738c4e9eaf728225f0b8a94643474b963f9283a7dd8026a80074
#|a48ab41c930e3766ad25176bc69933c747da70cfd41ec98643143d8cd417df6e8fc43ea9648131cd6f587428d5f06e1d
#|74230d0f5b1d16a6646f718ccd64699299c5b7b11368c45a9b73539f062bfd2b645dafd12f6222ed2fcc611f3cfab8e2
#|aa18871bb0d67a7d066e3c173ade03d961d7470082afb9fe2f2373fc834e8477f8169808f0ff91d26f1f3f8363eeaaf2
#|0d20e83b01ce31876c6ebda1d84983736b6f95f5f74e563dc590a3894ed96b361384af3d2af8e9fb5c928e40c19afd9f
#|2539483e8ec7b95b11c9e4919d706192feb6aa402c30c5d52129f4085dc5092e77030a84f2216a27c79c88fca83ac8d3
#|14fee058d949d5a49d5d33ed693648e0ef2903b99f7aaf67e69f10893fedc40a3b52461b3604847cbc8010336e649ccb
#|f129207311702edb38ec0583af31d7d865485bffe008644967fc05592968981247305ea54b612c38a869e83df6b8f1d3
#|9a34f41ef5d6dd34448055482182172a3dd58b489bba20a146f85e6a395f9dee844778ad54b92a7f8182bc1af0df3357
#|2671ca922794dddfd3e50222815e940b429817c29a387bc6545bd29a5695a67a032a8dbc620618ff87556185c4734883
#|a0bb3d13379bf2f2ecb10e0e71073ddf6d0f59813db7d7d783a9e7ab7cb8b136434c7d984e3913b6834984a57e1278bd
#|c223a17c78fcc4614a30dbb0befda2cc911abf9ff2660efb95f00fb253bc15890635f0be90aa217ab1da7c56876a82f1
#|cc250da4df93bdbd67e18c1553fc91dc4707d5e4fef7acbc7c8e72ae32f9fcec941ff13c63f5a295dbf615edeaa0d5d0
#|2c21a7137efccca370011b598b7e9d17036fbad6023648eab1cebc51f0234f53ff0c8bb5509cba25dc234cd591a93e97
#|ca9b69dbc76b1918f1927bf4eaeda2ae48329a8b444d103c2a2ecfda9e9d40da6100c7ba34e13ced051bfd022d27d999
#|5735ef852635c906f820c03cbbd03fc88e799c6d344c3baa39bda7db08fac35c565548629ef52f25d5db6f508b1aa691
#|41adb7878bacb7df174b8211a9b75f2bbbde1eb68c36f60f4ed0c94ebcdda709899b1448f647ff05b927318cef2bb5c4
#|3fd2e2e177e62b362c7f421402970f1eafbf2887c70f387e515147e1001d39c82493f96eaa8ee69a2790c7ed770a7701
#|bc054faca0c77c55e1e03c68f724ab21868319cc5fe2cbe7c19a6c58d851a6fac570242dc1e364f0f0ed0ed0f94e6d90
#|e95263db7140034ed289c0437994860ec4e4465a18647bb33e9d190e2e0f24abbb68be8d85c3a786cd61503b55d00897
#|270a83a0146d18e45be30a1fd7fffe6169184cd36bd1016aa280b6e22b9e5482deff4b3dcf07c441e241a6884dc60fe8
#|5e9224af73b101bb37145eda6cff620a876bd221940f223f0aafa0b49c08be6ccba1601885a0901c117f8b575de31647
#|1c63b57644a10fc4b925600686dd0203e41168924e23951b740e5981e88678654e6a8f6bbe565755e0967788579255c7
#|ad202e4df016014db80f029f38186a23ff8c4fe686d8b9a483f38b8656b66974072168c35ea08ee056e205abc8928334
#|f5a42deb6cf40b8f1de837a627db854715ce56462ea6bf7479362572368587515f822e65e46291da3e0a9bcc0c5cac1b
#|5c29f2bfd2b0769b3212f3e0d2a9bbe94202b7d1ad3be8c84a061d0c1ea2e7ed1081ff1472ccbd9a8ae40de8dfc65601
#|f05f7c26fd87c5df805e4379e69880ccfb0f233a6ba28ed98fce1887cf6271b6c5a0109fe6d93106bb740826d305c3e0
#|ed36fa9bb3f0df765b5cdfa4bb687f88ea94ff235e17eb7423fc362ae16d1478671b9203873636a2f5be3686007dcc7c
#|1a19e711dac217f5aca2c095bbc90dd0ba91d987f87897289f87990cb789d2d3c68123149fc0c4a43529e9ff30f4c322
#|ecb0ad1f213e3b10dba4f309c45ec876dd31825213ea6f63f12dcd1ecf468ff0dbd32af1343b94b4231fef5278e86296
#|d3a513ecc5486b696636dcf0f653c8c7f61a35cc725349d3dfab6d43e343ba254d28203789f12a3c86ab5e4338ff265d
#|42dc6426857d8c0819f9127a04f8164cd1a054c0b47d3afbaca085df529fe0fab0891e61131dd94b5b95b7ae1891e4e2
#|d0d9a122e312a7b64b945ee4be5d3a84dd2caa68b98a931fdb50105b29c25da8bf8a0a70250b14ab1871c8262b635860
#|93818d6dbab4ae66319cc2da74f94b4d5e57d2e4b5563cc54a74107ec0a292ceb6914e55a6e5db4211b685a6a1c842e5
#|212a816e5d95d2119522bb438b13b56a3255269165095f125e903cc4a2687f3ce623194e1b64ab1d6c5346ced6f91744
#|5429114bc497a33af33696eca4d4acd6961cb39b19b69ac731aca44b6e71ada380ecfa8f000fb87eaaf5fbae2fe7db98
#|097164ee475fb10b0eb5d25c22ae624ae916a14b19c191a79be974a56e16f6fd150a47d21409fe9837534dfe1013352e
#|72f20ae65fb9415ac9b3fcd245ab0e7e8a0e46842f3195fa67eb2af69db4b30395eb5002718f5815e5386bd861b5aa37
#|d5e767c70e444d66cca6d02b8c3ade14a3de6e32d4db4d4aa06b62c7e7c1015f79762ab125fcb2b32686079516c947f5
#|aad2adbbaa5c6c4e0d31d32bb83c0f0e6484470618d15e33778ad2be928e6051f347327594f6dbd808a9ff71e2be92a1
#|4d760b4b5a99b348f66fca2698bd56abc00021458a4c7ccbc0a478670d130529153a6d21fa1d453127326169ab14e0a4
#|531c9f942c2cc453be1c9cc2383079a568e47ca39d68f7b596cc8f20045bb864712270701c9ffb5158e68f21715b855f
#|2955250ed7fdbafa04872f69242f267d88d2bbc410bd8a76fa195a7f796170c4ddb9a8d70edda1f51ee679f894be2469
#|8ac1a40abb4b2a8f77d3c3ee8e2a864709d42dce2eb2b0945e0ea4432bcfb343f51842a7dba032e9bd90a4dc4f44dd91
#|8744a5f3171ab0444dd60069dbda65fb6d3f6d39488fc3963c3b25e90346de457fb67597085b1341c7f5a60483aedf6e
#|3fcf5331fbcb63a01fadea17812c874e23dda57e5a0d59abae0adf57bb69c9dca62933ea92e3acb38ba906a08975e689
#|f8bc83b75085c025c085307f51c2240495ff096302e2e1680f257cc06891a2e88f27ae61ab00564fc72eb7f0e8ff1d50
#|5cab5590497792dc8e599a41956718f10793bee9427f976806009253dc945934d1fe2ae90cbbc10874c6572d923c22db
#|7ee9ae84bf9c80eb6e5d4eda098399a91f993ec51f21ab32d3cfb0921d678d0d70866dabe63a872f278ae0dee77ffa94
#|8d93ce23d5855d8691936287cd9c558b1d76c6f58ec9b5a173d6fdccd3530f91764ffb06093340dbec61b2a92e0d59b0
#|a25dd417a0258f84cfdc8ae7f1e900369f9b214b7ee1fa0bbf3cd66f6f4a66f87633ee7786d176d3c7b9fcec646dc63b
#|1b33337161bbca0c11dd45c91c696bcfb0ddaafb6badadbebe92443e35926031a93ddf5464e5fac88fd45ad6ff91f071
#|e8c2dab1a9cc84f65da26aa6d76e269d7eb2c58f1c3ca5153b690f50835c1e1af708dcdf63637fd706aee331c2dd45d9
#|d969ddaa62e3556acc86828b25a2e3d5ac4516e6dfcbce0989d291916a58e7aae991884e3372d7e1e8742c94379390cb
#|094a691a88b4e1283c3f829cfb75466252cdd4f58e6454d5d58934fd280588653932aa19c90dcb18cda57680c32d84ab
#|69ea252e3e665dc298c753d33ecae51992eefb93968a7688e2dccd7036deeea6936144661db6a474c9676f389c92a6b8
#|f62fb27bb0318c73c7738278c952be960d121912b4ccd7377251f88f137aa48dc8e38ae4426bcf16b2b076e12018c03a
#|86b09c915a5a467943f6f57db95a7604ecef4dac9899a77319c96e9b44011e17e59cd9f0a55dc9e071296223ef841524
#|fd228e5a8a984eaafa788883ff82a9f24d5475a812c345882a813885c443094d686a54064b0bbcc5168a2ba636c42914
#|63065eedd14624f08ebf391559168e76e0050dee32e8ae49a9f325dd5d703855471d9fccfed49a011d7f2dcdf58d748a
#|87cd6174408290baae619768035c028448130da45b2940508d64e638fbe42d696bc7d9c38af1c3aae58af9855c618e53
#|825f9bee105782fefbbaadb77fc3e3097a39e5565baf6e4d08e76d6239c51bfc18fcc31437c2c644a182e28ae3494aae
#|4c06bf48549966010d3e93cc3b67d80bc9bed9e44dde98d94dca72c954b8357a5f4fa8c62959b88908d7c5afa06e441f
#|840e374e50348c6c451d4c3924bd8eff86a74daf3c6fa6ce69d89a88881efdc942dfffe02b9d3ac6467a56f49852e772
#|cfca797570f0635e90afb9bbe12540aa367b09e61606672c6a38ce6a9b632cab92fc02aef440c2f2a67e01e77d42617b
#|eac2fa8935fd49415c64aada3ed3af13ec6b96865e7ee324ac7ec3159b801ad68699d2fb3d99a61a6ff557f5841f9ab8
#|55404ce3683e88d9103849d33404d14cfba6429b6afba324c3cfe57f1892de89e06852b81ed65de135af1728058ec311
#|d294c2303212ff46990842f4307d9c17af0ad2ea821fc1f4e6a13ff48d87eaaa25bc767848a91678e988d91e7f533624
#|2d8667615354395e0cb721af478025e9ba049dbfcb3912db2ae645cee66134426653b9251725fc7fb67d966a6a17ed60
#|0aa4759ce6909745daec9fb6c38ab75d86bb24c61ff1d74a215525d90bd3d9fc420efacfba0233cb450a8d0961959655
#|3ff026ad8dd549e8e7138249ef7921b314c9849f02da03ec4e2a1fc7b51a93565db5df01a84b5a9f700b8f33937ebb38
#|194c0170cc61abd0efb13e959de3106a71c05a7f3b746ab627497be64d7e3fedf99c10e8aa0e3a049a697b6d4d8ab4f0
#|9f0e3eb70c133f729e31ff2bce7548bbccb5f214d20838f3251c3cef14fa210b1bcde2fa045b3b93b62f250bbbf85015
#|74fc03260bbb004c70177d8211a97a30f74334d595b45eb583be75f3999ca5381a0c3ff5905dc06c44689b92d6904813
#|63cea4c83399de49a7a5ca6f9b9356a2a67e66322e6f8bd9ec32baef62aa82c5f4b13119b116a0b12a501cf08f072539
#|f35530c885836d46da026342c4e344e6795643eaa6d9a98f35555b00febf9aa6e6382fbade57ab6a06a78f9fd85ebd7d
#|1a41abbfd9b9cf99416a2d82431eab374c9be75a374cf4ac8f9e593bc69b58bd68e2a2aa17eeb326575b2f577b13ed8b
#|9c575c82b0f93e67b06786fb2967ea83ce8afb6339e03c37e81c74ac16f41802f3275643a77efe0cd29eb3311b8e9fbc
#|d0c38fdfa4a0a2dd909a319976c8a9496bdf9cc0b37d496b3205d25f30c3dfd1fa69fb3729c37cbc8fb613cef5c1dfa8
#|ca6f13ffa7bfdd6471af96aaa0536d9f3353c7cc86eb5ce8780fb6fb8fd94fe2d97495653d3c91741a6e7225ca678e4f
#|f1236493d7e2a98f8ef7d90ef019039353193ec885ef25c75c92f265fb7c8d474865cfab82296ff076a2a3ccc431401f
#|0649bffe071ef467d2c899f7fcb01944426a3f692ff8df34df1abd0078bfb1daea56c22c41e6ad1a63c91277fb45189f
#|c7e4c61a019987f12eba4b6ec134d2194a58d0920035bb66733743208fd0398298a96daf8d0cf8045a69fb03eb93a425
#|610706a193460804a6aef6c8d67535028edfa1dbed74823635f12cd269a9f11f01fe299b8de42433fbfa61f69f805eea
#|bfd5d6d45a977ecdbe62e235571454c0c5c217f22512f0ff6fc250a748b8b15ad6296649edf31489b3d53cda4214c5f9
#|912738097ff6273d9e4fd30a70cc15db679076b99276f362da853c55fd3587b42b361efe81bb08e7329ec8dcf5d3007f
#|707cc3b048504ae2d6cf03f696d3c4c4c7794a9af6c9acf5731b7092dba70e2585026098a1915d1233ea77ba1681c3d6
#|a7566cf743f18acd89d91ff3b2d3c6b55f906a558e863981a96514bae9bfa02e635cc11448db177295dfd97393976753
#|7955688e2c673c82f7e5fdbc5b48431fa976c3cb9bb4b9b691aa14b53e817c2ad527f60bd3787d92aafe9a357835ae4f
#|de626a5d8e9831d6004e447d423af5ed13a5ca84c025575843888e3378539c9a2484132c16b51a2105bcb61a516b453f
#|0b24f445081666013f2117219c60634260af508138058d48156623529f56772fd6f86d231d19efbd8c15f71a53dcb473
#|5d49712185ee4cb1568c534f6a71b0d6a06e24fab2a64f89c3c362a6295c344af801273447fbdfaac1f3be1b560a9aea
#|c0c6247b4741c73f3635e317e42f16fc223371018e75a49f759a57cc9e012795af03628daab932540585371f0931f2ec
#|15553363ecc2675faab2bae923390e69338f1e6e8cbaaa4496dc02b2cefeebd83fefd75509b255f70af2a368c95bbc2c
#|f4ad4baf50ef475d74c459740369bd07fdcb9475dfcde75c6869b3cfc6ebbc459bfc4e1f9d9d3d7e83b5a91e13f423de
#|77530beeb7b6582b325f98964a5cf17fb9168117dc9e860519afe71b7b7a660033b50dd34c97b5ec790dfc08d90ddf19
#|3f7191afd084d5b3793be9cc1ee36979b36ebf99cc5e62fb6409b23dfb8ab75c6b49d2ff869fccf68b7e48e993f648b2
#|70b4699b1782232f179d1a330322eaa2ab481f70b2a96688d821d743f2d894d45c0cb971a65dbd59dad65fce44596671
#|5510574965050efb52ec2b5e81b1322e77780bf54e17275ef5d1e3c03d8574f6d2631eb0adbde62cc36528e51777fbcb
#|2084be64d8ad1c605395ff12b22e19a4752e071e1cd27c6b31b3705237f578f82ecfb9aad35db8f6d2809966479b6cd6
#|7e9a190face5a9b33eb39e9f2efc6582653f397546fb84f37cb4f1b3176e62a4c8927af78621ea02a49d9d3a2f756e8f
#|3181d2efbed0d2c722f20f0edf8a4059d21aedfa1e67261affffd97b17e83a8a2b51b4ba4f1fa925cbd6b171908c011d
#|7f4036c248c480008d7d6410e0601204c631898758e00493f16063148d631ce363632cf195201ff0f524189b8009434c
#|c2751cf00d36491820247cc2e492b9bcb97c3c89672e6f42b8dc8b5f5ed67debedaedd55bdbbaaba4f9f23895f7aadbd
#|6aedaedab56bd7aefdabb6dc07ef983db7f00c52e5a962b629fcde3bc1a5b3f05a6aff3aaf5c2ab7b3e6d964d6a4ac3f
#|0b7adaf99719a0229dcd6f82d8cf4e3f7236a77cd40efc28e66d49723f6a18353f8a1152c91dc61e6f22afa6b0ba86b9
#|137381a720b74fe3eb8829f35f637e18b930d91ba1d17817a4af68ec69c0af7084fbfdefcc08fb344fc4cfdd244e979e
#|6055a10255113e34cb0e55dd72cb0a12b37dfdd143d8870e9a49fb51840523c7aa619455f1d155f287d66e63463f106d
#|b77ca036dc906cd7cdefe3d63ec636369c30bba09c8909a132a99a896c23ce3fb596e167b7966167b40f3c41b7a4e691
#|d62795e694968f9abf2f28674a59deb12001cf0523edbc0bc2f8828f45d46d28335f57bcfac24a3dbaa1a289310c9b4b
#|51d21e65140bcb0652618e6a4990a68c0f5b246f4edcdf5c3e59b3a91c4de12fe152d6fc71d7461ac73e8af7f40f8a4f
#|734564cda56a98e68fc2f1a5afa0d357d0e92be8f415749a4cd357d0e92be8f41574fa3e217d059dbe824e5f41a7afa0
#|d357d0e92be8b414495f41a7afa0d357d0e9ad397d05fd517f05dd6e1ba08f7f2e06f156def692d15689bbe6e93e0c83
#|c3300580e905b1b5e562fa5c8ecc35cd2dc44e4cb22e9db88a4c9c1bb1e25cb2c7e41b9c6b79b3fa38411feff91a9982
#|439fe8ccf4091cfa07aace8255565a6c1dfffccb5cfef595ea6af3b76580beb94a15067b14382f13909dc6ffe3c0e666
#|f33681b2d536c04a37c07bf90f2b1fcb3fcf357f9a83731b6a023ed08f6bd54ea8e9e5f4bd2ef3119b5d97e0805ab930
#|054bed34d2a354b5eed15460954c59c2f5a1c92ae1110d5c21d016dd6f2537e9d3b2219bccd97f04c43962bb4256d0bc
#|4f376376f9dd516bcd75cc36bc2ac286db131b30c80fccd95ed69bf58c702effb65e36bbc9e31086b9263b4c6884eeea
#|22351ee8d4cd2fcaf032f336cbb90d197f896385e12dcef8c656747fbd90e3d756699bd54c8eda9b249b6b32b6536614
#|034b8b3233616305ddc6325af8aa0ae25e414621b774d49a5b4ed452c114afd670e2451973bc72e78da3f18aedb8548f
#|574bada4f14ab7939542723086a84d7d26364651235923c291129d30045d2722525c74720d71c9dc63b293ed9717e382
#|52b288543a3f26b093538e57f5b9f9e739499930ed7e25eb31875383f62b551e4ff94821f746e77dd62630fb55166bbb
#|d5f1beccc934b042eb5a072e958f4a84bca2cb429ab64d9be19135fecc1fad09915d9861d36a8ab91b3603932fd579ac
#|0056b99e0600b132f74d6cf6fec7ab9ead8a5597e76e1dbffdc9221ac0e29ac018b64fdd58fc522ee7fe009391f4b553
#|7af26d27fa89afe07aabe706ee98cb175ae306646d5f7462d250410b1105d15fa8a84a299029cb13f8fb74fb663cafb6
#|736c689fe9ec96fede794e1d0ee57327517f9f387e13f05f25fcbd9d7f7d6e5ab5b768aeee487abe4d96219de95205a9
#|aa8a0dcc748cfe0e275bed6e84b9974ff3384ca8cacac3cd56dbe8ef0dd581bf2bb621ab11f7f5ba11f177833279b0c2
#|d31f8ebfe3f1459e35d1c96959ff5056e1310d8cfb1a8f990571580527f047e8dfd5d369775db5ca611b9897d961fa06
#|66f04a18a2abc3c435a6d513d2a8e0fa084e5c630713a93fce1547b3267c4c54159894b107763ad70e01f54135422a15
#|9138052ca50a52e75689bafdaf72360e3927d628e9af665e9592f81256476515de9bdf50f586fc3bed965129b9b5d476
#|56d7c411a9b7fd52f3c5270b56506ab2771c407e9e29aeb69cbfb2ecf9ee581c92e986de7794ec039d531779c8559d75
#|6bb87d423538eee8905f4067bd50f84a5174b55ac176baab3b8b99d78facf6e60225ceed9ed7b348e030440d2977ce04
#|bdcc6be596b386b75f0b5b91526a0287ceaab10a07e89c5835c13a31d073c10ab6d9dd798ac4adcefaee9ae95fb51c24
#|68b70315e5b67f629d8818b0c76999cdf6d0d8039bb2805fea6c3e6bac1b582ffff4a8d3a7966dd6ce22d0b023b7406b
#|5f3404adb563e34a5ef5ade487b581ff840430a1b044b8c35c532908b3c6666c3c6b3c77fba5a291d27e716376eac6a5
#|bcaa04c86c825b48a629fa6bae464812afc09014c02c8338bade914a9609e7977576e07108b91327c6b8bcdf5fa5f598
#|c810d6083cee4d4e38aab06beef0da771c68255c58e3232b855a36efb0602337cf73f4a802d1636ae789c6a882f7b8b6
#|d72dfffe45ee62a0d25dd358fef4195e5672fcef519c56e5dff21a044ccc4c8516880fcc2c76d65543e8eede65d5769e
#|dee3de5033531586461508834a54994b3226448df3b8e79ea781727d0047b0270dc95010137e03b04a9159e65189cce5
#|b80782721db19f85a4045d67fb01df871a82f31f1da8e719a1c0bf297d6c86e8364c79ee39cc3dc381e2b658770458d1
#|e60399fa8cf6dea626b82e799f0d142f40fc4e8eb0463fbf6cafab723b17dcdc68c9ecac84af811913e1348b538f7b73
#|80b977d6b66bd535b5a59cfb2def9103848e5e713bbb4e24af846f8450996c8ea3e4a6b915e526e38ae73e19b61f722f
#|285801e8b9a0677a3652aa6422c1acec172d5405b45072b7f282aa55943d00539db1d53545c53e8def254abf0ac34e37
#|b8bf032c643e5ccbd8228137f0f66c3832f268840631576752018765429ef6f0f476feaba9c6e94879059ff843ce4781
#|5f135c0aa9532e66ec65ce6d11017cec0d772e12948b391fbadf5e1608bc50e03a5c4b365e92be213ca55dfcd37f83f6
#|d84e1e17f3290d42a4c5d1fcdb05ffc59c00748ebb064481764e702d1f5acc992f12cc178be9080d82b237c1d11bf725
#|7bdac546fac27ad66d6f619800a5bdc22e61b1ba30f19d0dda09fe906c13fb5139d78a5358661b3c22a1493fae59e9a3
#|8cfd9dc0f1f151a16a6ac9ba1983185166fc2831e3b26c786132e285c40e1711835cacedbab7941d2637c2de68f34b68
#|788f72e44bb6aa998608ab339a9c74c6b28c0df147c3b86e63bdc4c61438cf66f7db6c35794464072f83d126dbb513ef
#|23ca548e661957383de85e3257b75ef4c1763bd0e7323b14a3dac37085385c14a02fd64e96d93e259a441fb193857670
#|10670b997b35c04ee4b3984f8f32dd3e4d540a3b8400a8de3ee603e2ab6d3570194313baa11eacdac36991122fb00d64
#|54390a8e2bfe90f9f023812ce29d7f646c2e6f17119ac74d8952c9a7d70e2fedeac48b6389ff2bc11f2dc54a86c41f26
#|a3e9258fd7f2f0888ef0eb70fb6b81b747f0ef25c81f39728ded77fe1db1048558ee9afab8b47ce908caaef1a41ee56d
#|bb480dd79ae4795938b80c95ed22602e26406b1be93b2f8b7e89bf1ceefca130ec76916e70ad66e11d8bc4d0a302f9a1
#|586811c90b3237c9608ed37f44c86498a2090e05960b29ac94826d91c82c7a425c44c4ee2562b787c5ee23b3faf8c453
#|79a8f9a348b5cb6c3fd7f7726ebde1fcdb2e74abac4e99c8ce06deb9da36646dba71e52064ac5e582a414b636b0f4f6c
#|d74a0269b70b4b1596b4aaa496d64b90765225ead668a45172c142e29854780ad79a6a2dea5f4a5e30163946584cf8c8
#|3a50e1bf9084b576525df49aea769ad38d5a950c17dabe27f6727ca16d5057c93b85ac588c794d295cf5925b4fa93b6d
#|3fcbf42628b913d6dbed646e7bb27abb3df67e2403ddb5a27331d1c362cd84ae0d1f9cce909634b885bb4c9d3173e51d
#|0714ae5fe5a49cb2486b1701ea0a5b2d5fe9bee86570a1d6497b7ac536650ca1ac14f5f6867d99baeab55a916ff4e545
#|e18c2375fe5fc3dedd170e5c8b624b38a3a72c368523d94f6f1cbab12d249b5a4c8e6931e9898f69c64b742f8f5767db
#|81df292677ad29bf605eb8d6c4b3d90e6a5de32d892e2def56b44792514b40339015bbac221a440ed24fb04184e2a8d7
#|14c847d99ad4e4b5e488cfb3230b75a57ab95693412f691a08a5f10505cd9b745d65e32f6b57458026de9e1d112a5f36
#|5d84e1c816d8495f35947c6c105bb88beb7f6138e6d05003dbff811d04132504edb423df26d1435c2cb61cd549cf5a0f
#|a414ef1595d297ecd0a56919b934e9b943c941f44d9a3cc13f46e4885eed321ef5a6a8371c8bf0d416939ca858660c0e
#|70a51d5a22e15927d94243eccb8d85a4d8a0b1b1c1a452fabe226a16bd92c8f71234ba5e1b4ed3b2e697e9b5211c45bd
#|ed381eac018d657dfc65c74710ee8a7d44e8e5ed72cbfbd503ecf959361187f3c2f42b2d4f9283bc95b097851e1fe0a3
#|b0d672423634be0bdaaf39de2e1468ceb2bfd3fa3f137e847561f537b2ac2fd9c6fb44bb6b46aeaf94c6a2d4d5cb27c2
#|c67f56e5213ac0d0cb820cda4356c0a13dccb03daccff3aa82557491624e30c971a39d24b10a4969862aef689ab365c8
#|6624e84d30f7aee87e847e2e0cb67b599c00b2479a2e6a1b1f7bb92bd15960cc17663d5b3d68f9467b5e26900770e8e9
#|b46e592e4697f31f9b86f610a75cea783e2561b08a3d5d45708e00ff0b090e6c5f71caf3bea5dc98637c569ff28a705b
#|801bb236d830e24690a6bb375692f3b2810cf156f1b36cd2ade986e79ed303fd4fe632914bc8a0546522c886e25bbc6c
#|34be490100b72e9e02c6760f51c879842d55323d23b03454d172cb1f051c7a00196aebc95ddc25ff92a4ed53ce6efeaf
#|99f8b89f796dbee63e68b70f4df4fe0465e82b07b9a5297195826290c5812f42e7216ec9003b2dfb90153c4a38cc0378
#|ee9a9e4322507b31dc0e713e8c88157a642f9e628cf9074d01ffb08952a686353617f8cee94820273e60a97cf2bbda90
#|4602d0f8adcdc1c89f1924f1858918ddcbd4b987358607beeeaf02c0d89fa432775bfe2ee8f4dc59a7046a1111037bae
#|999093949d2f75d2152145768d6f84f66fb31e0ef07015bbbacac7afc95ad0be983b00a36df7fb9d25f3e9f4dacd328d
#|cace6959fb4a2d170fddd7491f8b7776410b64a7119e579a72b4e4dc1e9bc4a578576ae9fe4a428634b8a2937b69197f
#|9cdf751620cbc36405c74f52086d332dd8d7695ce0272c6f16b29a90bb64fb23b92b05dbebb924275579b851481d647f
#|abe8613fffa2718f176a5b83e00f6de7b3b9a54e689bd09eb5b91b71b0222c6ffac201ad4f0b5f5fcafafddfc865a15d
#|c3eb22807bb3f6efb2ec60d67f04b8a12d0fede22a0fcffdce333fe40fb0a72ac0fb7894a38f6b78fbe39c23eb281a45
#|f7980aada502bf2bba24736acee98b20907c8686bafaa26b927b9d097b4a957c4bb9fc8aa872b4ad7b7a5fc4d24b3586
#|6ccb39541850e3516deebde39dd7ef3070be6f46be4f6388348f38133dc5729db37fcc2e1707012782d5a395bdca585e
#|26a92d11ac47f935412b7eee8aa810643954b21e36d693492b495143969cab9c636fa9123da6f08baa03eb8eeb3c2f4b
#|ea40cbd7432f2f027b1d3f2af6f2518465591f81ccde2b0ec2782350ee025eb915aeb89ee6ed32d17a7caa02c00a6dbb
#|7327201b9d6b400c004807ca2a4f8757891902fec947f57e14f265c717d578d951b79cf5b484ad34ec5e61e4b275ba8f
#|c3236827e7de5c15773f6a8fb84921d9327ea65117aef9e7853abdbfcc7404643d85a3aaa190302c51e51593fa65adb9
#|2a246aaf691774568821ef9402f829bbca6bf75a66b6d4a9b1c294a3789d81c73562adda2fe663ee7dba2f1bef8fc6d8
#|9bdb75e0fccdf9bbcabfe545051964bb975fee9665fd36f9e54ec6315f09d9d09daec278e594bef32ecb961e4a782b57
#|c49037dcc32c2e42cac72ef79a3e6121e805b8f1e15ce763b630f4c9ce98bbe79a521b977b7cc531dfe297650d3d327a
#|e79caf48ef807e798bc759511b975bd6b5b1ac8af53c938f1a3ab73b1fa53d0476d18da11e85403e72e493277b762e43
#|0d783a3afb08fa51052f4996893025038ef26ee4dd5242eab2f5733ed04e73db14197a49ede1bf93a90a0531c907ec3f
#|c91b218024db5ca3bf0b8a5d37468d51d585f1b592ce0a7a7aba87d0307e96f57d21e72ebc2b1b04c0c3cccfb9d04ee8
#|6eabf8a556e8bd4436f456139348e7cdddcbad80db79fc7fc99dc73d0b192213683f42df57196755f209b586f4d3341f
#|ca0f487ed497f8004d3a85142a768186f26db2618488a30c7e44bc83123754b4ee91d11c4a4a12cf1f4625c8bf1f8817
#|38a6bf21baa72182ac61e44265c3071a811bde17260da255a03e8c7c5cb3521a2dff024b91d400d23da60a4cb5f151d1
#|55aae1d4d43f40c92bb85e3594aadecbba0234a4916a34c34843e23b9791b86144cf2885f415740ae92be8f415740ae9
#|2be8f41574fa0a3a7d059dbe824e6b92f4d0530348f798da79aa8df415747a7ce92be8f41574fa0a3a7d055d014cb342
#|d0a2f5188192b5443399593e877801aa39543c3d867e381b6f6195c070343cfc299511c75326e4394cd92a1e85476a3c
#|6747d057273be569a5a61bc9668eb449eb4b20725c391a3eae52338ef171459e99e59cf54cd14ac051c42552aead8ea0
#|e1255cb43a7ad4686cbaa519f9eb3616239b343065e99863ad2f276a5547bb4c65319cc2180e0989abc3bbab404ea36c
#|09c58ee11f7504d85fcffc764cb847e263ca094a461b8b514b497718a9a436b219673811b2326e1548527132c2d1914d
#|4388ccd28e6c56c4519ec486abb1e14c99c5cc788c958e524d329c6ac4b8052af0708a909392f9fb28c1acf289670d9b
#|cffb0334fd2d180926c30f50c9a350424b3ebe9c5546a9e41ed97afba4914b40e5de77fea24acdf8e05681f596ec2c2b
#|ab8ee16d545c1d53511d35268112caaa5892eb3086ad9c328b4526c44f95f2385d03b39861ca2c56e1be3eea5125eac4
#|2bd046cc14793b383bc1ac92d7b191aa4e63fca8b2fb489456a35829a76c3ce2e19ce6075284576b048a0cb472502e80
#|a88405acb436a20ac26ab2af31c3be4d44dd01e3b78fd5915c7d90b17ede52b8cdf6db5ff0d15ff0cee735320afd02aa
#|325ebbc5f6da1b6d1fc196c2162be897a3c314207e7a92b974226c24c9ba405681c0fd640a6cbf36537aa12d82fe19cb
#|532cb4f03836e30174ea80a383cc17693081127ec18f0c85bfdd8e63bb839351b859f49c6f85fae38fbe5fac5b924fc9
#|e37b3e02fa13184cc9fefec4b687c7d42f706f83bcbd9db74f25f00804dfa7385935f7a99beda00dc056113048cf07b9
#|910031e0de149b8dcbf843dea81d2008804b9fed17120e9672d87a8b65f9c431192fb6dc6e07f2f787119007391877ed
#|ab51b0bd31e3897113b47c1708fd14b17c644b7845b956758608106d785b6c15a013f6720b6735c8d4e983ccb005e5ec
#|424a0bab0b3950ab304a15486e85898954b21f11257c3dc7879e2be5f2c3895ab7f3438f21be9dc4ab2de5c42b10fb81
#|c4f1ea292efc8596215e45452a3db6ec888d51a3179d462f282911495aa6e1dcedd2f931613ea5e6713f0f38f16cd142
#|9474166318cf97da32cd5fc99397f14c9fd3ad823fde1f91b694b983c34e3ac34c43b79334d42f4244b9e54d153f0e08
#|f2b7f10451cbfdbdde8a26b642f5093cc6f83b8efaf58955bafe79be547d92d0dffd938d4888a89692b6a1c876a11592
#|13644be8ef5599b8aa3221b13204f8edb62f036a187cff33b11a96b5e52ff8d9fd8213ff32ba02c43649618915c5f3d1
#|2525f6d3537b4e9cf5f34cad2495fc2b93a63e7141b2f85cb256ec1f46d40d1c5044362896c6647ca7c01ec53be011fc
#|0be13356e442c0e7339ce676dbe062f5dcb3624ab2076caf40c27b0705e009ed383e17f94709804b4795dcb7db716656
#|71a771748b1d843b140902cb3396e198d008c786af5a4ab08a0a531b331e8d84672daf3a45fc53dcdd00d9c4550adcbe
#|cb958cc77da328aae9f40132f716eeaabfb0fc0ca88b3ac882c2692c3f1d68c1377f6987faa5f0c6dca7e756a5e779a6
#|3af86d61d37a9e787d4c240175fdd43284501a3fd5fad90adc24ead474bf7b3e7a68a4eaa87e4d06994c6f2469621b63
#|ff8d8420c43dbbb2bcea54b9bfc8cb0b8d4bcf93e93877305abd634578a7f0bca9761a4cd6a9f4c8d397fdd2b960f51d
#|b60ff2e6b8435cb876daec6796b9b852aae598d41c5f66cba171992011cbce41c1e439d1f93ca7bc5944aa5b3461007f
#|8ee81f88eb335eeed0d755ee89581ceed42e89fde14be203c63b8576b356de060c86ef8cfdda3dd4bfed5aeab5f1692d
#|2746a9316608950989e0b9b06e6b3306f5d666824470b349bdcf0bc59e6fd26a42672f3711c7b873bfadd6c97451bd1e
#|783e59a771748b1d6a0787b129fdb55265da50ca928a5f6a95bb969cb545b8ccf3c2179a2260904387cd1a325e0b3dc7
#|6682216c97b280be2133f21c2eb3d9129bdd95f15a399d4e9138b0eacf94583de1d2158b1d353166164e49be5005b241
#|cf43365b2cd652e0c6b31c391168d67235cecf1c00cdff359f7b991d6a2f13aa5eccc5e8e00704ed3ac60aa207f00e32
#|ba98c3ed194f987e0e882cb67c1cf7827cbe60f913ef38cb0109289fc1b06dd06d2ee67a586a792dc0fc8d53be20f0db
#|33a153883a38dd90f4ce41cdf606c9283c22c0be9a0413dce0889874bc3127b7c6240699dc86131a70493bdc7c694eb7
#|c39a6c4631bf728d7049d8f692185ef1ac2f3666e725313cc5ead8eca9bac95175253136694b46338bb1b1c1681ba332
#|d3a5e36dd26890473a434de214905e3160dd6580f20b26835f1a61f0ffc285f9ec54eff10b9a062ecf5749e22f703be9
#|72ee60679f83f10a595d26e057bc13582db17d00ab90a6823df6d82c2ed776af7dc97417e47cc562ced4230041bc73fb
#|29723a18c964be91dc8bdd2f4eecc4cecfd7f2a1083ddfc387a89dd0d0a4984710499ce0ac015e60de749db3a2fc41c2
#|a7b63853ce75f33fe817b137497e8cb25b9d5e77739ad40a09d26ef2b0068febb400625d9bd7e346fe252b61dca041e3
#|cb03acd87589ec67979c8c992b3e6d61dcb03f6f750f9d25e72e25924feaca2ba92a61329291e19e61a7a1a64c5c5e68
#|2aa74a3936630e6523589fbc40f0d7c8eee4f96e7c3187fe4e4f5639dc25e15224794d624c0a67d565d9bca72aa846ce
#|cc86fcbd499b28cfe5db61471e4c5684441dbddc5453d819956c9ee4ec24f16bdac1754dc82ce6d65e77be3d187d6a20
#|c96e7e407f2d562999ca0ba445f88238b5895d03f2d4a4332a1361b9a556686edefe5653780b784c7eeeeefa07794c46
#|c78c3985240e28d5db5fca2f90f9f3c61aa97140e252a59745ab1498bc6232f2a74df50faaabf8628fd4db43d1460efd
#|4f8793da20c11396dc7a095441a083ecf6b4a9167ac8a4c36f63786141cf1744486143bf8e4919dfcc78465eb2d47c5e
#|2b3563540d3060efa0dafe42b4c2756d0fa7d4548a8d9852d3a8dedc02078ab47fe164bfd294fc4631b7b0d6dbce12be
#|a9dcc56781a12eb0adf9c5b31fe23d1717bba0dc0258cc6b189913dd815d8b452258ca4146127958835c7b7fe3148d43
#|081bddfb90e73d622f37b36b827d598618d539e1641adf001f373f07c826e7f51957b8f99e2371086b3c0c44ffc12d07
#|e053c5a1b53ce040fb98e88451f7c903a0a24ba6794a7b8a1bc3a24c8003005977edc479ce16600ed3f3b5e7bae7cc5b
#|cf59e5ceaffa1792d7684d0bfefed7dc120639e2bc64fd3547b0df9810bfcdf16f8b4e48af4f65027529b5ba9c28fb2f
#|e3f4d0e69edc0e8f70b800787c7f669e188b790dfc36f3a20d9ea034f52596e726dbbbb24303133b340f32a66600f6e2
#|454dbccc6eb42f5a6705d5fb12e277caac821882160004bbd93a50e0fd1276f352a767c250f740959cfb0c3b1991232e
#|66132e70703aec859d734eb00bbe29b9ebff6e797e8706e63c3201b78c437094d8ff1ad10610bf60b123a7b189afbbd0
#|7e768ad70370e4b4202cd3aad28b1b2274f493e87d974068e27bc50a3a61ca622b94133f9971bc3d3add2f1ead2af9e2
#|c61c9631dd130f500dcb9ae7b74e271237f13bcb6bfc0ef2050ea081da67ac4238cf826bcfcdb0cea3324313bbe55a07
#|8a979cfb49567cd60132804b6f628a56d125374f98407d7350bb4fc92841031ad0f74c980777256386faefb67a7b7a5a
#|c4d2c5b6f93a86315601e8cc4fb85321bbe48ed044c0d9258f740fb50d0a9e5fb07c75d159b767cc6f78941e2526c7bc
#|56a219b389b01a0c07f34153ba4c9e64bd8b7f7e225d9d0a49df4b5099bb7277f6b0fa2651ca3689592000b457150764
#|999a7e8823fd1047fa218ef4431ce98738d20f71a41fe2483fc4917e8823fd1047fa218ef4431ce98738d20f71a41fe2
#|483fc4917e8823fd1047fa218ef4431ce98738d20f718cd287386673681088020d893bcb228ee1301c48b250d4d2c311
#|bbb215579bc81a122cd4103d7176b2a11139c1ca0e057a8eb082fe8a0fc838a561840eb4e4461aca146f444cba025d55
#|66c60dc3b0fc8672d66d189e00e52a70640dafa1cc5d2437b60a4492734f8bd5cc69c38eb18b86cd211e2687f5d0f0b1
#|83e49b3a6d74561f8ea79734e9d5231199a37a4e2b3f359415904f8b8dbdf1d1a3b2d05172d725a51a290112562915a4
#|8f51ad4f1a869d14669759400e332f340cbb182ecbb9569bb4dd50ced9253fb86196d6e5d642c6ed3794794c0d15858b
#|0a965bcd61116f1b48bb4874ae169dc9af03250f5461a247b086526e982497c52b6d76b26bda08d6db46938859374938
#|4a6e9f0da652b3a1cc60a84f2f29dbece12939a1096185460926476b35a123cbcd36941f3746a4de6ea8e8b2135fbb96
#|b5cd8651bb74c418dbe48a62da87b65a7e1f2449729a318e6f2c20b13f2a9e470903538eb0e2a271c347c48f867f2948
#|2e7683169d9217e1b347679bc3a92e62ae060da3ff6e2a2a2255a08d351c163b3eb286ff4f84352658ee98fbd7246642
#|39fcc83610fc9de53159e278ed751c47c07ebd952b4afc22f7002ebd970390214e9788927f5d84e425376e9cd8e70613
#|db6b834e00659684154ee811610321abe05000ce62ff59276eb74bcca2c47b939149ddbe57be9c25978be700a3cb1d5f
#|00c4251233f1bd887e6a248759690dc7c367b3be557f3e1b983476eaad62d28c1d9ab8ab739dc556b9422a3b24a79339
#|42177b5d2933367a9f3eeb7f111bee2336bcc655676dd00dd80e1862db38cb20c972c1761d17be764a5b941a8b9d4f79
#|88557660c1d1f722761d320f496019088c9cd1ea6ce79b254d4e15c08a8c484036e09c0c043fb2139b99cb1eb73c5677
#|e68630ee01c800082d58177622bc67b125756c515d104811a0a78b7d1a5ac0216a61e7576a3cf046b39e194fd8d579bd
#|e57d2ce2176c3e20d003ede31c01d8c08d01712f86d79517c3a1f33a01ab1c9f3938cef5a4ff3adeb384880dab745a6f
#|bcc271b97d141879ca15e5a2eff11329291be26eed170179853ba9e48ff0d96c6896b2a95704ae1f81e2ef5203d07f5a
#|c64029e93f3bde03299b04f76a351beaf81a9b959b1fc19167dccefa32dc3b6ce6765f01edccdafc247b3c84023012f7
#|5313dccfe6009fb8691efe7748faff22a1ddc7bd5b46867d0281a10dcc10d63e5fecd42d1c84bc9e9bf40621bc025ebf
#|e5e38745e78cce710ad9df3472d7b042aad3618d55ba6cd81b016becf212042ef4233d0e4803e0271e53ba94069bade5
#|b5073b76287995d267a9d5c815595baf4f36904765ddfcac6249d9ae13abac727c86d771e553863a7329764cb5f05eb8
#|26792f714551b21af97da96a640df74d990baecc462e57b20861136eabb80841bdade51a0603400d03d251eb21ebddd0
#|11fba76f850dc33597afec86d7f3dbc702e73e2b60db9ef159fd9d1570966c034bcbf81becb34ad4cc9077fa5c334150
#|8d9898638695fcbf54e73144f925e0e9348ff311a059eef8ebd222072b9f4b2631a7e7685c0b6824286ad1715af0c797
#|faca254237980d117c368860ab13ac8ab853c4482299b099afc75c4660a2c7dcf2e239e02b78ea5feef838d2746852fd
#|59c4ff90a856c0ff7078c57d11ab2bf886b0029defe62bb8f2c453f65991f79de49794f825e22312c0bf76da922ca6d4
#|8c0c17d670ef3200d70c5954d40dda5e3a73cfb2cb4f5e254ac1dc82ce096372ee94a321aae7af9a9e6bf32e2cab4aa9
#|224a3fab7881871b5fe5f8f616f83e99f5ff91c70dc436ae174af8fc78dfd87022c05e8e1422ec6483f67283869dbdb6
#|21a6c5e79198d198ec26cf7d2fc1a925ec0d1bc061c144bfe97c767c40192a604a9993d90bac384b9664cecc9e98d705
#|30f190286b7153303a63461ddd204e7c2f9c43f54ec97ffe93f9c3a43354e6697c28fe5ef9e715f36a62aff66ac2c8ea
#|bde8771115c0dee8fa44cae329c78914e930793ccc0c9765b0a2aa935d63496c14e9b0a61c05f99eed2679af351c90fc
#|95580a7b5184892fc2215c1c360564c525a7dbc745be89b223bd6c6fec1640b0f7b8f29d19a7bc179ebe37b11e8c5b3b
#|6c3aaccee26df87878a4cf22fd2be8f4afa0d3bf824eff0a3afd2be8f4afa0d3bf824eff0a3afd2be8f4afa0d3bf824e
#|ff0a3afd2be8f4afa0d3bf824eff0a3afd2be8f4afa0d3bf824eff0a3afd2be8f4afa047e9afa09731761e6f29ec707c
#|649a4076b806320aab391f84e5d03aec1c37e80138d715438cdde088d62134ae590094215e00a0e9a58f6e241225bcdc
#|a6429f64e328f06a222db43b4aad88539a05fdce040bfd8ecf02b89fb7b00468159069a4c5fe1d1cff1d9f782f5f0270
#|38915ed273af136c1cf91b8f5bee2810c6f5778a6480343b7e8f0f2e07c75f68a7a37253f6a513484d221ce4f6b3c3f5
#|39ef20b0936ff33cc5ae44cfd38c5d1e7110bdd17a5684941b89023aba5ab407f912ab85472ce73d28d2d3fcf11f4d1e
#|b19c48febb086f02552c172e036dbf1b72229d7eb9e27d59affd99ee7d0e7bcaf54545b8523ca260d02e7382d12fb9ec
#|672e67c2e1331cc7d5d1b57d0777d96ad793671187a7387e905b239cdd22defe8c7722cd796ea004892b27bb5cec1db7
#|f6b429b03c2d68e4c6d55dbbecf7cc70044f9323fb9d203b97fb1a38e967b884e7babeae74d99e1662dfe084941915f4
#|006ee0baeae7edce3001f6f70b65a27a57bbfedca705073ddc1d8c8d7b0745d4ea6521cfa5514bf7825e3145fafb79b1
#|01598f573f4b16af0e321f57e2552f919f4a2ee31595791ae723e554c3148951d3b8da9f0eab02e11d119d6818a4d109
#|57f9c764d149094d46a52d8fd07cc9a074d034847311ded1f263b36639cb4da70964ab99bf3ba46976232227a7c45190
#|a7a564da75d9f19ced0a16b4cdbca745e8d35bd40da4ed0d4ba5ac2e3314dd57c80b387fd802aedb4c5a441066bb25d4
#|b23aacf9832cb4c40aa1ae16d3469224a3d5e1453186cc8ed5271d55d250af48ebf41c9725a85276860ff4bc92f50937
#|fb371d0ffcfa842fb753770d57f8bbabd527bce707d1e71bf8bb223fcf62cbd061c5514ea3fa77d81bdc35de74880386
#|d3f79b34ac397e7b9025aa46de24fe0e79f90637cedff1dc97472853ed17921be18df0167a45edb143d478586196555b
#|5e29e2b33950bb7e01f93b5e62f58af88c9dab8500b22adec19d6e992902d37a328a4646e965244a4bf9773a7ed8a441
#|7eb988a5bfe3954c3337391a9697614923da657c234a06e9d572cabd8ea188d503327540d41228f67b5c8d5845e879d0
#|f70837a4d5d55ca58a569bf936efe715d732c77ff4006d9eabb4d931672ea5f0d6b31e46b369bca2db2922d8ce302429
#|b99733833293d7dbd39cc8d222bedefe1d81a75c5f933b79ec85f60d274480067fbfe33bef0ade832d9acafd8e7f76f7
#|930bd7f1a4454aa43997d3a3d1e2949d2226807858fcace0942b84bba1b6d1a78c5105b5fd33be743f6901fe9157a192
#|95744f3d81025cce6d435a1ab694807290c81b627728c6efb8351aef927e1613ceb588c78766d7b75e093ba3a7cb40f4
#|46c461f532ff9ad0cfb783f8536e28fe4890a95f4d22b5aa3c9eb1d5868c538eca7f1b526c2c49bc32de6a659e8a193d
#|c8abfa37b15ad0a2d6d3d1978e2061894ae3a078c3d06cbabf2bd195be3fa1f7f765789b70fdb0b0335c4e3793b8b14c
#|6c7cb9566fcba882467e3c07bd548e7a41841b8c2ae0f500d8ec46269169844c1d0de3dfe5627f97ef28febccee5f2e3
#|7424de192e0670fa4e470d920a2b639d2fd3d932ade697c4d483568bd80e916105f3e5813becef59c884ce13f13fa84f
#|c222c923d35fc82c7343e77e9005077190a957b07bc545ec20a99611fe5184b25b784e54c35ad836f44b81525d537aea
#|357a105372166ebf57732b38a36a713d9737f4aff3b5fc89b6375112e0283d626482ba7dc335947f7a7511f37ab397d4
#|f3cac498379cd3dcc8b284564acb2392acc4a93b44ada55f429559348ae29db4c0a1d5f1110a6b08de64ab088cce0dcf
#|323289e1503071007888b7f8bf5d5a055e5fe5e34b6c1fc1ff1143275256deff23bbf46865f5756474aef8cf62c3dff8
#|1cd76fe7d7cd909d97d92a0dcc8276ad6b5e2bc94215c816cfff718d18b5ba58fcef00f6db89c63f9e8fe109d3f7f3ff
#|40975c4ed92f8f63837640f4b79ec1068eade23fbe297ae295208794fe2582dbe3622dc9cda849daa3fe6f62c7e72f69
#|d66956bdc2094c1a7069d20baa02935ee1984d5ad7a7ece91cd7b30fff33e6f0bc0f8cd3b3648bccaa0d11fc44d8f07a
#|b7c225a2c81e7742f2af115b5ecaff17ff956daadae9f6a38c701f53cf5a17499fbb9f136c08f30f7e3156189e6e75c6
#|6dd2b5d0d8eee1c6a698ae42a99859d7d49e35424b8a8deda3b197c36e87cdbbd6371e80d7981f3fa11d7a93b975b7a2
#|9dc3a39bfffb5975acb5cefb9fc292bee6785be200b92bbad8947f58cba3163c5ecdcd18237381230ff11eefd7cfc301
#|f9214259560c5f23fe57ef52dbe7df5465f8afc438e405a81dc7adb1fc78d597377c1f097d8d3a9abf44ce8318679c9f
#|bf0a27a224ade43f2c83929d5b6be4632b9f0e505d6741bb58fca4bb77c4553e67dcb2b25fb928d580ffe3d455ace006
#|3f545d5f15a92eda2337fe1091564fd0d0d936307ed7ddaa7720b17be7443d39ae676cc6dd8e31bbad17b1ba2056dc94
#|9fa9b3d5d3aeb2849ea329c1e59dd3c13759f64c6a0318b7bfd799c7c723ddbaec352e44b07516cbd55c9a754f077c5e
#|cf8ccba7e773bfc8e5dc05f377e407fe5328b8ed17fcaba6d7816cf00856112552f6e29cdc290df2c66c85d9641d8f18
#|80bfc6fc5fb75f47dc7c1d89dbcaa6a2382b3a3c77aab7f7a1675c39f771c70f11f43fb0cbf00eb07a7a20ff31b5862a
#|65ada852d69baa0e79ac95d527d745d427323e2f25c405537db241d4272fce77a32a13454eac49666caf4a529354508d
#|7cbe4af87b382f44d5397a1192ef3965ddf08a1059817ccd51733a16a870d6f251c25a8263ea5f6f2a5fd76ae52be03f
#|e1b374b6eb39e53af1e83c52079c2fcbb08d57e4bd252cd6f91daf1f3f52517c717e4f4f8fd11a813f632f7cb99119c3
#|8eaca87569f76bce050400478f63af0a4fd459c9adcd15f2d38cacec5d2ecd8ebe003f71839bdde7b0278403ae7543b3
#|d608a38af78b3526fb546a7534e925b15f964852782fb1e3e2986ee458b72c29a7e47e3ca2e45e27b630cc7afb71adde
#|5e23ce3dfeca83f4b9ed63e89567a91da9cc0d2686d0e96eba629fa9f61ba93b8ef18293a4d44c72af29194ce69ad42b
#|af87d9fc29465ddd63fb6e788f5814b2ea187634e656e3b91434252c1111553739fdea6ab037c1649fa332316696c74d
#|aa288894aa2b619fb0967d2683d927b404a76cf59ca27fa174a91d7c856683f6791c59432e0e03aee8dc6dbe952fb583
#|af85c8b59664d8ea1ed6f347f6c71ef659d71ddfd3b8d4aefc7fcdc7dffa8db915df06ccdf61cbd3a7f7a92f54794692
#|adfd84d1ce95970972685fb85fdead00164c0859bb92fa159e746b58fb01e0e5918dff2d92ed0b2ffd2af1df0a3cd718
#|1314e79d7a8dc31eb5d745105026f2034405eeb3d46165098ad7102c41a54831e525ad4e655dba94fb91b44f64a24f57
#|7a3608a045e906664831fa2b9d26534f71eabd7423caac7997ba4bb89b2c2155d931e33c1a194962eedd7ae41cf17741
#|4d82333d0b85397d7c3c9a9597439d208d16c262ff6b3ebf847f387189e82ff0e24412601bb3918269231b62934521fa
#|8bc1349cae6321faf4431ce98738d20f71a41fe2483fc4917e8823fd1047fa218ef4431ce98738d20f71a41fe2483fc4
#|917e8823fd1047fa218ef4431ce98738d20f71a41fe2483fc4917e8863943ec4516d7b3089b727585e3b464035e9ac17
#|9408f83849e048dc42e9392012c3a145e0f5420c80c91c60a8d96637d96c17ef6c65dee32401f048f1164e8f6228f28f
#|b1d5d58dc283903ad466bc7687ec1164bb2c6f9624336a0c056e8e5e11a7f4db3e07ec97d0ca1f27d9ea503fdf69f229
#|f5e2080699ffa8130fb2407e293c3d2cf9d82a4e2a86ec264289cb95d46112ebf28c44402b07c46f6186c36d0ecf9543
#|93b4fea8b58c9dad44006594da244ebf85f94aaeb77dfb449386f641de89162287a41953fc043bf0a67af9a8ed973a11
#|e8b325b1197bab88fe7aba50840d53876de694fd9c433d39f17a3b786c09f703db28b27a8d523130a311965c17f6be23
#|ac0ddc758ce11d13d6a76275ad2cb004fd14a46cd52424b61256f19df57248ac42154e0d0367f9f290b0097023f7c15b
#|78e76d244e4a007f9fac85d907ad20cc9e41ecf98c708c95531ee478b3e0d34a78524b46d8c5fb1f626c279113cc46e2
#|0fb18033b4277126a79abc03c8e6b0c09b40ec1b89a136737c27e9d9c577877bbc89f7df4470e4730b27dbc95b04600b
#|b08b8f820e6f0c6b4fd164bdedaf48e161e66d0af1664e2025dc291e692e93c2e8d96db2d0809ef2907f8be5233a1f45
#|8183242ff4f3782293423dc917b771fc16925feac3a68e9ba2a1121199a4c668992b2aa3b54413eb89ac3e2ced642d7f
#|ede46d3ff14d890fcab8417cad9ae03711b27a3b945ba548b710b193642b98758c2955c5272344a23837098683a634d4
#|243c51494318f1686a80e99817d08470741721d0f3881e4b81f349c3a89dfe862ec763420b59f74c3b9828a15f54142b
#|993f5dae7252b49c2d7622d970740b31b65b78cf6d3c95dcccf17126fef584fffd9cf9fd36fb9ec57e607bf80eb91cdf
#|23d5c009b6afff07ed503feae14191f74f10aaf89e159a4b65d825776a874a5344689d2cfdab355c5bf647134f521c13
#|0b1bcb8b72f1947a2da1a4f2fa6434f56173455bc5ce92c5b6129c1f62c1140581f60cf188294677d57a520694ac0365
#|742a59ea637fb3a95c576a75f48216de3673cec0a45f20b7f0ce240ea84812c46721a75ef9601c1bd462f5a9b6796b93
#|497f7d446c37a606e5c814a39ac4cb8049446f32d0b5882b52922b4fbf50261e77bf4999c8ad45f4eb350922636c7378
#|34aa5adf72bda6f039d1dad6553dd9a4d2c9d17af6b39865d6b051bd529fc6921ba1d954e42b15be31d44bfb1ce40b49
#|27c5c787989f97e5813687cf514ad242323855c2208b330359484b550c0a3259e921bd4ca64962da0e2ba8d030a4ef10
#|79aa3f7cf5908f38f781b0f1d34739e5011620f5da359cde44f4ab93b1e701b284dcc503e4a2111f55825b951dda9a52
#|59295b2b10b5ebbb6b261ba4db515e3218f56f7c1da11cf4d6f028bd14c85b6dab30bc9b6d831b46d503d2f1fdec0fa5
#|a9e581ac077c75f18576d1d41feef1331d3e8a58b48bdbd509fc9232c60e150032fbab25a8e5578c5e56ca0489f2c6e8
#|5725b4584dfe9244a94e25d9247eb39639d1d7391172a71daa93ebb5973c7a0fbd8febf9fd181e42f5cc3548f6d51c51
#|84ef244578b3f6420990ef8a32605063b2935cf7d47741a65a42af55ea59e84237995cf96f21aa2bb72c51ee056386f1
#|528bce6a0a1f84b104c2594d62b49520f51f3e6826ed4711168c1cab865156c54757c91f5abb8d19fd40b4ddf281da70
#|43b25d37bf8f5bfb18dbd870c2ec8272262684caa46a26b28d38ffd45a869fdd5a869dd13ef004dd929a475a9f549a53
#|5a3e6afebea09c296579c782043c178cb4f32e08e30b3e1651b7a1cc7c5df1ea0b2bf5e8868a26c6306c2e45497b9451
#|2c2c1b488539aa25419a323e6c91bc39717f73f964cda6723485bf844b59f3c75d1b691cfb28ded33f283ecd15913597
#|aa612881ff9548cb03c4afb6d4afd50d5aecfb16db2bc82425c511b6b3dbe5f72169ff3d8c3dc13c0e85584086575bc1
#|420820c0e3167b9476da2a8d9cbe9ea9430abc684fa78fdd275b4dfcb3246ba3375eb05807d9ac8297d498515d57f389
#|6b79fb2b8b0d8c2dbe63f99f5bb99aef020910d6b3ca0f052139b1e4dc11de35dd727201929001f2f59ae0ac076dde0a
#|d86d79f623a73fc1f7f238c7bfcf1f81c3a3dc3cf6321fe8e3a31136e3cb6032a40233f4f8fdb6799bad264521d8cb2c
#|e9111d56e011fbb96cf11eb1c56ecc7d63e36b8c65aec901fd94ee019808e60a00c8cd76557f2d9b6f1f01f89646673f
#|1ff23eb013fe34a2f5cda2ef7d16fbdb4e57f67758e4cbcf56253ebb9e7bcd7afe6923b05b69c0ebc340a7043c4bed3d
#|33d4fd0417723fe9ec081be17ec2d068f6f7c46e01d4d5b969d23d9c4c87fdbcedbcc5919203ecb3fc458d562791f8ad
#|ede8b6f647085c1924897b14acf9bb8c61167c6d5ab13126c62a51eb9c9a4e3f64d9a17875b5a53a515931bcb51c62c9
#|b943a3ec10044fde1dc72746b672a3137be699c745744244dac903968f48d0458a094a919d020accac49c54efe443423
#|0102697dd6db0e3e4e704f1ce43499fc096857bbc3f4f2f1c94d79a919f0260c057fb27cc7bf8cf7fc0bf3fbb1f35f38
#|8e10659fd9c681c072980b9c3158c9cefde1b92f365a1b480fec456e0729713bd6c99bf6999653b8c1e32a8da6b3f688
#|a06698e48048be78b6aa1939e47dc19b32c9440e613f65053d76d534452ae8acbddb0b1d4009f250b18fb7a64be6aced
#|76d406f4cc6fcc6ce0c136bebc31d636c5c6f3d7f289082f58ec5dfed1b9a9774c596bfb9deb094105b593529fe8c4d8
#|4389697d224d5da94c905555fe7c7dd12f0fc5c9d6c187e66f9a88f603700ff7f77b2cbfddc75ba039699e07b21af9be
#|a8469c495d756d1ba7db37c95cc076dc8cf8fc9b2c58f178763e8c02f2c5dc14682f706b4f3acb5ffaf85c6d07e75cd5
#|3303f7d541bc38db36dfdfa36d2ac92cb5ed20d1186275f18af9ef88c29296977a8e4e52be1a0b4b9db2b3e75ce39151
#|e1b3536794a4411756d692c81677c65e37323eeff7fecb6a171c0d1c5355cd743ca6477233ba6ae629b9fba2a99d7a95
#|18194bedd27560f18af19e1f9d9ca149b3736c5754a98fd710400e5c93a734ca5d009db1f3e8e940d3c13d719dcda8ab
#|aee50b6d9fb73d6a21ff8bdf0efb65ceb987c7e45f5921f80fcb8b81f825cfce2bbaa07d849d0eed81e33ac1ba722777
#|3d6a7bd180dd7dca3b1c79c712ade5b51b227e9d6443180a96b97890a5230cf948587205d7af9c155c792abeef482631
#|8e50f11da764a969cea1a5ee35f1379a98eb8c546c876508e6d8ea8aa20ce3d5a86be071fed85ddba55cebe4e3a31165
#|db6e5d0996e172e74e3d4257451462bc26eb6417e46b622ed11dbc44d932de51b2cca0c82fff3ade9f887ae810c965f3
#|987c8c25e01408084a16807cd1610550d0eac3a99be619b7df216a45991c135ee737e76e0a4c3d6ce7311779401cf7c1
#|3153ecd0eec4060fb31217f942f46d42a91312dee23790efdf46f96f059e1b65b4bacc7195bc5dc24f953a739054a728
#|b95d350e7624e1d11a565dadd6b4b8356389ab473027f30daf53c07e266c9b058ac247c465f9faf349e14a7bfb89ed19
#|d3296b3d5e4eb73d37c7bbb9f252885ec1f034017fb1cdbfb03cc04d4bb991b56c0c758218786a9b06ea76133b542c33
#|74c41acfbde2b80fb3449b8ab9d0796d263000e3c4ddb18e2055a1cc3266077d1620136be6c989aa3725b049bd2458c0
#|3f0ab4c00493631f8df49309a24054bf42331c01160c8f7ef830398cc8c75ba2c926c70afc694dbd2575124390f00493
#|1c56b94a9e3cca8755965d8de04127199a1ceb11d8b694e33509f75bae254c2e1f8e2925d53115c581b260c1e8cf2df7
#|64df7f1891385941d49afc218b572d89cf6e984e5d41c46819e5b8347994f3e0e4646714bfb54f27a6ac601709fd7a54
#|d53ef983a8372a56177d8cf2f74f273bcdf7ad2a8b0a53ef7fbdf7c142728f888fed51d152218e1a2d993212ba64bc84
#|c675179493c16f89104c019dccd88330393a734d8e56af517bb2c592e9d3a6daa9aceaa5e49dc2a8cf63123b7b7ca517
#|15f063cc58a7bc8d3c2aa39f262a8a3ad00523570a262c602697991a262776f00a0e3a4967cc5534fe565e993cc3cc02
#|ef4f4e9f9cf84eb760d42e26f1617004a1a522a946ef3a3ff983abdcca729c0f83d14e1e769dfc81fbd1fb5c0e0df3e6
#|de32a2f7f4b2763479f4ef05c31c9a9cf82d93926ef0173fb7d9feef7ee2e3bb02a1f090edbdcc97bf10aa132093b9ae
#|614872e8bc6213e292ec893007849779fbb81bf4e0e35d022f08623a2b5efe776385a7bfcc3b97ff86f563e28dfd5cb7
#|c49f2096d45821569ee41a7e578383b6ff8f2fef72e1b1f33021288bbf4ebc3ffab0749e73ed486e0ff27f4e029502de
#|91f15ac0f131a16cf1cafc9fae4f03a242fb90ed3f22a08a3a0407f92f9231c6106521f4d0138262c3cae33d361b60b7
#|6ce39243ebde5afb04ff21692488f226d8ef13e4689e2047033d01d8ecb14cf0783d6f0b76d04ad867479a41cfc4c690
#|5fc73af8c56d9614839eaf42267f6bb8c38e342d84e233e3a911ba5fb58c46f8e27c2bca08c1f6d88cf3401869783fae
#|09cd75ebc6c404252068bbcd3c8aa720adcefb17706172778f616ed5dd3f75334003f26f1a9a0aeb1af9176c5faac75d
#|ed04f9d0e3a6594f6891935db125d7739f6e63604bffa9d6c7bfc3194aeb7a35da26a3622c46e6bbad794a4c8e22be87
#|b7aff216004213d0dfc5718857d0769f5bf4fe595910d0e9fb5889808f92430bf0bd5af6bd46df65000140bd21258c22
#|aba9b5553a1f84cd992c48bb35e3e11dbc453c49ea89d7c33e7eb85d536b7eeab6a1b42830aaa2c0ffb47eafed3f7aab
#|dbfe11e0e1daf9fb29e76d5628e549d82f7e839e0ae04c3d9a0aa3a4b9336794fecf08f1f9b41091d4a4efbf9b20a379
#|7f3b174e5e6ba213d9bbc9f217fa5d103766f63c119d826332576eda80316d3d66c5495252c882a0394c365818cd3444
#|cf7d1f296f1e77e38e1ea7b43839a487b9c11f376a96b3069cdae5ad457e089b7bbadf63fb872b87503029cc865853c4
#|9c42d396fb4c63288b0956808f9b9f03647aa6aa40dc64aeed2ff718ff6330488ede69727f87d6ef4f50f2252790b2b1
#|a9ff60fca350a3da255e73454ee2475d13bda26dee7c37ec8c3145d4bb9a33be65975d581612949409ebc9b911850164
#|f33d561064926c0d470ba610f1100fddb2507cc80e0a12592816627d30a1f725a9db15c5d29258056dd7b22adb3f8cc2
#|bb92923b330225778729fc76d81506ba283df7da0633a6068ff79d3f8b307558a3540fcef688e9e8ffe67ff0f698cb7a
#|333ee7ff6d9571599304fae841db97670dc1019153e49fe7490e864e93066434a6fd94e0b0c9f1e9f5b06097785d1075
#|1fdc17364be97451267750e48b787b4b78b9db3f1259353ea661b03a60ed007c0edfe6ae49c1668d576c45bd3adb376b
#|59be6e9cbc7440a12b2f1d58013665d89b8d1eb297054cd8e9279e55d7c3aeba0069bac6b8c0ea7b8d8112e87d90f603
#|8eabef8f383edcd77f293faa188b2ed85dc98b7c135ffd5dd76b3b2f988adc2e61bb94fb6953c67063f5b669b309cf38
#|736d21809bf4ac8db15419d2632c5c36011ee23506b440098fd00240a07067663a38029db83b9c2b41bfb4428f04ac5e
#|6836944b970cdd25e3f6fbf0922446123d771446ae18fe9fae5ff702e2c960798677901703735dffe688ad1f6d32fcd1
#|f24f50d67567d6b2b34ec8e7baee83d1dd766817f8884cbe1fbd29634f81b7b5078668fffe70308fd146599782840adc
#|66c505cc2826fbb5824407fdddfe5176d2d7fe94722b279600431d8c1d617b382293397e86e8c1f6289bccb255b6998c
#|2f0020d833c98e10c00a8612caaf083f9c8dcbc7239cf044abc4ac26c626643d6442c61f855d1cc5bf3d8ea347d90104
#|7b0f2b612b5dcb62c76afbea20c4dbc21b690a0f493d238ce78f7076b02f00b947e8ef40627e7c336df5e8f533558481
#|56cab9555b0e5799905125d94a14ab6fd30c5668cb9332e659d490243d151e754e4fb029bc4a704c44d4adc42fd0233c
#|93b642da8bf408fccd0e3297ba92328b2abc72efc3598e98e5f8bf1977861d39652e37e0c9dc8071fa246ec96772551c
#|6b053a39828f4a986c851ee712fc0ccb538e67751cc64b9c1b21ee4535422e242a3624a7edaf3b99ac7ea6c0cf885862
#|42465d6532f911bd63090ebb309c82e56de10cfc21bf8c8f987568058251a9a8928f258aa23626cfdaff913e2b30ce69
#|e1b039d336db7910b5b23efd98ac1a4bf5180bdb1f93f17ecf021068019f99f1a51a9321f18af74f16076488e1b6e6c8
#|9c7f26638a5722b88dcb84fc1488294cc3d60e7ac6082351c2d4e4b09729b2c91875a6ed8b84ac1001db0045556742ab
#|847293b6291a91e816402404fced06d0984feca89a9731bf8574b6d81a19a1a707e1ffaa4e2644df119de68e321a8053
#|825e26b5233241522b9dd1ecc85c66cc1ddba2f3d7d95943f2ea10fa4464123789313c6a519388aa4662d256904dc2d9
#|0afa93a4aaf864342269681b494391e79ea04a99cd1dbf419cd751a6d39c1c5f9fd823509fb4843977c8f3957cf8e318
#|cddf93d7245bc3aac66a6409137b274365572396a1739845081da2078127be8d05c77424af33311ce9ce38890f61c6c7
#|ea0bc5d81a5d58028d4ce54a95a59c9a9fb81d3f9f4adcaf3144924597f45339d3c00e49d5117646cadc7f544201df85
#|7a4c960a5b2db363c69c42c23a3028f5b3bef26532c57339561c041034311fa090903805a09100c116dad9fc88019f6d
#|079d510b056b6578b5c35b9f21c71b84189304319d8873cfb082ed2b4a8021d8fe249efafd56806a7b9cac85f7d0df2f
#|864e25bcd0ed9f6185a6a3cd1f2596e860112584e3b54d4c2d21949431d974df996cfb950c8617bd20dcaa5d67a8cb6c
#|8d58e2884c7895e8e9db8c99916f611bf3f5bc55847a83cf5a3e19206332c2e0ed90475047c0b33ed6749d911ad3d525
#|0b66bdc8a7752c3d17dad9c1c476843cca61c50f219c21292d336568b344ab4d7a04b3027b93026f636ae509a126c36d
#|389325556236f2122dcf3a7ed41fd24c519fd24186bc1858256e34591fe908dbcca48ce1323559046424961115e32112
#|e34ed10b66664237387a7f911af0b5c1c391d40c7a1026eb162b749fda2aae5441499609ddaab05ac68b95c4e535995e
#|c1646768d4568b8163ad60f40c52361b6e58a5ce2bde73a5a29a34cfddc642ce1b4a6d96aa5e543ef56b796b960e8b7c
#|c693d832216330a1a82134a12332c1d5184ba00919930965542ba29512d800f66396392213a45734a7788fa66a41f5aa
#|01cd8a8c60f1414c4e39c332bf29527387658a1bcc9053286510373873b5ba102bca9e6df25503b92348d0b7d0a2dd10
#|8fb20dca9c1c4e97522494a7c58ea851ad503a0e6a783bcc9fa469193c69d8f4798a7714325fcbc3a51f9354a08920de
#|2765e8a813818f28878aa7cfe56dbb98726c950746fab94e405ff1bab36a7de41882dc569548da664eb6b1ebac988566
#|d525926db76995266d22c21cd78083304d7608ea790f10ece18fb02fa441e224ca29a14341a32c277be48a3e1fbea80e
#|92d54f946fe918d7754a1d4d54278592d31dc34edb2b32696a9f68cc7365a71369c9959931b5e1fa7125a6148401db07
#|4e8c5a02adb75d93aa90d80e2b34424733fb91363c6a750f1b4d2ec6aeb2d1d12fc6cc626dac101ff7c241af35a3da64
#|b951abbeba34f148c5ab2613aed8093cc25e36300f5fc34246329c1825f9b772fe993b5dd9c38e3827de489a74fbd4ed
#|c419d1a0e4943e94b9e5d849e7eb3d0afddc2a76f438952d1003d949b59e5dade14b9c59cd268dd3ac8e43f7d98e7dac
#|05c418c7e692b0869d8dc52fe2dfabc04248b086ca960905bafcc0275a050d08a9c0f58e2730206b1c9f008857f1d38c
#|5114706b3245dab94487de681573ec6fa2f0c7f2b50a722fa0a50b981c828d00483d174c715baaa8c095692e541c8e8b
#|968efe9730e55c27a09f3b1255caa69a4d1faafa84066d25298c88bf0fbf1af9c0fd7d16f74768e7d4b2b1e37cdc83ba
#|00b15ecf208e86f1b06618f4e07263b24a9df06d91778ca786dc28ec11a91c1fe788751fa8e2124a43d5f480523d6cba
#|2950fec8bc203aefe10808d979461ea623c0427283b262f4919239d72ebb0e7c98fff9139a6571de4fa3fc02b7bf2973
#|a0c0e52f98763aa786975bd99bd9bc7fb861200f3c013665376d607e3166cf3b7136ef6403b7c342bb6db39f76f0d6b6
#|6edfb4a5e8e5f12a567c665381474578dc781ebba1da376f68c75ec04b41fe08424e0e1bf97e16c23b4c6e35765cac85
#|3b41740a84141a869e8263d882526142ae81553a783db39b5b5193882a1dfcf198f9218389092940993dca55a24abfe6
#|da35337374773282ed56629d29aac01234aaf487a30afbe394a890e2d4ddd11a7640631ca302ec3675ca1e80dcccf1bb
#|4b99bdb74747d5583bb7d23d2eb326cd80c71b733da8847bec90e149d8b5cb5745c1f6e38f12341e16a38a7ee451e290
#|7e8e08ff643bb4b340c351ad1f5b8c310a833cb4088a54f2115a648e7e476195e31d1c201b6ff77ba2ee2f4693031dbe
#|3e9457460187cde66f2f2aa9070bdd3d82e1a962085915c209113a0bfc3fbd02f2cd5adf8ba5303dc7f86472efc8760e
#|9fb24728ff9bb53ec312b77e3b504e5395af90568138470d34cb92584495261155143b371a707c8a2c8cce2dde9a39de
#|5815bc3e64d3f3c24d350e4c4ff26a225e81254675f923de9ea1fd18ab1740f6980a1b3f3ad939e977d27ed072c0129a
#|880915f01ef489b3a51555b34fa0216573e72be593e439543304c811c51978ab323abba1acd2400e812d79e6247bc6a9
#|57b07a9399ed6786f22ce874d553a3a50290fd04c13530298439ffc4153d155417618242443f9d584860d8b3c655e80e
#|bb1dd3c4589995feb94e88db192c04b359e91e2320d999a4ad0c862980427c66b2e9b387b72e8533b59e289869255a08
#|ff914e219badd1181f6797b397d965529e51917e8c30cc152b1b9d6d5275147df22566875b3489e178c49904944780bf
#|d27a4664a1d909164a68062dc310695461f607b7f499a3bc9724a7334a51eb4315af668f448c1ad5e8344a416976f4ee
#|ca15af2c3b4992d4140b516cb525da30ce2cb5e584667f8629669e698a6f9519c6ec6127a3965148438ae4a9bfff25f8
#|fb342b6ea72dc2d2123a784ba5592309c4bbe4ec8f38801f014cb37c04a185a98fd3acb27d2d8a20c939c633295780a8
#|51637ff24e1982e8a88eb784c3e6ecc4f12761f62959d31add445775c960d812110da2646bd13ad1aef4ff4a5032c8b4
#|44f06f89be265710fdde87ac3a2271757674321dd52c3382a5c5ec644a989d20e7ce1e8597031ffe8b5559ef313e5480
#|627f4edbc8c28f821fc54bd232ec62f8832ac247c313e333b2923e644a6a190505269159bf7da43f4798fe1c61fa7384
#|e9cf11a63f4798fe1c61fa7384e9cf11a63f4798fe1c61fa7384e9cf11a63f4798fe1c61fa7384e9cf11a63f4798fe1c
#|61fa7384e9cf11a63f4798fe1ce128fd1c61fa57d0e95f41a77f059dfe1574fa57d0e95f41a77f1599fe1574fa57d0e9
#|5f41a7fe9efe1574fa57d0e95f41a77f059dfe1574fa57d0e95f41a77f059dfe1574fa57d0e95f418fd25f41bf50265c
#|e8b0dda27dce297b3a721874fcb6020eab98b7f4d596d7be35a2c2ffa1e45cdb6bbf6fb3ffe1249df5022b5b5dbe90d9
#|b829bfb2428f9fceb241cb9bd8e67eb2e42a659d20251e3e4f2078d8f2db67b37104517c2e7422476364406b81563118
#|29cc738ecf1901e91140b183623a255346bd15b93d976dd29677d69e47f0f605a7123f4a6ec9d28c5fb0436bc59b7119
#|0ecb4f1628bb278ebfa54ea5a7762be5df5d8a6dcc4e9307163cb5c16ca4e1bde0f8ed739ce035a3e169071425db9427
#|5d308c17c87e411b4076534d270820ad687c4fdb0b7cae0f96d77e2a6b4902ecbf879b59c536b64a18b362ffaf451ccd
#|db09632c9f0204ff6eb19accbc18e2d7c2f806ee38eb2d36a1f853a9a25762855f9520e04b378f8a96ab4a6dea6d4e00
#|0101db7fb7544970288ac3aa68398d47f0ef9cf8cb9645554457478657d778c8ac1a4350824e980ef4484687de220754
#|56705012dcf0535bc98c466d4fe6b2cce681188665ac1b9bbc9264ae98b4159f8f86998c46360dfd4180d1183029ec16
#|47ff0731fabc154c7c9b0320ff9665eebcb3bfef78c49446f274ec4f537f67dd5fda6bb3950e7bcf617f140aec647dcf
#|5b06835cc9c55895a0d00a7259040daae8fbdaa68c4cfe607bfbfa4378e80fa692efffb602515746c8b9d2e44ad7ecf2
#|3aff404222e0bbb9906f39deea80ace28f30fd0f8eff51d9dd7600c0ed2a9e1d568aad41e70b622198f2cc27fc43a127
#|42fdeb5756e08c7a9a53886114520fb8a45577a2b4a857222ad284d120493d5992e661cb5c43a213b5d54e35faa3dea9
#|cb2c1d13f5f02b2b7043ea83ec93932aa803a96e418dcf62accbb2dc4d67c5041f5c22e62e400fd448303f77d1c37c21
#|a934e506e195228d6d91712c1b19e2de8a08ec32b5bd15b61910a02dd385c7b4d461580b01991ee8a0336f7f0e9823c8
#|d15b6a12d5db7483cf8a9c728f65a0074a490ca63e65a01128c17b629c22485203dd9221d0bc2646017ec2550d9db937
#|2c25c11de6aadbcffc52d39838405443a9297641fbfb6ad81dec1bd49187dc73619521e7ce67b92430655e7e12e05071
#|b1b1274cb8a913f8dcc5f52c4b4d388b1b6a5ce00cf0f51a5fbd2f6bea7da5cc0c1b6fbd34b10e33aba2bd4dd874d65b
#|d1f91443eb2a5356dd68dfaa6455e9ce49eaed924a306eb3e4280af376e2c206e2d2dbe102180c8f6d390a28e76f9e10
#|dc70b3e698a66c1ffbe3ebab40c9d1d7f9b2ceb1ac8bfc6bda59a3258fea2d3ec979e955e26e662820e55d435e347ec5
#|f17fb798bc24220dc260c6a777a77e1247b1ff05910d9fcd86c27b65d5e9711b5d5a9da2615c6d7a499273df74072e7e
#|d8f22b43944d51ef7ee1fe602165bdd2794bbbb96006bf501448987df4d3bcc72231471ca8b2e85be22ef696c99129db
#|b799c18aa2d6a556645c17cf1adaff10e74eaf756ef15b98f8fc0b1d3f85d7987a89c3c39586f1608d07a87c19cf9521
#|14e9d92c119b67557a7f9492c86d521c5bdc23009d85cc71e9a54ee4ac1b1a5d5f2761e5ac11b09eb1a5026f7783fe28
#|00e2ebc5446f8ae5e3afb2d273150e7fe2edc2a2bba61c0116dbfed2087b39c3f51ce6b8ecff08dc08aff2a5df158f3f
#|e173014e9f9e43843d72dc52d149c19d652b3d96737b12817575553285cf8a82e61ad6e4b213dc2980171cde6945325f
#|eef8ea524e30469880d2292d33fb4c770c4f49164563b4ae24a3b8afa85163bf91fed570e75e1e9aaee7fcaf76fc5908
#|decf9f59be21014163f16864e2d9a1e54d94ab779edda36cf3c9cd367d9c71a9fb27ce307fe9003c1ee66220e7ff136b
#|cc60c99dd5dd804f699cff2aef596279ed068eeb8f88acb582c7334f2edb618fb26b93d003f18cb619ef46db21c8f627
#|c2360670a748363b1b49b681af3b732cb387bea173908637d5b920668febb819cce8aa8bb2dba927e715abd3b770bdd6
#|a9e8f0b02655db454534b32ff30dc2192d1567f4270e30da99b93cdff58dc37c14a0d9f223676b1d9b5f5513a596036d
#|33aeb358f750e3fc8d531286593dc6c64c3110c355eea52e8c4e201bb499cdb541bcaa63b9b671de4f27f0df1b2ab8de
#|945eae76f6f30bf43355e315894260f66018cbad80983d5cf470536cb14f9e3eb1b69bca89c88b677586286dd6768eb3
#|37c14e0f97d243d4900e7b63997c8ed56eb2bf413b6bcf71aec86ddcc0b78cb39672c997da7e7078647e713dff7d8af5
#|fcce8b210b543d70b203467567aeee552dc741cf7522322c4d904fd17a318d26a1a469f7270e9b5317fc148e04ef27a8
#|c01e782283c79ff00048217ff26656f557b99bba596b71173bce1d381d58c54748f7ee46c0cfc89a69ecb153afe747e9
#|de3b3d2ade52f97f12bb2f39b4d462c8d67bb44243413f99b28128d3c879154f43871c76d5715ecf75248683aefe5fc6
#|be3ac523c84fdf35bfaa71afe33dcec8b6618563658fc723ae3aced16b9be289034acf055df6cc46d7580855dbd3959e
#|79e3370d754f3cc3cdc1c1b9a74f289e3e745b2e7ff258fe5b361c5a797df26dc76b9bb8bf1778701b383da7f3ff95a3
#|f600f146e768dd56d98927c8447cc1749b9d7cbc97404f6cfb79b7f5993656fc74ae6afae63b7275b9cfd9f6f413bdc8
#|70d1169abb918973ee66403a0fecda38be512df072df527abada36291c14398d1a334e4162fbf3aece0473b43b7d9cec
#|bc68bc0d45c8afc425620361f8ec781f870bcb33c731d6fdad5ba73bfb63c3f5d2c4b5251696767167c9c232795599a4
#|9e449ae9f3361bf9d05c9cb07a3476ca8a71bde8d4c9a24ac1983a30f7e27c5907ee65a5d5bb69c2664fb7d1eaa25a1d
#|8e4a630a6f456fa35a728f54bd6d555da5d6db8eb0670abc132616f86341d080f20d2752e79d4860ed8e7f4cb20d0eae
#|c68f63caf9e2991edfd8e9f758e6432fd0552c7574e8accdfa74553631e4fcb218740a0ec503f7852879563db6e8200d
#|e86ad7fc3c302c703d8422b3eb9764ecc57b5157050eb242d3bd5e1ad572935d5d942962351b1534d698bc727db4c346
#|0dad278e2c1f91f2308ae7b097d8c07a5e1cfa9d3c9c42bdad181b9a19c8ccc6dcbb9ed858b09cc5e8bdc6bab1cabdb8
#|ce5d908fb9d5ae89764fe3a854cefa728694cee59681f2d5700f6840d93e38dafcae09ce6ff36b1cc3c6e95a17f22207
#|3b63a2ca05c71b86b07065670e18aff9fee8338f18a3ca065354a19d2f6543947b8930574dcf2101f4d45ee06254d9c0
#|8fdbbb3c665d6432ffac46d8b8f3644fdc79d1606845c6583caf3f9b86147a25b5d1ebe1b44697669fce7307504b378e
#|778a9ff76e8ed75a9dede1d70e4b4b25bea8b8bd3ed94b92774b056df423e8ef39ae687c37122549c91e7c175d3247e4
#|276d8c5a575f42a907e091e6a67785b3f4e47795ce4d438facd1e246c9ea0215b8caf13b91d5c0cff39255416c41cf98
#|2bad1265c9f6aeedb42c5925ce6b057fdbd0d8398ede26e42cf6cc551825e0b123eb4da455e82a1e3cafe7b36851bad4
#|f14f1ff0ceb6a30a42787031d046db719db004e04b047c87b77577582f8b9e0599a05dc7fcce5b327e0fc036329d3229
#|7657bf5c1107983e3d3ba56201bec3e1efb33eb29bb78db5dba1ad7566425bb4b6e2d05cd2223cc38ea878ddad59f628
#|4f469b9d71b9ecae8975d38b97d675df9cebbca3eee85bd9a5c509f36fb43a2cf649773bb4e7b369e76f747fed166139
#|0847072df63207988e087083f6a50c5b38dec72580302bc8ba523694e773205ed6c35f26342bc48e24f1d68c4f0cb00d
#|67918d230031b42bc4ae29ace03c932b47725b12e6b62dbc5c493e4003f098e323fb988f20c4cfdd4690cf65837e9802
#|d0c175de211eb76a12ea7c003a08fe39ce649b802561ad8275e57e5ef5f24898f426f746682fb9c3c37bc64f97c64c2d
#|f9f5a3d8cb959a3118e1bcec8c536e65b9ede372174d87f26cca8dd6599b6abb375759078eeaf0feddf3c7d0bee1e6a6
#|dfe09c32644b037e5537e02cdbeebe280d58b7c36d613b5c126187c334427982b70ccff0f6990c4f99a89b1cb5b724c6
#|166f66f1360646927bbd4ac6bd2f36e6a1757fdee8c5bd46cf6c0abcffaf842d61d48223ceb096ba195372f74edcd439
#|0e1ebf91757febe63aeb4e9cbfb1f1aa5bd9fcf15380ec993acbed9e36c48e9551eb551297805554bc5a678a575bb323
#|1caf56385e2b8ff8cb9a91c823a82046adb3cb884e6b6d0fc048a0a5768207ad6c61abb00d3d28bdceeec4032a2b28d1
#|88744636b016b9a29e1fd92f3742fbbf58ceb393da497a727cdcf2b31bd2db4f66a13dab768a0c38676682e0f3230811
#|d3663c9c65bfad651717378139c172008dd9193dbb9cd3c67bf88fb80c7fb3d16bab3a4ff072f40c2f47df3cdf821682
#|0fb4f9edd540fc2312d670f541be5667bff59d0cbbdef6f0a19e2a4a0304d0ee673eeefddd48965dcd61b7e583fdcbe2
#|77388d64682c0960a86b73a3bbf18ed36f66eca747c0239b728c17cc4f689bd0797cd1e9077c8a75b271eedfb0e9f91d
#|195862bdc39e60ec405d76d3a54576fec93f77325dbb5caa2e89b3cc976009db9d056ac977edf8cf79fbdb5976193f2c
#|db6e9164ca5a7329644232cc0df397558a3370f48fb3cc724eea9c7162eedf9c3aebe4fcdd1bbbf3c7ff5bde86083365
#|7e9bd70e65d86fb3b95b07942aa5a4bfbf9ff5c92dd1496158fe3ea2d5c836531d325245485405229506277e71b10a38
#|77b2f66267032000b90347423b7bbc370ac83f4df153ff414ecffe2d0bed84bae98ff247bb76e60f323e318543dc960e
#|0b40fc5ddb8b968d3d331eb9c2eb41403784d17cd7f15bdc3ac01de7a4ed75d955b0d639bbc01f67744ffde4cdec84f9
#|f94de3ac7b2cb8255515dd63c6f74cede029cfd95557b7b9f6ce794598989b7f4adbd7593eb7f3e24d76e3bdae5d6c68
#|3bdd99f864ee30ff4b9bb6f1db8166d9466fd6945f78ed017bdc9dece6cd53b2403034b576e82476a06a42f1aa2cbbe0
#|14e8e9bcb911e84fbf950d74d53acf34763acdf9ea29f7b9e3e7dde8c206c7bba777dbc76fe9ac059adf5a39fbec29c7
#|6e645b58f53d5caaf15d9e78bf9de26906e504f8fb9c0d1333f3a6c0eeec81b11d5c5197ccc84f7dd23196fa8f5a41a9
#|ffa818fd33334031fb147d04b283967f64988bdfc8b265e3fd47045ce82d52923da7f9ac94e49f6c1b5a18bdd7cebc4c
#|247957acd89bf31f2520db5723ae2af216a3f46fe316286def5e760432010edbc294e3ffda2398de3d1598bcc42d70a1
#|00eb925a9c9efbb7a2c2ff652be489d44fbd8cec78aefa67ecb78378b542c4ae07b963aec8b079f969072d3fa4ac102e
#|1615d0966885b4e7e07c68ca94eee4c190561128ea11f3f2410941aaa6974da5a6ec944ac6984fc3c2c4193d214ac871
#|c52330d8a2869770c9e9ac97b5882d619b28b700deb28208ac07731a9464ec9545d1928c5fffe3dcf83aca981aa456e5
#|716ce551144e791fb7e4ad7c682b5f489ffeb94cc0d93b68c74760a2549d9e8970b32b2cf3f5c498624a5eb1a56ed771
#|4345ddfea0275042cc85e82171405fce067c30a1407ca8757eaa241723ac20bb5b21ce7745f870cbbdce6f1b858bfcab
#|9621878ede2dbee469fa76ebf89e3be4fc54d991ae28e3769462409fb5800755443a44cfe7388e92af10f7e27dc277f6
#|d9062597d4b0a2db7d95aa972a56d76a94b3a36ddc7b79288cc335fccf1cf9b330a1c7e81427c081d59f39877db66f63
#|94b9bc7919df08fd80c7cff86d6e25784736f2e6b5440b534a4cc6ce5ccf8e25a69754a1e89d5545dd16ae18a9d9d0b2
#|a4667306d3e53e4180f74adc54686bd900f7c220597d4138001adf4bc8471f32c1f6317e76586a3e82a145cc87d5a25d
#|2d700ab2ff54fe48db4584feaba2bd4cf4f409e472c70378dc43fafb08d96564152ac06f44fb9b5202acd60024f9316f
#|dfb07cfcb7a247211bcec6f5150179ddf2e0ab62c5d5d12b4a582b160255cc11b84ed657ce1494f3323237fe046376ad
#|53aee510c5b32f96db1c9302750285660f87d5a2a57ad8c32d441995124aa0b3f6f0b528ac26eb2e0a6f8492f569aa93
#|d375dbf8aae611d4a4e1f19b8e8f288b5e26e64a8832e6b561b218ef5b1bed7d38f78f6421c586bfaaadb5964f44582b
#|608f78a4ad5c85c681cb4c92f485c5562206151829e511ef091fb4e42399209f3d84c3974d41696d781520582ba65fce
#|ff870bf6207cd7f2ad0ef72587746190c35ad2ee11648bc491e18a7bb42d2c32edeb32a20769d2bd1cf0c8007996cb73
#|b7e33fae8e00a45fcde9df703c4a78dcea980314c23bbc7dcaf16d3e265e5d2688690c8f8f57bf21de2163c265a67825
#|299fb2cc314dfa5a9f16a9e4894b26ef9030225b641e1f9d7c32eec8e7381e82f09bd8216350faa6e3cb5941502a1991
#|743b416499e39bc722a7849dd010a424539ad492a7ddb561e2c74dc45f15ed1e41ff9866cf18bbb01f58bdc31f5f72fc
#|1e49fcc7f0728f450737187a834f97f2f792f631a18d1f9329bd023968b15d0efb9ee3291616c21601e8ff1fd38a92d5
#|8f092ce29e0bf0cfbcfdbf88baf61026b8eed7c836bf1a6e75cda36d2c13fe0e8a6a6771feaed41b1f86fa2486e64b56
#|e0443135495f444d92a41ae9e39dcaa6a4477fd7f19c5d518bd1df4f752a2f4212fabb319b1bcb51ea8c461fd7fd11d9
#|aee526fa9829623c46eae15ee192abc3a9246a51dd1fd1257fcbb7f963d162ff578567ad0e0725dc3bf8e3ebdc135f17
#|9ef8a6e5cd7ad0f13b5f17eea93b26f54168db79677b588de880ab231cb0ac527f6db8b4fee7685f5b2b32ec9c8888bd
#|569893a499134da08ce2d063e204f790bc8fa30f5afea1afe5fd6bc3924b4429b9e7844dbd4f1490ff4c2ac97f16ce85
#|b036bcfdbef07463085274f81b4179aae692abc32e6f54e665e11d497df689b62faccc92aa8e2130de71e80567ad49d5
#|7d9a92e3f5bc96738bd2708c7aa382a70c44978515b5488bc05272a98acbc297853d11f7b898a13e53bd3dc714572f2b
#|e77267bcd3f569f75fe58edc177b895e9d78748f76cf95960015e91e2d62d0fcd21771c95d2d2c364a037da67cba9ab4
#|d4adfac2f9b12f7cfa725373b4d3576e43ef848ff83711a3c62b5e5f788ff2e8a312e81cd3415325e8fd7da5ce2ba1e7
#|ca217a5e7bc285d61e22649fe97a2847f784dfa2cc113e95f06d49bc1fadd5ec87ea6d0ea9dc16996453c8a86cd49c62
#|2491fd7de1edcc2177e739e11e3d47ec093b91f40e79228a817d97bb15146f007b84a379b7368bdfda2cff36a7dce2e9
#|a2eb89a8f2acfbc41251062ce137269ab5a6388cfcbfe9046b51c338357c0a349ecbea7d2d791f627cc162ecc7dbae12
#|2de5a27dc474f5b0496b5419245b23a099c3ac88d1597c7465f474807a9b5dc9d889b679f4443e4a39ac285f807a3b4e
#|80d688e9d8b972a437be8c43d48acb4cb3fa39442dd4afe907e9e79433a559c84ca1da0e1448fb4fd5289158efafe71c
#|8c30363c64348c78e389b7ae24a346c398659a059dcbb5fe597cd78a2695ad290a59c9172dcf23ec909ce811b4674578
#|aed19570963ea55ee3a64b62f43ee89fe918a640a73e05f854472f2175b882f91baf1740378572cafe936cf6b7bc13ce
#|a5d9f6da2b391c97f11184657cae04a98d13f9746867d9ea469498b3c2a4cce5d14109469b6df3741c6a150a9743ba3d
#|e8fc75a950f859b67f4c12a48d9d445659119624260a2d33d943c9a8b52259d4c2e043f9031e13af769ba60c7257a271
#|1825c478d54ae255ab8857adc407978583556b74a44a12a35aa3c3486bb467c52726e3d0ac08cdb79a829232dd1894e4
#|4295e547a3dd46d949546ad3618ec67905e93712b746bb6aab760a20c671968146762e275e304b081f6515516be9ee1f
#|5f4e440d254946b34c1a53e4bc52ecab551c447c1ac2736c314578e85c663aa0187f1f91faa435717dd21e265b6e2a4e
#|a4bfcbf36dd73acbaa4986538d24a951d1da131621a792d36f2dbf029130a6cae05f835a3f424d95c10e9709df5f4e2c
#|5006ae6561680d93f5690490a9f5284d5531cb64c92bcb29ef6745d32f8f259b65728a9955fed095e18dac14abafa8a8
#|d4974e34c80109aa6d3f51f6b300060954f36a818e36db6623ef8fad7f06a32d7930ba2e9ac54795d42ff1e709e573c2
#|da5769314d37f5069b1d234c1d8b49ba3b69edf55a2dd4cfe7526df473fec7686a1c14940f30bf7d80532ad3a113e6ca
#|b7b505f2e616286fe343e8238389553dc7140c1583793eac376a2df45c8c5906f83f6dca1dd5e10af6b6080dc7a8f7d4
#|52d7c36aadb88ab93a01f1276c431630c6fff8a156121575d76e262108eba86a0131124a4b365e8a11da798d8148bbe8
#|399524a9e5d1db94921bafdecdd1fdf5b679a895afde4a56f77667f988ec0481ab89069aadd06beae668a8e77e446f70
#|a84979b93346f2b1c95e17b4269e38279c1a10ae668996a63ded02a4178ce5ee7ca25645180b86b20a8963ecc87a6065
#|f42591dea3d1073f41b44d8d736544d68b2f6c92bc2a897a4952b23a9536b932c10b1ffd6ab39295ee890a2cad092aa2
#|59c9ea81fa64d72eea2331d7c392d5c51c6d28c90d6205b7ff39e17b818495d14591729ba051d1f8c24116a208c801bd
#|661633474b3d9c86ee1da300b34694ec2307efdbbe16c09972a4fe2f4345f5d13badff58ec77d607bad62cd1a920145a
#|b4c70f611c98356a86372bdaea86b3d959a5a6cc1afda8322b8d57c353c847373a7d4860c1c74857f51f979494fafbc7
#|c0df67954ffce964bb98f5be1748b322ca92ca9cf4830a741f945ffc4525b5b2f4bc602418d2d159e50b532f600177c0
#|0504ea63218a4f3cd9873340a575d4c7fe8dc7c7f28847ef9218f31893043f124a8e17b2beccb857eeba1fa1089942fa
#|0a3a7d059dbe824e5f41a7afa0d357d0e92ba9f41574fa0a3a7d059dfa7bfa0a3a7d059dbe824e5f41a7afa0d357d0e9
#|0b9ff41574fa0a3a7d059d42b9b08ab143fc9b0088ac0a03f41f22f82a138e70d06627653c620564e74acbc3a1c5c7ce
#|2d1310f983a0040ead04709518500896d596903f5ef84364fb80144c1b3f24181e128f28b67145681fb00d1ce48aab98
#|da5952c372e842cb407653c652a60c5d634b91504bcb5d7f395da4e4c77d30f1a14886d2c00036766da21672d04eb4f7
#|56aa4c3734ba421123cf69c252e96c57d8660ba16b29ca5776aa9b96a4942dfa05c22acb475a45676b2618f5bca326f4
#|f8961de94a00e8381754ab4e44a714a8619323d82bfa8d134f1ae323bf87552cdf67e5944396792d206b250ebed70e1d
#|31b4bb26d8b80b8046f6d2ef39e53f647c317e2f265aa74c57768af817d9163d5c20b7cea3271ad5d8f9f34d34b8dd57
#|e3d05d030719947095baae461c5d49f6280940d471ce26402ee48f578e0956fc5b68a7b00bc5e3c15a7f0a8528b56f9f
#|3f4191ca79ca7dc2669be767905e6a86ce02fccd8c8f1f3439e00cebc478df7cc0f603143e36d77aed6edea94c7980c4
#|588c2166df77d5802c7db03ee37156bc72b37d039db2dbf64d5467059d73780b4baf22ee5c12506005fe439bfb7ae776
#|687bf2a7c89e7ba7da288391831a0a4cf1c70c7913bd49e0b799a15f4f79ca5e6460a432e041601b93e65691a446135c
#|5476d383aa31a949284404d5024967129caa9be9e3d9f93a68bf54cc1f62fe2e72df98189fbf629257ed39c524677a28
#|ac93e2a61bf4b4553253d3547548249d24c968c4d3103dd676512c8199b55d6a636773ad5abc1db4431aa0621b0b2170
#|73e540b1471a001515682ee4a36bdca03e919bda200f57ac9877bfa2576587c2a505c850d000f8d3c7de5a434d2213a5
#|5e8d144a5523e06b6f93d150c408fbbb7ef4f2dcdf362da16bd83abaae95ef025b7952707694ec901d1cfa2a66a84825
#|bd6ab1b52c97ffa5a279373349890657f4e4a4619cfc49f689713c3233b3fb47d5c37475b80e40e783f3d8d56133d82d
#|f0abf95e64fcd72f1af1c5368c3e1c2e57e0981ee0590f385b13ef7b40244445b615b6415a54e06e93031e0adf29a403
#|1e1236bf8a1463ba5f4ccb7749aba6e5baa27f3dfcea514eaffaa65ceec617de5191532fb9a991cf495c722fab3544e9
#|a84037719aa59b3ab5dea84007c84066637d460d29ce9335a88a8b1a6d3f046542972909eea76ae8e3d4cb3b81dbe603
#|19af68196707054cb15a162a9b9d2dc007c82ee4f56113aff62f14b0a9ad4ad1c6c0f8acb2280a83b8b5712c55389b3d
#|452e5adcea80b6a5aa2fcc98cf4ecfecccfe1f4a2883b918123767372b1a5e25b203ea33c373c49b9dc50b895695bba4
#|9ceb36b87a6e0562f6f51a25c3becd67ddda9991697d8595ac58d286803fd6a512a1b77509d43895903b878788d6b035
#|1ea27545f88a5aba8408a798b6a98d09efbc31b75dfdaa1bef74c64baeee714a5d7128a29600285ee295caeea5c1513e
#|93cb6e2c56b78af43a8fe349dfe4e479f488ad968b2f8e4f52eaeb35b37169a560de40cc40bf17cc9bb751863825b31c
#|60e7c9bc46f5b92b5745cf8bc649b7eb7c3caf55b22ce7346dd35c7a5e8ac5cee83c4ab91e3e9887bcd5569051d1f21d
#|479a960c83d47ede369a50a9b81df5926445e2ea94c2ffb0039ecabdd5e8ecf12baed0ae5ade4e0578aa0ee79d156275
#|c589f40893b7fe953e9e3bdd9664ab88dd5e4d841f7379a7274c5e73c90a366522366e4151be933f95bab08462d51551
#|e9b2bcdb442638b8f1ce96b749aed1dff801e48eeb3ac40c95ed2a62a500939cd230c6529128020f27fd3755c4619802
#|448d269f3b66d8ebc64f34ac986ca131c99748beb4c32e524ed08a5cd4b86e099913a802da92a0731843b6595286289e
#|490e34e6bc4ae2cadc9b8671e2258d594e51c1d21013415912cace9b926de7a60476f8a4e8bf89c3ffdfdebb00d7519c
#|89c23d73e648a3173a3206d928b68e64810db22c8120068cd1f10bc9084b3649108e63cb3cbc76708cc892ac738b808f
#|8c1c8b8023f148c4aee3d8c13826eb10936c029bcdbd8b1d48c8864d0c979bf5bfc5656137d9f5ee7551e4fefb57a5fe
#|baf557fd3dddd33ddff463a6e79c239ea7eaabae9eeeafbffefa7bf7e8e81cdc0f5a2768f9600146186d1897981b9e95
#|d8a4a3a284462c97c479a5a1f127b5f3445e106d8aef66bc8ade315a59d1079f8ee8347d41c9243ac9569774ebe89c6b
#|6a9cb17e2ab36d19d98349f232719c82d356843118ea7d9ad2504d727faf49927a12f97b8d81bfaf10525b5c16fbd0f8
#|7b4de9fc3de2c88962b561a016bc12760aa827a3b546c558c7e52949b8ce52aba94ee974fab50adecc245f6719f9454d
#|12a9c68ab4f8c23bc6c89dc425f76c6bdaebedd996befad517bdba945163689fc94bcd9aa24bcd1ae352b32656a4e198
#|1304db70a959a3cc2c85666ac393d6444ead53096185155f24089945465b274bc3f1289b3b6074744d6409b2106acc6d
#|2cf692684596cd12fde98d2aa5b8c84fc72dbe849e1b1324233cc8324d9db10c5f40a0a650985dc4da82eb6419479995
#|a2fbb4bdc00ada028af00bc0c8054558d1ec52c9cd2ac8b0ad52dc26acf8aa433965788b2cbf822ebf822ebf822ebf82
#|2ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf822ebf82
#|2ebf822ebf822ef815743f8a8726fda0303540a0180a1cd64b98abad04cba377375c5b00db85ed58c04685f1b6de0059
#|47b9a920064cd09a0c207a97f545c84d89af3b4804cf3a590d1461d20300e863537870806d37a002dd123ed804d08ab1
#|61f3c162ec309111f61ba8b548c35bafe16dbd3103b15e636863fd856e1d6d93d14b9ae2900b30f8f57a68022da6b33e
#|8eed7e333ed747f2463b3859471b49ac1c30c26a92f4791bc170a9829289271ada09848f473e962a803499b15daab861
#|92b96469cf65c469a75b23f9d864c4c3efdc841a17f685cbbbe304d8ad19e92e859d145c3b15a6df447c465ba0d2c175
#|fa8d8e7bb1471828dadf95aa6f2acebf9a8a282c9b0c3462ee9286a9dc3c8947a8c9dcc622b6a6be739b5ec2892aa5f5
#|09a353690bef692db9a7afdefe48959afdef9b52b329614c882d9e13c555b95c2c551d5570bc8abe4427b284a6246237
#|b7e72663deca51a5549e6b1e499a0c1e9b34b66a1870de73585f5cb157b036e57ba57ca39cbedc645ec12622155d11e9
#|3cbd24eed05f7431567e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d
#|7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055d7e055df257d01d7150af7aac3758582a0a052f5f246126da
#|bae07deb0d468adc28e9123c359f8012f94824e54506278a60c0e4874d131d449ed59d6b7e1c59139674c82626347f3a
#|4dcb7055617b25b2e144c650801d166384d36778ca53cc8f14a0a1b12532b3f9c6716ffaa256fdfb235e29edc484cf77
#|2d3ac586ace90b4ad36427f59acc9b486e73a5fedc486e85c37e47b281458c8745e191454978ab071420cc054422c41e
#|610c1dc646a8439b9ba4829a5ff6f78fb6bf1793cde591cf9a4583234976371c311154bdf1b90c035a9109ba00bf90dd
#|41906a7d64bc2db8f07e0f4bee92d7db1fe55273aeb47b3fcb1a252935a160951138d67a23603ee8c8a09b82c251eeb2
#|5775d2ef4872d81b2622707e4473ae8ee40e186b72d196b04863098b8ccd522e8aa22d61fe473baad44f0f2c9a36e458
#|211b4a78baeb132527f355966f6e78422e981f6ee747c6d208b2f3238f395f132a858099488686065912fbec28913b98
#|dc41a058ccffcc64f299e188d7e0fd09ff0a5c0003fdc5e1170fba3f2e3c18f9799b0886d7a8feee50f027820c35d894
#|e4af7e4d25d24553d19237b7ab122adafc8fb33a8fa06d7b12af313c6f524b28e08f9873e2b89a53501c4804fdd3bf36
#|a966df7d28499c2c206a35bdcfe255bbb1ee8a74ea022246fb34c7a5a669ce834d663a8a3eda9a249f1a4a7a0a43bf9e
#|56b137bd17f546c1e2828f3a7f5f63a6cd77ad2ad385a977bfde7b6fc1dc23a2637bc4a759207293c107291fd468cac4
#|25a3398cfea094497e7c50c39800329a728442933e73457ca232fac34bb4645aa3aa9d12552fb1770aa53ce7183b7b74
#|a5a70bf811662c63ee038fc2ec1a20a288cf0496aa144cf4a93cf3d460fedf4905283ad127b7233ee4d6af77eaa4fc14
#|9905de9d9c9ee843f2d37431890e832584f682b89abeeb7cd37b57b915f35fbdef89d136155d27bfe77ef42e974345de
#|dcdb4b7a4f4f74a2a6e9bf17143995f40b10f86cf953d0e54f41973f055dfe1474f953d0e54f41973f1559fe1474f953
#|d0e54f4197fdbdfc29e8f2a7a0cb9f822e7f0abafc29e8f2a7a0cb9f822e7f0abafc29e8f2a7a0cb9f829ea64f41bf00
#|a017b411d06b30db5b340579f055d6e99d86ad7b8b83885d707f855d9a1d0b16e9bb805c2ab4de4249f54a6237312a73
#|63285880ba25dca45f28d4a47b23998fb5b13f016df419236cf885b82dfe2421ffc5406f716b7b8bdbb437ce3e23f655
#|6aa1783fedd51fad57c3c93a3b41d4fa54c2a8f8aab1a80b408ec07c354e9e11dbd163be101987a31ded5546e455d67f
#|1588ae60ff2d20289536bbc94652928cd6fbee068422717a0b4a552f18fb63a9d250efbb02fd061aef7d17f92943019e
#|6892fa9506a6c334af25226ab9deb8da2f1a56d8ea850233326f4a52147a93785fbf81fca7c3e3de5bf8c57b6ac90584
#|cafef753a9a9738a624acd178a2e35935ee84ab8dcfc8af7de5eee920aa1b7d0ab6e6f9cf51ad6abd3f472a080caa754
#|17f9e950f40b49ae242627ea359346c19aea4d6e42bd91cc27cab9498569784b8d7849d26ba632dda68697afe87d7b13
#|baf62f0ad26f495cb8f824db9bf0edb189b9965f41975f41975f41975f41975f41975f41975f41975f41975f41975f41
#|975f41975f41975f41975f41975f41975f41975f41975f41975f41975f41975f41975f4197e415f4902581eb773680c1
#|29d23687316faa522d6744365ac8adbac09cc246de0933b0352903ae62702a6eed27d2fec28db41fc9f6a700c230c3df
#|c0181e21ed01426a2958359ed9c3fb1b189f78ed16b2f562d76bafa06c10c0bb7c2aed770a560ac5df61a11ed2590aa4
#|bd5192d20682b981308fdb192dad1b08871bace0801b000f9481c5714a89e67387d941a806a7187ca32ae837c7adc5b3
#|559b53b89d5be5230b4b9486240fc21161163fe66eacc5ed67344e314c3c62ed82493e422da49959b8ce2386a9a9a4a3
#|8c19c3cc67f274c9ad6e9b67336de8d6b4c3679f236d4f78c917d28c3e69d79e97b1579ecfad1ab707990d0fb325375a
#|5d903d6c993766bba8b92e4ea39dc480b7ba810d7fa1d63bf8a78809617c6cea3d80261ea776f865f278177a803ed6e5
#|2a8652c87da0622a851a2ecdde9aabc58fbb37b7ad7d2cff8c5585b77ee44594f9e40c685d4b559ae216de56d55698e1
#|6dd41b5eb34a0b1b598ba7b63879686f02fdf11b2cc821e44a6766b8ffe436c46d6c63d8913786e3de5695a9406a8651
#|2bb572068c0f1b41d4f24c9a687c23e9d078453b05c7f062e2150f5610b8732dd56f8a719e26a43ad25e7f2b5b85d192
#|46a703a49d69ddaa8b4e303ee0f1fcbf384b2d7550fae668e2a0140a0897dace5d3384881491e69a35098ea2a1c91f0e
#|013b39088209f6dc430d9e7f9d8b9e08925aad9fd4aea80519add603da91d3b432acc986b138cd8c3fad40db4149a551
#|732a309861603c307999642e9ddeb11c36a37f8ec83854fbcfa95255d6da629e8c92a6a1ecda1a310da57da540182123
#|07c96c0f9bc582ba113d330c90692ae10a1d020a15b489d10aab9df24fb46d69f3f3c21584c8ee430d5e7269f369d236
#|f3442b46de4196601be81b6dd8c8f8dc081966c4af486b37c5ed510bedb4506738f962e263d9db4dd8169202e6678a38
#|c514f10bb8f67c7737df148f1fb2dfa2eaee61ad22dd83842b73fea9b0d9d3c1fc7732bec4d25e3b6cf9e0ebda45dfae
#|b5e6653d01aefd1fde08465bb6b68dc66a8a139b083e79280f9d910246ee7a388b3ba9cd159cc8c670041e0121fac66f
#|abeb49b8a93d7a91d2fd31ce71d27612ebc5a7db54e57546d8c2b53f08f0378593f801022d0dad07587f29818d0cb0bf
#|50b6f16035face5286402590edfa8a100f73e38fd3c7bfb0b270a3fca18733b7cec8e5aed808a2cd06cba8d4ff543a40
#|eb09db309fa5ed3d78a3f14bbba9e272be427906a4801df62821b58594645bd8eecb2fc9f1c7c5911e8d671b6655e116
#|d7758f8c5b8b093e6d7bac98abca6272400c5fa4f8ec710814871b5d960554148491dcd7b2b81d7643a2e025071451c1
#|25847de8c9e2ef3bcdd370c7698ecc8c786a6dfedb11a5a661fa10fa8fafb594d7192c8d25a45d917694159752f290c2
#|7182730509e65b483b44da1d6cad0e96eaf5480d72a984392c4b2c2d86d021100736b255c3aa5d38c0984623aa6c33f4
#|98b80ec1ed56d20ea58263d2b5b967c6862593a3f10a2f3c483a072dbf7380948b789c8b7d38bc239e6ae9bbf0e6862c
#|ee54a72b706458d7951f4af927829834d7c37a6048b276e1387cea28499a4735f7d61d2a3781a645eb2e6ee4d99b5b78
#|d9dc2339d718fa037c5c4cb48cdbe62aafa5f84bf56a4a543e6da48f555efbc93aa39718f0c8d4738fd27331cfc5178a
#|e6f08d0c0a0a4f59e9d99de438d4733bd23145e08ef0a3706dc4f03992137718bf2d91c357dbd711ac4e4bf29284f286
#|c61e956357049342852ce370511f50cde2472c58dccead0af039b5cd9539c3227cabfe981b35cafa4c1552064f79c7d5
#|690bd72a34e01cda7dc8da3c9b1ac3528e4cf8175635c7095f6609dd7f8192a5e8dbc42672907ce5cae855937784b6a6
#|ab364a7bddd090c10c6cde3d0e2fc29d28800ef21dd1cdecb109856665584c909bc84225910228b483d97683e58304ed
#|0af258e7a23bc0ec1d066b1793559de12f2ab98a75f0146ecf73c52f36b926fc18fdede5ddd29799731135830e9598d0
#|6906f2e1fd8843354b226d4a882c30df0ef8a770551c0f4aabd0a17518d0a10a4ab48b60181ceed4aca2e3ede1714aa4
#|1b0cdea952470710e635a46d624793375a6c66d2b8b35465d23a505a3234e34e8d19739f15cc185a4e13b08d3b241b8e
#|35e0a638bbd519adcc4622236c2ad4f0ae35303c9d16a89ca3eded4e464136b68e4833936dac934d7533d35a0cfa32e7
#|188658a789c5d876166979db4388e0ce12d2d9cffaed91819debb159f2bbd838d0c996b46b7020727b1819b6946dcaf0
#|8ff51944171f3a8dbd9553581ce9c58bcdb6862e0fed44264235d80d96ff1923d8e8faf88d6ea0eea5e11dbf4cac1a43
#|33e9d7bbfe2386396ef0780d0ada4f13d5dfc1603b6997b00e864f8359aaca4f33de7a240bb996b5756e7c3c6c0661ed
#|0ebdf1701382ecdd11e67003e95ce54485535e12d4bb51c1615015198472c2648aeb778e341ebd9c2fc47c527eb83caf
#|0521824e5d03225e07910c850ed02ee529c0455f4268b61b20c35482b71092c8352c64155c3b5d05fa4b0135aa7d0179
#|09c1e7ed52f07815eb7710b17052f5ae2f25c867346ff498dc1dea814770df91e5d0193e480fc169249c9ce7fa10f33d
#|7b56d0efd44b788e8a4e27c1a470ad549af224c2937b3398ead097af4b40ae11ca579342f7aa48b4c27028579d201f75
#|a8167682b5cda09a6d064758124e73ed0ced0e86b694d1bc83e174b02dda6551b801875701063a180f4de1aa5e28f29b
#|a5824a574dc1d2ab891da45912175cdb296dd71177e9a0f1a459c56407a0d9a349fd0265b80a4a000e5e1bae8b94dcc2
#|a288c68766a9de162a528199c5613a82edb503833729359bf5a566735ca9d91c79c7895edeaca95ee015a6196076e80b
#|6059aa1d91d79988ebe15571a268d21f473e69f4aac57a213485897021c8cbbb81b175827b0a74c30821c4c6abeda0ba
#|a67e0a67db41146a92e2553b408064978403172ccef946307cf1dad8c7b1fc3ab993d1b94aa5440f6c71f0aa42aff35c
#|8ff56ea92ff296c22f3acd6ef1f56e1055eadd04b778b85dc42531e244e7b98ae37448456087ea7a08f1a1e334878b3d
#|c377295cc2324b4d9a972450895cbcb03a85e26d0af3d6c484d62cdda3654ee4d732ba113982196af34eb6a97cf96a57
#|59d115d2c22b5811ceeffef0e6d5ccd4cd6d58798441a0ee3ba53cbb830d0a4710160a8624bf64c0ce72279b1276a70e
#|726d9820bc4df05b6ab72a1dd35b0cd4c21c574ccd9de1887a0d5b5efe228ef2177194bf88a3fc451ce52fe2287f1147
#|f98b38ca5fc451fe228ef2177194bf88a3fc451ce52fe2287f1147f98b38ca5fc451fe228ef2177194bf88a3fc451ce5
#|2fe2287f11c7347d1107fdff826f81cfc34fb9e8ebe003ed2640ff4f6113fd77b354d05ee88e0e85ff5f6308e04c85ff
#|9790b2e1818bbe59e5fd47037dfc3e1fd700c53c5828ffaf1571707c90d7922fa4677f34e56f7a38e5b5141e55f571e7
#|130419efa2038c238c0c811d8f861938ad61c9107cce23013d9a1e0aef7e54857654336ece9be1ec6b66ab86345a1678
#|8668cfe9973f4aec7c7fca738d4f93f65b69af3d4e9ce55ba4dd444c97e2dcc71e0fb2a9d780bf642b5e3c03bc66889b
#|1fe9a3dd2f78ff084f06294ca5bdf60c188130c5da0d60102f7f283f26fbace0b02b5b57f2f165a32d5b2ddf4439118f
#|b194f79fceb8936d5d81dbebf3879464a70059eb6405ed6c4b39d6536dd93b72e8e7cbaa97b59e73c8be3b859e4a39f8
#|44eef7322befcf2deb1b5b70bba50b2c3ba9404efc0bdd71a7157cbbc214f9a685e7c0972d28cf88dbf968b7f2fb7ce4
#|c149eb463e352c11f4becbe2a40d290b418f0a81b77415f6d086fbedc09c52fe57a9dcba2c07972fdf7dc2495d37a40a
#|9bc72363e63f250cb33cc6ee27ff1e78d04527dc55b8c544f0c8b7c29d27ddaa4f13b42355de16686ff5f7aad0d35528
#|bbb0f59ba4835b8c8cdb03a44f815afe51d6423843d8db9b0a0d1e24831c84531f257dbc4b6cfa10e80870dc4c2c4967
#|8f42454422ebc6a922bea552dfdf327cbe96879444692ed37649d2ecf668354b6ad52c7955838c060623329a90cbb6b5
#|5aa144965204de3eeb4213f64e83e53ad8d6e6bc16979eb0411e4d89394599685e53f55f8b5c12516cc0c7ddf96fbfa6
#|c9e9af49475eb67b3469954293cba3acc2399c529425b03ec1680fb7ba5071279eca793baa748a1d9f27afd70cea934f
#|a4e2a5f45cb83291f167659ee4747435c9e1948116527105a15e7d7cf6a006f9a08af9bf2412de7d62331f79a2d57e4d
#|75704af3359691e9f8614d5569525b9a1796055795d1f5e466e72bd195e4d1e4f5e15092423dc2070debc02172c61f54
#|23e7a1be4789521e65aac19110c3e3e849fcf8bfd93837421fa7351091af2fa2c1e7184cb921fdce6bb529110a675c74
#|9404641a93f1087ebca335c6a3b979e0f6b4ea32127d55a141de0332b53f15d0e4d0553bd3eb588ad4e01d198c3cfed5
#|809fe724d3bd75969720e6a56c3a824df4e11a3fecd088e799712b7267b74033a6f2940dfe076183c76afd31437bb50a
#|b534b461ca47c27e71a02a20352511a40567844f4d319fe22327dd51c1dd683f37f94bd913e9e938b743aa73c12be7a3
#|acd4e4abbe97754e5bc15938b79c146e6f69b59e63962cc4eaa3615f8e08e6f44204abb816e74aeed45bf5be3c64e0a4
#|d9ae5be47d65afc4e37fb1dc6b296039b8b757450413e59d6e0a64aefbf3872042ebb9d9055dadd131eda8713c3c6a1c
#|2ae994a00e27bd42819c0aa59b86afdad812e48227482bcc6cacd4bca9b0fa125de74f3c60ebf478c1aa28155bafbaca
#|8bfc41956154b735c883875269ace893f9594171fbc83847fb8bbec04ed0da07e9789bf3554f9b9b9773a39dd21f5990
#|c95195948eaa569d09633e17692718f970ab62f639a6234e646b117ef45a412f64a25f9244fb512cfdd891a4ef64e472
#|6528b2b054fa4e61fb0a08b45ae3b1887b22baebbc210d29d9ec23ce125d96f07eeea16aa8c1d356c0091cdf4038e423
#|33dbda9e03729855e9a093d7c9fbd248f29c2c8d145af116aab33c5868a30b09e03e6d4d00afda137e4c4a44a6504f5a
#|daaf49796d750ad5920e85740a75d8a147ba84eede41b6ee405ebbda622d5982fb5b6caf4f99c4f81d0c9f2fa16d5505
#|6bc9c20e762e0ef25acaff6ad6e2a93504e061319f75a9e091ee7531de28e59d8242b04b85bf91775e14083602f88efb
#|ac02352803e66db5e543552a386361342935dac76aad4a89087b808816a61474f8c8226917b876918a87358437a57056
#|91bd047d6115d7a5b447138eb90ad8e13e4b6dd5c59834052c31a53187acd10a063d9b4968c66b98ac4c6c38c6802bc8
#|16c47ae724b1993992d960f0994929109404c5c154607875a5333cb8708f8a8d7dc98d4d6766828d41cae7a489a8c361
#|b38ed9155eb810f41759beeaeb8942af4f7b6d5fda97f01acb1fe770613ae8fb665ce1c139294f1a0b89ae1756308bad
#|f04c8ef6316335295fe69c421d23c8ad8b3ed283cc4e054788f50e8c5c032055e99d6236e8d0f17318b54a40b63215f2
#|caea94dfd2b535ec91ba6a2d2182b7c647838f98422da3bf88f046092e027c2e628f542c706a1539dae7ec9066573157
#|a21d2c1cacc74ae6c21d0c99f61792e59c603a4c87f7f9613d67aff0feb14b4e735b40488191a1c3f2613568d758c178
#|07313fbf0f929a18a92ad43107c36a2b58ee19ade571b883f529ce1ab284b65b34114cc856c2231c3729099474aad923
#|25c26121a569f98f75ccfb3a88c6fd8390c72364c72dd27674700b515c5d9a31265116f8148870eff63c31ed4ff1a268
#|0795b6c35a26e71df08b201841fe650ed448b89dc0faa443d22646f35b2b64121d7ca3307d6e8446198a7142e162d679
#|a0821c8720d4097c2aed842dac2340fb1ef14a324274e75bac46bf7c2faee25540c5baa90b99c97584d3baef7a6489af
#|7a66961d1272c837e15405cb021081fa0ed0b5af5687f91ac3d195af3029d4a583b4c591638b84d5003005de5f96f697
#|e3c1399a7a4349670eefa73d229cc30e8b391aa179612a30c2356ca355a900bf0ef6c3e98f4e056ca4c59a814a435111
#|815c09576109d3a858073ccbef3b9e5e163245c0824ab0617e17a0418902c5f7dc81c419ec0817b308cca12ee5e3e0b6
#|a6823d82b22d4dac3a4dec3c4d988453e94aaf5dc4188053d87e94b3dc2617d2e88782a04d43473ae50773319800345c
#|5460e2583e940ebc0a79d65e11d442742abad414ee476b8abeefac8923a2bce3ec038657cf98e9082308b3c2f81acd15
#|6f9fc41bb64658287253e766891f7f0ec8fe1c2cac0764f7e92f746bc21936d1adb00a78191454cc2d2fee8a5792cb1d
#|edf08a719fa5bdd5ce21cccfa1b79294fafeb25a2fa5885958b4405314c43e874df9ce9e0eb1814756e13849a6bc909b
#|0a915d033aabd27e745d960a22ed32426db5ea5e5607ccbb26f256255fa9a6e9226fa8e87d1ab3acd4dfe213e94b707c
#|a8af9a54b08a5f6ce19dd45313b98678685c539541d959471e57a57db12f630bf1127a67912fa4e7e8e52f4cf1e8744e
#|2ad0f21e824ffd8846035f47245fd4719303baee6057e90ee6830b09d0b51d0696b0868cec0b638a3cb0556ba43ebf2f
#|d3fb97a04d7e4c610b78d87ddc9c527e59b8c60a8e9968df35e05094321ca126ca47f0858ec7e1882b3f9d150a95554c
#|9b42d05bc52e92389f0a2c4107119c85de44fc8296678d94f6bdc4beb857619807cc007f9340f1db51e9a1a3a4681f38
#|78d7ced58f503dfd729e8f8688eaf527adff509cb7e33dddab830d0a1d08edd2e3fb300e744c9be175e8adae98c376c4
#|2de998fea8d2518e57c509e4831b9dde27d0ff219255fd87252595fdfd43e0ef1dc991d7989da2e35d2f903a34654961
#|4efa5e05baf7ca2f3e52492d919cfb4b4110ce762467a69e413f71c07e00f591a0a3138df6fe0c50e53aea43ffc6e343
#|a9e2e9bb24463c4624c10f8490a399ac4f18f792eefb018a901f62a874d03711dae3781d0ef5e1473a8271f632cc3d64
#|d55ee4cfee657428fc887cd734ee3ce4a0236cf0af5180700de8c3c1464219c31cd6d9131ea10c340206e8ec04e9d447
#|f28f71ea591fafe58f1328e6e07bc9be70ad70700cf3a485f318c3545c47a455f5e15da8843b8184e96fdc50844e14a0
#|cd639d7a702e0a4f8147dc9993508311c80f390acc7912da11154de5d654ec5c143a847a80c38ff6d7483c66b461ecb5
#|3d0152de26484ba19ee3db040d18922cfc6f120a9cac60ba7b01c0e3ef2dce23e0da271d71a1bc6a69782fb8e40001dd
#|5e78e1450e3a8a7cf811690f3b5e07c37cd6c1f00d82f663b6d12207fd57faab498eff7348739ce0a791e8af235dc30e
#|8e19f82e63e900d954606382201f65dc7e97181eee5c63791d0e07c8be47199347a8721d8f4fda3f42a68eb0237f5323
#|5e2ec90361b11c40be8a290e86638edff96bc2d5df20b4d041dfd2c8f31ad5f87f0d3f1e00c814bec53adf8c836bc36c
#|d3c8d94882646318e6105bdd47fa54bcb8bf8fd979bb1466b947370277de0b5c092ed90742168f577bc0603b6180b61c
#|7e82823e8e57c7d8e301140afbed06017f8f942f1ac1a080c3d71e51d199031e1b41088a9ee2929cc302d11c169de0a1
#|f82984230471c90e42d31c4d509ac3244c2977229fa032285d13a6c911ea1d2df0d96f86a3ab2ebb1d6561d98b0f4891
#|4029854eb029e5bf1e04d5f6703a3b16ce65ca4426f329247139dd3fe428d0e6390133f52454ce0ff3165136503a1112
#|83a9ea7838554d10214c84a153450a4aac1ea421b89710c36582941fba76bea4c7f9acbce1aa8cae521a814275f5c97c
#|7d7df2ddc8fa64af24ed88fa64af1360ca38bc66a39a55d624725dc74b8e46b05c508a493532416266a3e3e791bdec68
#|82ea7911c2b7d80b84a02b42289aa0fda58cda445868f380c4686c9fcf2ad28564bc918dcc93a09df823ed60c51d26fb
#|e2c7dfa15040882d74756805e0408423a08694170ad52346f83638c25f9125532ccdfd0804c9a3aa2a713ec1ac64b2a2
#|d5d15ec7af31be4176fc31ab30294c01e631b43b3e70a382fdcfb2c776268af6f07540b084faf095012a547046e14eb1
#|94d1e138fb487f9f2ada40263b409f1ea413244439f51f00bf823401faf5f03647d074f5b6409317964b491fd284abe8
#|16f3a4f8d3aeba1fb54762428f169c62af13f28b79800ea7ff13902ce6a882e14fa4b8011138ab3ca4c0282a449b6304
#|7860a1b37fe928e87f971df018393e44788acc3ec518a340917979732c7c5fdb1bbe1eca7e4a0d4f8809f275ef00b80c
#|ca12e0cae24e1a7dc58397bb03aacbdd52b3cbdd35fa3b9d49bc8a3e66ec2c9483eeaafb90a316c2844a0eb210a00420
#|a97dec92b5d0511c5c79eb9f5021ec754281ba9ec56aea4187c36985e61a78ba23092ff27b594b3b346af1d2743ecb1a
#|4740a83f420e8bdba7c3c6236bdc5c5f82e32b2f0ef03847a57a00a3edb3838a7d298b9cdc569f468a829ffb2ce52aba
#|3ed9a3b9c8d0b80a59e2f64359da27bd2411aad3a701417ea387a189fb782c93108ea19090298eb08adecd9f22e30b9d
#|a8208625bf346c4813d21ba1bd4e70ed5aca76591a79ed926f5ef0ee4c6f7c1868875f00851449fdc5f7623bc4a16027
#|f0ec82d9082f19e0be9ca5bd9206e95b88a5ecad4244928547c6348fb0ba7442f5528bbfa6d82bb9186e8711f96651e4
#|c306d6a78355ee0a3ed56c0768143659de0f22f347fe25a8ffc50a1e9fc92ce3e38d29f16b543185c5ecbb5bef553190
#|713f6fce005cfe45d2999db2852570adf543575e3899df86db3559db7cdf0daeb75c8629db6bb13406d35e079fe87572
#|2e3a2bb3246f34244918b7afbca85e32e8a895c275d10ce4df9b167581d1ba3e998b60068ea0eaf99fb79cd99913f88c
#|7f5e816e69b127dddb57a2c3f6a1b7bc6f2dfe7c06b733aa0fadb76c4319264590672164df1aed21bfd64d1f230c2662
#|5c1ea4234a393bb74f0eb1af43a75b4315408f98795dc6dc23f85ac7f952ee869943aaef22c69039d9c097fc325beb29
#|68ec4bf831d7767e80a6da6b27db6b1742cfd8a9ff42b6e3f03af9cee16166c3b8fd9ff8d14187ac1574105d9b09094d
#|5222c677accfa3276f44f9d7fad0d7653b7cf13caffd1f0d283f763d5af0dfbd4e7d765dbe4177d2afa702e11cbac8de
#|5389ae5f99efb1d0750d9e533d945d567b591edde3ed9b5ff0b30517656421530973f1c6aa2040488796ef2253142a2b
#|bd96aec29d1e5b410ac34bd2e02ea4e00af7e7a711bae44a0179fc622b7b651f1ef93219c16bd78ecec8b87fd825c53d
#|cb7d411bf4aeb24a18b504af54c6ab132746a7295ea181492565d85ffeed6caa65253ed4272ca7afabc5597e7fcba5de
#|f7692fcb3ce67d4d77cbcad439f9881054f2e874f9b21c0f4d1ca15441094e65ae9f0523923f4e4e740aa1dc3387f8a3
#|72ebd1fcea53a49fedba650388091b580b8de4b7047067c10db9cc639b753997da2736d75fe65b707f17799c3c9993d1
#|e871f65c185a989e317adaf23a187e9ef63b38207c91ecbef2f22ccc8c021cb0fd0203b7b372af642fddfccb95f99bd1
#|135802b75cecc92197fb3aa6f306a1891f672e6fd04966ccbe58399e778fe8963c3e96a56217c67769f0854767d55a91
#|07e709ee3e937d817fe556377c91281db77b2a5c487f86753b56d03d08e5ff90bbf9e6c0df0f127fc7473e451eff1379
#|fefe3a32f2f7cd37e4a1c9a1d9b7e0766d7e9e12ff14b3c0b0957a2e8cfe21ff987d08fbfb30cb38a3eec9c7d0b6e0fb
#|f6ab3ca34acd73220a060aa36d2bd73b99e7113a17adcadc98c6a432bfb0efca1c9a979d446d5f98b17c2c63ffa8e4fe
#|8ebd405b8da490a1bfffc6d8dfff2e6f9f92e89c986de59e99c4b36f82711ce4ef21edb0ebb5fb6daf6d696d18acf53a
#|ff49b4dc70aea3cc05d18900c27e864933d110b1a221626c11044fb63843719bfea7b42347e02c291762bddf882e1f02
#|ab06d3e21130db18adbed29bfd2bdb6bf7abd0f0c843955ed9832a2fe7b5108653c4650464caf0dda42ff8118d3f68ec
#|0fb8cde73f2bc43a7e0b434f5c4a3bcf4b7781e7915f33d091bf5f89f26fd5421c3cf506ebe84ab2a170d8112cd9c9ad
#|c7c6335adb179bdcb9850f93f67914d8798fad5d15e102e8736b85c1ec2b7dbb807ce02c15c5e4891374fc7976e45d09
#|4b88aacc495df681c7cf8d5e5a553179722c8f8de4ff72b2eb66e54fb4b4e52fde7ca9ed57aa2fe646e1121e9c75c193
#|22dcab892a7269c4a55d5f41242cdd6e8440a12cae76488303692f2c63e453e1f149d78bbd6bab66c8d7994f7e324ab0
#|336ab2be36bb7e24184feef39ebff767f311cbb9e294cac2ab304ca4fd0e8783b6b88ad2e18f743b5aedf0c129f6ab2b
#|74105714bf254b86c3ccfc963dbec978c336866aff70f3ca0cea9d89ed61edcdcee480b7cade9bfddf04a1a5eb44a395
#|8bbd4447cc0a9620ac829640dd4db8e70a944f19dce88749e890b7f35c155efc2fbfbdcfbd149f3af7393bd77061df2d
#|19d4d4f2ca58169ffa64760c75fd7e5e7699ebfc01236cce3e39ecfd50ceed632bacbe3d9979d9b518a76badf7c6605d
#|ad3ddeda92ff45fe9513160f6b1879a5f3c4411a4988ca306657aa0b3f4e91417455cbdadad619639bddb959be2abff9
#|c55b5aec861a7b997bbffd5240ca767e6f59bd38dd8f2f0a06fb564ee632478648e8ae6a5846159d59f949dcba5d6fe1
#|8b1b55f1dd284fe9ff692ed3dab219f7edf6ac52803d92244f21ade74e807a20f6bd8430c21fef658fc725343467f326
#|2bf436cfe43e724eabab7b5562781f99bcc18d7849e2078d6519dc9fb5bb410826909385e8a4c049ac586804d3bd93b9
#|3c57ab7b27c3373d3f570b37e53033f73338987dc1f22984ebba5304e79cec094804db2136e00beef7e2520f0ac0f050
#|f444c3e444d99790ee084a52bc86145f4f6db175747c4c9500c7bfe2caabde94b49c3e2ff773f21b67a78840d22d0dba
#|bd520b46b15bfd96fd9a159d6ab614b081b483560861a9a5466e266883aaf182296c28d1f24d4e082df7d44a792dc619
#|4815b8ef26dbdf37d142caad2cb1d8030eb26a9617e4375767f9b80074c9dc54c0522c7dbe0b861db84d058f1ce89131
#|e6691012076deddddf441414612a8c36c53ad8e65f32a040890880d91b4962b1ca7179106a19cef2fe2010299dca2cb8
#|1d5ac8544293c67a84c68c1fe7a6a32c99eeb5a076a6605df22a68c6496d78383c9819bddda39f0ef14969ca76d8a327
#|bb7b415f6072292f26cb46687fb58ac7c30823d41d818bf7c7441727bb6c68785371864797f7189b9c10699d23f9cd7b
#|9c415b6157837a338bb0b1a9c8b877e35d0a5381f86f161ab5961ac7abd768bc9a91a1e3a735f1aa3979bc3ac5e35518
#|7056e591ea5ee1626e1ca394d169aa14d1e95e345d41498e488361bf0eecc40e51d87ca12347865076b3b51ac180fd74
#|80fc48221c9c5b1bf27467f21618ac068877731b101efd41421606c0839a244ee3188f1bf9cbd372dcc83db600239f26
#|4b30dce77887a27d0cc356d00fc2da852794db611bc8a7e7c9d9ea1724008e6db374aba654e3cb1e72f2d627d6edf166
#|7bc8a905ca98cf81b4423b9cc8605a4c0403c49b0652a2bfc3b8dda3335df2aacd9ef9a289bf2fcf7e92fbbbbba78deb
#|ee964967d0fba1a887e4faa4eba99c222f48b9036628b13ed15726bbd87baa4de1a4f0a4bbd6d0df0f8611bec198396d
#|45f93bcca4a2bf4bc8ce570e51e47177051c3f6805aa8c18e4da879b421718b76f756b9f1c0eab6f581549e86b7fef75
#|ab1d28088d764067cc8d6fdbc07006d246819a52862aab5e76428cd216ba7e55f0d7b15de13cfea64194e6597e4a533d
#|0e4bab60d90961c420c60e26a903f9dff8f0e3a7491933ea5e4c2b07da2e78cc99d1550505b2e031973be6a0ca3de1a6
#|7836f7f3ac80507d622dbafc62c3c2bbc7f2038e20b7836e82a486973b974ff2bcc6a9cdaa6d53ca9c23605d471c108d
#|ff298f45e6f5f6a75341a0186132c414d0634f860c8f29855bf85bab428f14f008b54f6a8a3b6cbfd4c490bfb04df8f8
#|d35d9721f93a4637da4022004e0d5fc99ce053af31a059637cc6986e393e889b7a0cb75de3e3b8bdd2aaba6bdcc5cc8c
#|c8650fc1ff8395a38fb3c7f357cec8d35293123c4d76f44752fea0fb501bdc51e01c8ab7fa93791c9997a610fa5e2b7d
#|033c974033c9bff643e3c345d7e449eba8117d181788f4c455e67064506f63c1fdd7413fabb551db5530d1a0a76efd92
#|e3e82ed13c44ff2baeb85afafe154cbd44b4f3b355910b53be3dec00702f35f55408727b16d80b7e3912ce95388f8ca7
#|430127dbba7af3649fcc1e4c25348c67bfe79adcfa31ce1f497b9a2c3c8d0278336eedbd2405ec229d7ba547ea778abf
#|19d93eec621984a3e11dddc985e2120b457c4c42774790df51985c12cd8d36fa3d4344f609d20d0a8280706181dc36a6
#|7d367e4c80f6ff3fe4fddc219e823f7bf712099b1493afe225ae4079f968ad3042fb2f9141ba357da4fd3791a9706213
#|7161ef64a0d6f8a6707044e26d171207f1428173a13fc2faf7a202ab0b788441e9158d6c6983b6515932682713e0b015
#|f88e92c9d8d714c2236deb3f38708ea5186c8c5bd5f8813ae347011a3f145bbc87265d863214ec028dc96db2b144c83a
#|832f897740e4c682f63d5f4f21969368fa78964323f2219ae188f146fd48a306adb174a1b2f13d8dc08def0a9146d60a
#|501fee7c58b352395a7e044b91b20194cf581660591a1f145995255c36f5f790f302ae578d71d57ba22b406339524d67
#|186934be7329911b4baaa30f370cda6888fd098977061dafad4f83b622f84b530813f79d605080ed69af6dbdd5c5ed39
#|95dea771641c6fd0f1fb83610696907616fabdccc0a0860113fe2398a70bdb2bbc7e7b85622107ba36609b2e043b3656
#|004cd58e9c4973090f5a04d909b54a18229f00f471e82e151ec82c0dd1bf75da0133322c71823ee5c19c6799da8bcbf2
#|2235133a18a7c23f450078ed0cbd6d904fb8c964a9e2947b0dc55a88b0dcd16a161f8d8e6c626bd193f3a847ec23be50
#|57194c61e8da638d7dc7f7886107dda4729673b263d49536d9a1b5d08938ec7482b6b942eda1d08c29fc19e1307f6e1f
#|6eed655fd9948a7258cc243e5176f99594ab4115cf14f96e327567ca43c330940a1d701321f5f77987c70d0a77a7833e
#|3e08effc19d9f7217b5644601962c7c708b8ad4eedc62d8671ebe6b1ae31d475f5a1735dba960264069ed1c3213c6333
#|a3cc7b702e826b076dbf73531ad93fb42135a5367dfaf2a04a2f9c19daa17abf897c34f4fcca9035c2b0697d2fab0b9b
#|a71d660ca4b3d309069ba5103124d9f610d9a2c711c90e4b7e74ca22cc3808e5bf7cca211f4b06f06b3082773f45e2d5
#|59128bf2cb5fa10e9eadfa183dc2f80a9b32831f7f5de56f8489bbf61facbe8599132fe23e06f4bdae9f904ee6abb3ce
#|92dd51df35b189e361b7767cc164fec4cd3de45c19f4e5d1eb721369d2cffd5e90e1afe191a5e8b4af22e8e3595d74fa
#|6d3834095125769c73eea2bfa22ce191d3619694912a36cd0d29039d26bb094115621aa6dd204969d2999cc886ed50b5
#|109bbf78f26ad7272f93cc35fa5557485b51e76219aa19a4aa493417ca999bd0902a43953c0d71bd2f26baebac08fc7d
#|38a2b661a6d22ee5681979989a93e3b78315dafa6498dabf836acef12854677d7f5f87e6d55784828ff7c8f44bd9c0d0
#|5f11f49790ed363868c4984f4a016f8d85d04996fcb99be7fd02aa91587fa75383e1881a5b84e8727408cd5157a43e02
#|61b8515f91424f6c270e485bbc64987a9fdc127f1c641fa46c3dcf19fb784c558969f6a7514d1d5a42fa1bc82e7490ee
#|5b6fc0613d23d2ccdcb09139636cb1dd483cb191421a39d775f12542c1a07cd4faa099030e922f0af04387be6ea712f6
#|834cb85ce79b06f57c3a086bede112bdb92184d0c9d06e42937c30df70b35c780b47e0863d685c720f2529b98bafb761
#|71f2629f33c4f394052e2ccc4806ab4830b482180ed1a888ea2561f65725531c25925f3d4b4941170c831c47305f49db
#|01630deab5744a11572d057bf2e0a015e6bf4a6486aff24fd7e0fb3e670c7b226e6fcb3bb403ef86b2f5c29800978fdb
#|179c3b9e0f65d5885b9e7ecadf8b962569e6b9a0a2ae4f8bee3c0c62142dfbe9c8900ddcd60e82cf10ff54b06d7a4756
#|22707b50cef2b5fda4dd00c8d637680b1b38d5e3f8cb872d056f7430d88eed3842ca66bc5d60ae96e805ca73b9d697a2
#|aff3baa8324d17f969bac50ba7eed1e82bb7e04a9dbe2e70d62aa730a94ea01a0815ab32270fb93c86d3bd685eae6898
#|658fcf6e0ef370f23c10dcf4423e1527e19004a4c144e21d7254349954a39ddd075c7bbf5521e4a0c7522e2cbdd2cb0e
#|d1559042a84f8352833f127b1d83c71fd24b2994ef9cd0157818bee56bf06723ac5418e114845bd8b025be2f152a46ad
#|8384e96cee5a3054e46d42aa427959a85dc5cad1e0b668857e7557074dfa41616a8040311438ac9730575b099647ef6e
#|b8b600b60bdbb1808d0ae36dbd01b28e7253410c98a0351940f42eeb8b909b125f7790089e75b21a28c2a40700d0c7a6
#|f0e000db6e4005ba257cb009a01563c3e683c5d8612223ec37506b9186b75ec3db7a630662bdc6d0c6fa0bdd3ada26a3
#|9734c5211760f0ebf5d0045a4c677d1cdbfd667cae8fe48d76665b3146122b078c8061366823182e555032f144433b81
#|f0f1c8c75205902633b64b15374c32972cedb98c38ed746b241f9b8c78f89d9b50e3c2be7079779c00bb3523dda5b093
#|826ba7c2f49b88cf680b543ab84ebfd1712ff6080345fbbb52f54dc5f95753118565938146cc5dd230959b27f1083599
#|db58c4d6d4776ed34b3851a5b43e61742a6de13dad25f7f4d5db1fa952b3ff7d536a36258c09b1c573a2b82a978ba5aa
#|a30a8e57d197e84496d09444ece6f6dc64cc5b39aa94ca73cd234993c16393c6560d03ce7b0eeb8b2bf60ad6a67caf94
#|6f94d3979bcc2bd844a4a22b229da797c41dfa8b28c66a6c35444cc9084ae4222914bf7c76416b0bde377aa112535e52
#|4980cfde1f5e52006ffd280198502ee098055033b78da4b3952a9cca48c664e1cba2ab345b55b049271566617b25556e
#|22032ede0e0be0739a0ccf7caa529a8d303659e905d8d8ece9d4b8f28095d31faf0612c6ab82551c3b754e11f1473735
#|1d41a9322e5b25b593d9668212300bce68c2a90de306dd7a3603daa72ccdd69fa20e6c57676039866a2d32194d471afa
#|a0f87bfffbc6df6b3ee0feaecc474aff9a26c5159ccaa3714c72b1e1ddc4c43175de64a205a51c4c2aa55e02b4ff8246
#|a495c60e0b3712ac51e7d1265311b32b40a717054b7a91d851061338f28224673cfb826ad51a024586943548ec44a37d
#|744a4d19cca5bd06250bf82581de69585b98c6a9b5ac895c3e1d9600ab329d254083879a829c1776f082aba3026aa7d8
#|043a00460624b39469461cbc84faa2c7913d5759bce9b24fa5c1ab8044f217308ba94f2a93bc1b89a8942a4bfd4ee6dd
#|2fc22b553b0a232b5466b002180927a5338c5e154bbd61250aa12cd14120ac084f45c45bf908e557d0e557d0e557d0e5
#|57d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e5
#|57d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e5
#|57d0e557d0e557d0e557d0e557d0e557d0e557d0e557d0e557d01fb857d0c300de40e44bb311f96519d67fccee6ab643
#|68741cc30842cd76f02810e19817eeb6cd29c80ce4ea2dc3e54afeffe0e4e0f288b53b11ba9774de262d861ed6a1f026
#|ebdc4b9073972ca38f70470cb9cfe5bcdfa641e20f40e01debc10ff4d0252384547345c015ed6c72fcc721c03cee6fa5
#|3f9de0a0c6195e0b7f4be826f0032b9bd837965382a3a986e1b0aef976732b42c269195f89991c413ec3a1dfbfa8f007
#|31acad3861a8142c43e7ad8adc76f405d4ba6c45deba7ff4c27c0afdcb72f4fb313cb5058d5de6aced214b3027cde4d7
#|0a70cb814fc99cf73029195ae626c73fef262706dfff610ea62f4804a2097daeb21eb20b9e9237a29d37097e2293a6b0
#|e0d04aa531c3256f138b3231e3b5db72e913a9530ee266cccf9e3f79889b41840d471b3015381c6f79c0d2d9e170f85c
#|59f4ff5006228c307b68458418691f9ffdd0fdd95b9df4accaccb6d6dc987d295af5181ebcac25739b9d2bd8f0949bca
#|2607edcdc4d8a2cd2cc2c6e4b8770b5a219b8ae817206acdeceb2a2c6a8d48f18a9bbd177fe2e2d5b02a5ecd9c1c8b88
#|57d0ad4e11938830927fcfe4042391e5f0670e725e1c5d66edc1ae3179323b397ae81a2783fbbb7090af38d9e3789b0a
#|46421ff142c148b81cae75d4d14938025d524c50dae4842c844f719a70c7d834f7264870b5af587276bb2aafc86e5cfe
#|3af388c868d03ce45c2618c69fa663f25776f4c9d8b87143366d521260b1acac4d3f9c9b997f65e5ccb1b127edaeecee
#|b7726b1c3cfeb9ac8503d4dc70c4d0050d65aa8a4e46834ee9d3d0175d5fef6f30ed2f75fdfe3b44efe8b35db8fd7f09
#|66cbe8a1b799b560d8617bede28cffb893e0ec6476722f1bbc170046868f58b3b4b3ac320f31df0ee72665a1e5543ccc
#|79c6d063fb9db709e6db0eda528db27b46df66d47a2482944e5b75177de40717b6c3ebe96c4f06f558446b155e8be15e
#|c76bbd29e4fd7e904c1fc3ff741464e9d6f9750dc1a0e5492ffbd432e561fbac79f4f19f1c6fea4d22ba53acff06e324
#|7be824d54efa9716c5df69a1bb5af2d6af7d3a974fda6f305f43d7df2524686a122732b7c3582d38e3080bcef447beee
#|0efb235d35ebe78a287d4f389b77a099cacc02d3cac57b502c4ef6bb56ee8edc5d55d95324ec63c856df758b73e29f9d
#|5c8feb6176825f2ca2fd1ee23bd41f31e798318cc9cb126504a3b3cd206b0f9285f5e1dfd6dcc47813a6265bd7d28da8
#|03365704a9792b71222cdb9d485db7d3711a3c856a4a889ccb968db5d837d2684671ee246ce32d46589483de4a29e36c
#|853bcb565b7c10e33457f8e07455d20ee6908e070c804a6f9313e26d9726f58f8028e71b8315b23d9805868111720ab4
#|809c9ced6c72144bdecaf66d739673aee014bf2299dc8f3072ed5bcefc19446ee471d8f63b5498b483f133f93b6482b0
#|7ac142c39d8fe5dbe8d66b33d7b558cf60de66d977e1473c8b05db9aff77dc6218cfaca21d2a6ddc9e58e762b45dece0
#|9957ed5de46876f653d41975997118c02ee4b3a43cec4dc091f9da0a741546e0f84eae9b7676a19059a25756503adcea
#|b8edd18e65b5d34e5be6dce89b66defa81f34a2a955b778b3566a5ce751f59d67a6e06ef82aebbf1fcdd5961d54e2975
#|2a4b419855a32fb91ce441790465b77336e0ec5be876e5351996194f6627d1c927716ead7dd1e2216be53667737a140f
#|d200b548fa39b64edb1b1484dc03fc3aa2b0f1f9713c0a773a2232c494a32b44809838882daa0802237eac78c4aa5839
#|b3cbb9b16eb7f5753473e6f818baf515d4f7053cf5b1ddd95cc50addadaa47baf6167391c7016ac489ba8215563e8d68
#|ca27eca4f6c9165a15dcc4aa020a6bedb7362f58b906a5277f8e96cf58f6d0e64ce6b39e3dd72eefb24fdc8eb37676f4
#|227bc6bac727737df32cead46ec379ce43e9cde7e4de24891e0f7e011d1a4357ac5c59713ebafca2ec4cf41bef72eabe
#|b532b76aec14f9e5fa9db65700a4ed736b6fcdb4b8ebf06cef726f21eee05bfc79b919d94b4737675fa4f433ff9eeb71
#|0093a48f8f40fbb070a5fd5bad16da87800f3bb7427b2fa6e64a3b5474cd92ae69672eb834d147dc2e6f5820d7c9f0d2
#|44b5bc8b4084b56c72c008d10ec7a76b472cdf7f77826c95b4081f747c63505ebbf0bef2cd6b04c40d6e45f28e7ec70e
#|9220bf0fc28b211505af6438ab4adb36bc175022bc92a1951b2478a225cdb96a3db45278a925bf97e821049bc1590427
#|a247e05ae075ce260b6d74590de086df0ba93ab4cd75ad8207c70bff8990c2709a755eb7fc4ef6bc95f7913ab922bd7b
#|131be4702fc1c7b3988d1daed752f847d6f9589ddf1941c12c55b1c7395b15cd3f6c9dae0b04e6cd0ffe3377545e4b61
#|6bb8b3d3f54441fbb843fb1c47a62c3cba1755081bc5f236db6913968cc8effab8062fad90912960537c9d745e67237d
#|d6457c76abab65e0535d48c74048fe9fc908e71a0ed7339b5bc786410a1676dc85902c19f84710785ebe5680d30c2773
#|4d0e2ea7f84ef6ef0422376467848a93868ed90b3dd345eeaf4f83f1d38cc808533df68bdfe6bc16c3ebaedfc1ee9099
#|ebbc413affc45a0ef4f10d14f2260a8fa4f378b6c2faaace8964ef9b613fee56d7bd41a2b1cefbf273ac37c9dab3966f
#|ab766bdd3b84f37fc079991830ee60f8237965719a6d4477b9042da40e9ebbac42a04fc75f0f3f3eeecc8c8803af13b2
#|2352cb013389258991173a6b29c1b68f2ba8d1237bef165af7c9dbe1f1bf25a2beb9dab93edb3a037d7765d7b2739c94
#|278d5917601beb6b4d7fd9269a9a791d6edb2a46179ee33dde472430abbad6d7911b7a1781da7e8e3be9dbf3b5ce8a3b
#|2db4a8cdc31fb31fd01d160e626e3f531d4210faf791ce3fb1b788980dcc2156841c367154ecabaa80315308981c5eed
#|f35a6775d5a7fa10863cfa09563aeea0d575b88301cf8e104c3c08b71809c7643920c3183e42c639feb066c93f8283c4
#|06fc7f24906fb8e400eb8fb0ce4117fd07a3f677ae1dcde703f96a3ae5b43dccb71bbd21ff6ac6c19d036cd56a377561
#|66417e4d9e5258b8c7a330c2f09f67f4ddea9a5d8c3e3de61b6c8a1a09df9ad6157817dc799ed07c2352988b6c57a08c
#|a7f2b3ab21c19bdc3ca543898f847734c98f6de913ca0427643739b529931a6cedecd774715b46de9dde1d9147bc085c
#|f19d88fc0593175afbb97bd8204c2521de16ee56662ed8f62d58a64458509116b2d5f30cadd65da14ce21c768593d1ab
#|992c4c43375f22e6b28767b99060b6e2c9f3b3e35ed8e918d5a5a111b794550a97ff050b51d2fa04d7eae6f5c9427b41
#|747df2ba94d365e57a22ca7c4ea7d950edb4505f8dcc7622aa919933523aab7e437534651132e93c16ba9b1322adb36a
#|05ed9f3f33f48ae615f418567dbaab4a503dd720d4f556a2ebb799aedf0e2b1ac3dd91c87f0ce3c385d12644fbbf73d1
#|649d3dc2a672993f394306055605525bf5e60ac3ce73647c98e1d7b62ddb85fc23f0b360b45d618238b535e4cfd9493a
#|5f77f2b8b3367ffe6952f338eb16ec6245ce10a043016e8d9117d57a899b0efe91783414020f8c11a57ebef69161e0b0
#|b2cda0f4770437a15ef026b0a5e59bc778ff772cb9444460d9d45765770f4b6f17e5927b44e2f30dd5ac0c1ced57ae2d
#|d4dbb757e5050ab9ec0fe1916de73bee852d988d559956b8dd19a9de8e0829ffcb45262903f7af5fe6f0a9bbf5f71d1c
#|7b95f9428875caa872fb65a18070b7e68e13216d9da8e9ecba4c9b7caf19b1c49b5170a3b9f2faff203e728e5bcd7194
#|e295af8768c1af46249afcb0b3b237a83f76c2dadaebb27246c05e6c1857e52b1e8f8779ebef6421d8b57b84e5ce4da1
#|b88aef7af70222a755428072f01df0ae2ccc11072529d1b76174f6a7725200b3f71003c02d26b2bf16f1ea25f3b9cc59
#|427098b4b8be7d9d4cfd1fd23f2bd515b85ea598f94f6e7e9d254d1a1cf876be1559414acd6d9bc48f0b16cc7ac30d82
#|c919376487a13709572e8f30f5dfa3495d5469b3bf5dc28bfc09f44341d1d7655a050aa36b4345c5dfa1f464ed09aceb
#|ddee03d1b7f88391fa820efb26e8eb4ee47d8aafa57538ac2c7e96196d87429e12f65974e1cff854edcacdbb734f652e
#|ed3b1dcefed4440f1268cb6c3b08f69db9c70e4a97ea71289fc7475d41c2d92dbe5fb4b49d10ea1372531815eaa2d68f
#|3990e036743b3e5ad6f9fd3038e619569462fce33cf8cc68870bad85a95dec4e44e1792980cc71b299f3dbe01fbb6b2f
#|b2e86b678c8c9c7fe3d47649da1c0e27c7e3e1f4f446d88a1654b441dee83d8e7f886b04dcfddf066b77b1beef35ae58
#|370e87af69143e3f198afcf012c7dbe781cd73c8e51bd3ee57f92366f282ec02ccd2034e4544ba6cab1a87443ed990c5
#|698bbeb7776b5709e5e8565041cdc82cbc3db319d35fd92446f574f6abbf42e95766386f80d71433b3bf3ccd18186135
#|1225d58162a05ef5588fe217968a42c1cb17499889b62e78df7a839122374aba044fcd27a0443e12497991c1892218a8
#|37804407916775e79a1f47d684251db28909cd9f4ed3325c55d85e896c389131146087c518e1f4199ef214f323056868
#|6c89cc6cbe71dc9bbea855fffe88574a3b31e1f35d8b4eb1216bfa82d234d949bd26f32692db5ca93f37925be1b0df91
#|6c6011e3615178645112deea01050873019108b147184387b111ead0e626a9a0e697fdfda3edefc5647379e4b366d1e0
#|4892dd0d474c04556f7c2ec3805664822ec02f647710a45a1f196f0b2ebcdfc392bbe4f5f647b9d49c2beddecfb24649
#|4a4d285865048eb5de08980f3a32e8a6a07094bbec559df43b921cf68689089c1fd19cab23b903c69a5cb4252cd258c2
#|2263b3948ba2684b98ffd18e2af5d3038ba60d3956c886129eeefa44c9c97c95e59b1b9e900be687dbf991b13482ecfc
#|c863ced7844a21602692a1a14196c43e3b4ae40e26771028967b00d07f2bdbe078700f12a1072906b73bc1428148c114
#|0a6660136b3781e5f7b1f63ed6876bef23f8f79117f2f07f528649bb81b4cd60bcb716f5a6833e9ddd6aa918b6140cd3
#|bf6fd296d287d02c8d60d8cefed34718ff44adb8e41369bfc339ef710a91bf0e5987a9a30965a2db9a535bec6ae9ec70
#|62f881ff14b3d8f53b9d8ed79fb92edf63760ae5b83c48477a6bc559d8c7fadd4eccc3fb6f1427b0ea64269d0e9974b4
#|31eb2c999a71fabc3c6e476b1704669cf6cd78c4418fba0e37e3a436cc6d2f6f5fa13360d93b12d961c146186dc994c2
#|ddae6f78775b8a5db6d4aa97df56abb03a0cd4e432b97fef8963f8b6b4275bd9d8f8886c66585fb28d75659ee036b689
#|a83b36ee5153c19823c6518bee68cd582547ad66e3783544e2558f3e5eed285dbc323112c31855dae8c443136e0f3a25
#|0e4a8315da88b49ded789fe5d9497ef336ffbf9b1d3f5d86204dfea1f83c944b7f7b135972539f68571593934232a566
#|a6261886fb1cef4b03f8e33d2a9c9b6ad1a65a8f1aee7c19184674e8338c90f1565121d281b0dd11b7836be99408e420
#|9f497b5aa0237fe6faa4a8d004fc8a57f2d1ccd391a174a8bf2b8c396a55dee9a0b5cb36d32db654a1de3eff8307d8cd
#|bd4f0455b5e1911ecbff440a051c163026eee0b6c70a15451b402da42c8460d2b97959d6fb5e82aa36583b1d6a1b854b
#|aa32751cdfa4d05256657416e208b0214dc21df977573a72c95a8fb7daf32c79bb6629ac510ab873fb4284fe4bd6c9ec
#|1b0eef3ed657b5261de22180b4d7e66f39f43c42e37d0b940ceb0eab1e24233831f512b82b3b863585079bd3c1bf8463
#|346b7db6ee3c82dfe7e55f0faad0187aa187fca3cd560674962ada8fc97d28377e196ed1ff9d69ecf307737df36807e3
#|e329cf669c0445820e4dc6c95ddfc23ffe07aba64f67339c88108ab93defd2f0804fe7fdb7b2e5e1dc438efc307a849a
#|bd5031d28ecf091ac2ed834e36825b7f6ba9aac76d57e6323ad2e3faadf005233dd0d481967b12e6d6663dc2f772366e
#|0faa12ee88131051ee82ad65873055ebfb9d6ce4075907338fed3c9fbea5d9a0241006296f32e60829207b6bc559d8a7
#|72c34e81e5dcacaf4f94f7237899123005348ad3582b5ec168e71ed236abf6a214f02c5efb090058a4434498b88fa5bd
#|387239973626d24cce8b3be8630f40831904adfab0b51257e422e0b5b5a14a0c966454bcb45deac417d5261597f972b9
#|8e12ae7893e8733da8905b43f4e54ee04a79a78bad2a7b12de79b73bea7a32e2aa4b85309e6ee929b86e942e1db19759
#|ddd987238f462b2b38453fb3ba9db912c477be67fb32c4097491f5ba135fc0e34bdc76d5db2779903323ccc2fef26f3b
#|d8a9efb1fdb2815e15710baf8a187f59ed82bb41e2e0b3f492f8bcf2d5442dca77647b54974ae19228284b78e4d7c35e
#|5207dec9106eab55688a0af921a78ade5529703fc2c16426fa7b416bbb94e66d79267ab72b0af33339f7bef0c850adc2
#|b0a939adaaf3c2ddb0a3f0682fac356ce95159be6e049f77c6a539e19d4c4fb88f673b89c49e27662c7810def4a0c44c
#|636de8b187be50aacbd3414ce73819693c2770436bd64278bfc3ed73e4b58073e924bcf115e689f451f04499d46de998
#|d75378f636523d363bc95e6a8d0001caef25f094578baaa2c75622c36662e1f8313bf3162a0d6c03e7d5a126e4c3c536
#|ea461ee07e3b0ac6291c2340fbddd2ac928800f46f6dd11496841958025a1306f0ee3f20dfba7f3100fa7835996d2208
#|b8d36e7b64db011a659b77301c2640f75d42fa78f07ed79fbd8dc06114e0c385b8fd21816ed52a5944fba503ee67fd0d
#|e44fd84d4c2c1ef3ac7f358176b6e418e90ba0d3a0927e84ba9710e82fc82a20da61406d891e414904dbcf83b68fcc61
#|11987ac455cfead8837b6d2040fb4a2d3725847ec9aa0593ee34f008cf209dc0a44563b67d63962d79096b2950535902
#|c639da7630cea1c9f2dac50404f3c698774b36bc9f7cc462aecac0faf57160499c1d2e31304281a02cffe630416878ba
#|b532fd66d276325804c6af554dc93aedd6181bd4053715a534226cec07e06832fc248c702cacee2520dc3d8b3c27ead6
#|c73a28c6fdc06df7ab8ed64ed060bb242e5e71078988571b246df228ad8426404a97772085c3e1e59c93fd91d1a95315
#|9d3a5914fa9a149d16691cff9874d8fda50b4ad80cfedc46df2540834693941f7972a4083f20abfe8ab50fbb5e4b1f21
#|fc8e0cf2df01c4a4f046d722bf4ff76d22d0ce429910d6ae053c7c570a6b17036e9b18ff42120f22a41d3a8e40aa4913
#|45056ab3091dca3f3e35659ee270e69bc26bf9f2ab89d6bca86b072674358915bc0811b6fb01f2b7c0f03243e3b2c580
#|f9fc2b493bb4cfc5b50498f1b1304b7295729855294bf4fe3edb0ee11f670ea244be58322a2ee46e145299c0d531a9d0
#|dacff8dc4ee82f515565c718db908707dd400887c9a34c47a8ebe87168673f207e9851382ced4bb529fbfbd5604af0f7
#|ab4148d94ee0181026dfee70a484f12086075dff98700af69542932b52588e7278944cfd98001df9812af573c541b282
#|d6baa5ccb244da9d6b4da899e908dc11637ec3f5889c0b34e20564d71ba76c0bfae2f5f90f4974c2ed51028b497f3161
#|89029de2bb43c9c8dc722dc80a820b6f2372f89d542951bf88ae9494a535af0af687af0c9408b5ab7eb011866fb10477
#|98e1c0a2eb184b37fb1902859719fdb96023de99cbda6fa1c0c8bf159e85d51d657b3f2bb9f79bd5db0233423684cb37
#|b02dfa59cd4c6b0c783fbad40eea8ded04e718bb4fd12557b370daadca3e4dcc859504831dede0e042a9a95b0b81e2e0
#|6aed6f58e2f81e8ba274fcc7646a09f2333837a4ee309d1f68ea25eec877131e78e0fdae861f08f48ced61e35c12b63d
#|43eb85cb8f49cb636f791157bcfdc08f0e6b84a0cc2c4a636bd2db98704ce5f54477ed359f150ebb048c0bc9e55a20d2
#|26890d1e0d36b05939a6d1dd3784ebea25e050ca73e118187d9d5f52d045fe59a4d5f292c88b3c54b432f527aa96a1c6
#|63f5d52c1daa198c3fea2aa6f0c2735d91d4e17094bedf0d653a2186475c790af6a3c3e17c74386c3f50bc30cf1ed6df
#|a023eeadd14c76820b14c5dc4f6e52b8d31c2ed5f82a78ed92fbedb68fc9afed0260b77a90d0ff16f25b5e21d0cae15a
#|e41be7f755fbeafa77821b9f60a5e7bac9ee74fd206972c9d38a08fa786cbadcc088d04ae630abcd7425252f666e8b54
#|74bfc68f748f187fbb1d8241176d77c54108fdd504873e6a30a3894450d811b7f698ab5e7e965320df784949096b9f26
#|5bf3d9a75dafdd518a83e3710edb493b41da36f435dae9ad0ae14cf0ed2498e01b31527cbc30914623df930459ab1482
#|36e2063a8aa036a1e1f39884a0a4831174cb238480a547c91e93148757d185b4c3e5afd097b05c608fa8e918b264f947
#|5bb5a149ef883466734b36316368c3ce0d3313d9b0ce808bb1c392186184e5146c78c7f4bc519383a44c8c8d4a556b66
#|7a1bdb52eb1b09b704def7025db53fcb83ded3c8d245adc76ef03b79e70b21dec812aee8b35ce3ae2a5e01264754068f
#|cd4967f0107e8af323111116f53dc04e94c81c13e28c304dd17d05157bc20414562ccb619cecc76609bcd1e50f322339
#|06289c0d9f4b79283c35c0ed044c4db8be91f880ac63ae6f1e0f423b419622281175283939abb196b366f951488e7409
#|fd32f0ed55e8b8eb017e3c521b7c9df8966a1f4186e336333f4007c3dbb622acedd08735dac7da74f6ac5d53ed3fde0b
#|6cde3c420a7ecd83c6599523533a6ff3b2a122a0f3340b0b5c624f870f423b23e14a63c60ad75afbd076b2c407b2b00b
#|fd2555f708d33b972d94d8f6b0dc9e0e4bc02788aca725c9e8fc3d5bbb90763ed31715e18f8523fc34d527d8c70709f2
#|8ea2f3c2315be1ef8635899c14ce26ac4606257f877548c98a10a902d9e6766d7715399daaf8aedaecde2a319befadf0
#|da61c930f00844e64bac2b5b6867847ce53efd5efabdb5dec8715a2a30e60fda3e358f60155a997b24955ae0ed58ad30
#|b3e3a4c501ff58caa34c830c3d54bf9be58906d399609193b2841f4fe1b6ca1f3cce76f481200f13e4e0d42478a2da6b
#|5e448fb4a16fe49d8fbf589bc1385de8f7f820c2da36fb7c4156339757506af4111e0406670a6b376f9eb01595d2a0ae
#|520280c53bc87086d9e0295bacb830c2646af376c119c30e3b11de88e3dc432954fb9968224c6450e5ec9401ef4b38c9
#|a05b7df13d127bbe002bc2c264d63e581d95daa8541fc86d0ec24b85186ae49ac4dfd79ef65253c81adb8d4bcd7ba42d
#|12dd71b4a52651935c6aae0121259dfda520e753b6efb0494b4d7371615fdec004758fe6a4a7222520ac5ab922af9b3a
#|4842d008d9948ef456fb75d430a9dc70ff20a1ac8c51c7c8c263ac62bc0758cbe6aeb7a26de6980d8cc18eb95c98cf86
#|2c41ca6bc39a4b47556e9b501e735f7b1024174504b683cad904fcf4cacaf8cc5d1570f9f8e316bc91995fc7d05db3a9
#|cd6ccb54e0c7ef876733a3378c30c7f18165db7e00db5d7f6b08db530a6604c6601d2e5f5e12e84bba249e5215123424
#|e28ebdba810f66ed2ff162c04f6d2e1abb20c3f3518848d867672c5b064774f50f66090b79e636875e1fa80c29c8af4a
#|700de0c76a376442ca3cab13af2055136797d98635d220bb6d1d2fe89d0cf6fa1fb9f9efbba221d9b557d2f434cc36ba
#|1357c8ce174ef48dc3b099ffa185d76e6edbec5b48b86e8cd897972e3c21caf50666e62cbfb7ba5ad16532ff2e644c68
#|368344590f868b499a2ee9b966acb6f0d433d5d9c7ae0f11892e66e8f12780d94026e3730799eacb5fbe1de0cfb342d0
#|8ec41125403479091fb938398568062a0914bc3c02bf9883b7a342a0180917bfa430e4684c439a45f256f02c7e84c6b3
#|42835f69a6e57971cb95681797daa4e52d68e7c22412beb050338ef071819f8b93e8fa62d672a0b3b4cf3b496db58486
#|67b869a57e56696cb2a529e9cb3616c11b373061eb08b5d627895a957a97292c8643a82160885c193e5d017c2a793364
#|3b82be4e0574bc1ef96d4d7884f76b920425a58d458825d61d4a95d44a9b718a899085512b80938293119d2d6d1aa29d
#|0e49651d1a552e42c54aac98251d48dd8fb0d269aa498aa9469447800c1753842c32f3f769828ee4c81d45d3797700a6
#|bffe5210293e40994721434bbe28c92ed3547297b6de5e54ba0494f4bef3912a35a3835b01d61b3b9828abd690561757
#|6b0aaaa36a0c8490a8623197610459bea4036913e2ea388f9325d081144b3a5081e7faa047159dc60b9046c4127e3b58
#|61b02af63a56aaea34c28f0abb8fe8a4aa23256859a9e262b4f99e14e1951282c003ac1c840b2015423f8a9786ae20ac
#|04e7aa29fa36a1bb03461f9f56477cf7abc2d06d30a2048a7635680b8322191090af365bde5ddcbe10ae567d3587122e
#|b68c36e26aead6f3d6ae79ec4e7296ee84985715241f2514b96361b3dd2a51ebf0cdb7e80eb7ddecdfe80af688ab0108
#|8f18ae91464ab251b7c1468666d05e044bd30addefddd6574ff3594cb4334d51eb7d15afba4b11a3a6353a4d5350ead6
#|9f2e297b89ecc424a9091622d86abbde30ae8e3bb2a1d95fa58a9957abe25b6186d15d74326a9f863424705ef6f78f82
#|bfcfb3a24edace2ccdd0c1db0bcd1a2610ed92dd1f70b858f58775fec774fe38cf4aec6b3a04133d461349ca806e5639
#|6e3ec843109c95fbede1b0d96d1c7f0cb34f6c4dab741359d4b1c1b05d130d74bcb54b83d4aee49703b141a65d43bf5d
#|7f4d2e20fabd0b59b52471b55b9f4ca735cb94b0b4e8361342b741ceed9e869703efff8b55a2f718ef2ba06caf970ef2
#|890f821f4573d25e7431fc5e15e1d3e189d11959481f3c25b54f83004d78966f1ff077366bacd02f1bd24fa0ed35fe69
#|4efa6d2a03085d67a34da483e157acb3480f030c38a966d20e223441c0900143fe756b07910ff56c614db8836180cc0e
#|8291bd9a1d7d5204b040ead9a0b0ef3e36f87278f63312662fd9771fa02c2f1904a2a34bea2d9f6161772eed41d0a901
#|471b944e5d63f92d9c82f02b823601665f223f312cc000d32c1f895090a0d3d89f855d14fe75e34103a34d64de8b9831
#|47f0c0799e600b0bf6080cbd642d3ec86f481f7ee770677849a7defb0698d871fbb5f023ef53fa78f9af08914e14743a
#|498702d6e980ed630e236faf9fdbde495f26fd09d07278d1f6b6f80dd9e84eb063a7c49bccb6c03304ccc05f12aba380
#|19808fbf2108839ac30e00890d30910e80c7dfe8d544917f1596bfa0387950c6ec0c8f774a0a1d90faf25960e48c0d9b
#|0234332be5f8d1510b861718529a41bc6a06c8109a59bc6a66f019d0a7e32f017c937835c19027c0c281f0bef4682fb3
#|ceaf5887cfbe0424c061402f46e8fb1385fe683594f3a21205a501831d23d21c0721c1e9b29b9f956cc55e30a9c566b4
#|8d0cf9d7522e8b48649d71f92b2279d54b99eb370699abd756a7ad886cb5482a300c554ce92829738ddf99300d71a553
#|a07aef2727a547f6fc9d30d94fc6a9ae0735b0491ae9b5428f1b99bff347e59240ade1e503aa4d3926ec0c8043c9da8f
#|a8495e926a9241e48b25b6e4e308f22cb4104e936e275756948e92c8d754fbca894c161d0f5c7bc34e04cbc55f0b5e1c
#|595bfe9ac5e741953ff2c109100d06a5b0d30fce422dad9fb9e44bcc25b9e171c5411c2ac397806c27d8a3329c0e0217
#|1824919fa2f587c5458b8441967d1649a96791448d1742f4bc83aaa8ce37e28ffbe2ea76e8447c6d7338a5426a98ce30
#|e9ec6344f631b1f41213a24426d8e08bb6e87dfb34a16382f1f96b022f03a03a7a19f0f319a5abaaf26333c36f96ca95
#|e6304e3309171b09f22666aecdc05c9bc3a6db6bf97d1885e8f17975b1511fb2a830f7a98489db4f59de5a8ab391b5fb
#|985f50a038fcf1e771a29e009aa5529a02a2fe0d10f87a2be4ad82b45f926abf7a206438f812f9be6e684e5361090bd5
#|1a6db97807997885f05b0fc297300e6110a9e3bc1cea296fcafc1e951a5455e2a08a884c7942aaabeba52a57e89bc4ab
#|e88ca6bb62475fbd5f06115e96035c0eafea7209f4b5f0c884709b90f4c5cf22734883f9040a0e2ed7931380a588d4fc
#|321267f9082c54680d2fac7a395cd7bd44beac58a0bfd70aee86bf6162e45a7b09c8b61728f125a4a806616687f042b8
#|4a9cd0bcf778094c0d84d1f6865f8f7c5f7a5b026d554efa3cf54767433a3518f9aa04d69cca42541ee417d5df308409
#|a944a7f813712f6d4cae450517c302c1bdaafa616f246ff2b56b505509ec65b177025417268792df3209a28b9086a128
#|e092ef277fa925bf97902fa172f4868fd456470ca007a11d38ec58c123ed6cb5bdf68c01856b5def3b553085fbd823a7
#|b00ba19dd3cc005d5ed85abe2fe6ff61fb90e15ac8b0c98e490f7836f9127364ac1d8e7c1f5016869cfd3ddebf2f92e6
#|4ec02a467bd9f23a14e8f8efeca0df437681bff6bb8bd0e921bcd1913b5d5f89b8c5b025e5b55fb4fc47cac6b5c4c630
#|bc441eff8d3d72f684f3729edf418af1e748e7f1cc8c1ed572e1986708e0410c67c048c93d822ec4ab7e66efe6ab7691
#|c3ea9664520f501161b48159c8e9b77c9e6dff278963398c67cf45552d0d740bfc68b7cea352c5f83232471b415164f9
#|49f37f9d812775e68d9b889152fb3fc8b33ddcfe6a566078aef3285f2e00a67f8674fe963d0e547942c3702721bea526
#|e86fb2bc3eb7ba3ef4e82faafc3e1ddf69a3e5e3157f047e84c7b1580632b95fcc0a8e30c236a57d280ddc77c67e49fb
#|7f2483d4c6fe887c9c9d49e25e74e02a206a71f77f3fc42b68a81755d8305229f9348951258f4e3034c1a3250a4a356b
#|ad1e8d4e951109229c45beb37098759785997ca635834f617ddaa207c7fdad6e8c5d41bd9c5169bcad62dc448314f9cb
#|92ba631374843ddc174e5ef78523e47dc035265fc928a951abd0a5adb32a7bb07ed9e2eb0518432ef7ddcf55a11d555e
#|ff3fa464f48e4aef67d8c82ea6f167f2bb23d2106df95a5d1a3a2b899d1a27eea013dd5c086723c4ce6a21934208131f
#|66f8e8b24ae85351feeea271eba208fabb18f29de447bae96036bb8f232ccc8d72524a7f87dbe1c3ce46df86bc758da7
#|9fb167e04ecbe8e864aa8bee7826cc89db7223a6f0b6c6df87096f33f2f77b5b900c459354eda5f6d8a1cd82615f92db
#|4d1128e656d69f65cdc3a7db5a812b90c9dd275a778fb6b6bd68cb326959500bfdfd77b642686735b13d22564ffec0d7
#|9d79a0dea5c784b522ac279fcc4e2a716080ca7f26a38cd2d019f1d67dee85823f5277a0230355be9adc8f557135e1f4
#|fd907388578c34772babc4e768a078dc117cd0b00e34cc836722d39fc015acd2a148b3b7a494e27ac7a0f016f2dab496
#|dcbad4f63c63a6c87afbac710971969c62c10d967cdf1909274d99e07d407118e7ad7117e60b2aeab34cef49ab084c6d
#|8746dab2a8e1b9a24b88338007452a71e3c51bf25327ead62c98c14e364bcdf21d609667c1da689383f6f692a5b037a5
#|10843cfb0e33b6118db1ed64a7d6094117afd0aa2747c2c7fc5fae7701118ea9bc7af02b8097022c7f0b0c3764c6ef05
#|51eb3e6009f7014b80d6bb0b6c741ff26f52ff46328b8fe678edbfd5069b62b8d5aea09d6de8ab50a13f4bd9bbd87d2a
#|882ae05c674054c9d7b4d14d1f99cc5f9f19f5ee2936429f4ed37b100dc589a20abf558594e57abab84f8e2a6ed8da89
#|d39d71d4a6285c3ccf801bd619564ed3d9fc036d3f25eafb29f3e85d28f06e346f1dd6d73bec50ff9cf2d447fbaf5b9e
#|01fc94dc43f111568c5af8f16522c377d87218287e4aaaac770071ac292cde9f2245e2fb9d1d0aa7f8914fc1388399f7
#|8ef0ca6e1e67b8c93dcb6ebb7786a31395002442e3b3fdcaa83c78eee3ea9886f5be93dea981547b981f514e28d4395d
#|ef90c7775879b9c30a3c974a52f665c17eb692fe4e26f97f25e3bf4b7938ff4a46ee659854029e815579fd532c8c70ef
#|7b87dd17f0c8f34c4a0d930d544a62be4b0535de20611bcf9e223894086e5f62062c87232ac347f2ad724c8e88c37ce1
#|056e4b0f086bbe3dd8a142fd1d004259428954f77944e82a5e363f47f0697bd978dedb6b96f53c6072679849bfe3064e
#|b4d50dbda6380380e32fb1d1129780ed43a71df4430070a65c71b6bbda1b3ce8fad4265887c2942d7548bb9f01ee9f5b
#|830e903e5fcba7f6e7bd76317be4cb9790df53a09dc58ca5a5a0857080775c6ff600c159ca982fe6e013710b9f259dfd
#|e1559db604e48bbe69bffa16a7d30e1e71a7b2a610de04e4a65402641de510a61b9c6b7f044d30b558456d311899a29d
#|5478c48db43d5b340c0ee7d6040b31879de15d7496ac1c9c22c6493b4b246dd2fea3d5c1a1708b013b45f536bb7ae572
#|ba10ddf0c00cbb6e2aefd39161ecb21cef1f04700fb6db2ab434e5f59b53a1290e8d35de915b6bab937adfe2ea90cf7e
#|65732e5bfb00ed3f9eabc5edb36cc941d2f6b8285f79827e8b7e6715ea4cf9dfa83fc2be6f1fddf595ea5539da7f223b
#|5350ca941b150720b74a9e7db42a6224e471565f150f1a1cadfa061712594ca69efc98f7cb23deb9faac9dc4f0a6183c
#|4b3b79ef37d49e23fd4bb27d18b331153070633ecd1988e0cda7e9fdc2d1be297e16d561156b819941e409d6a7e399d5
#|a3fb097e6d45df01327b80013ea0d5b2ee403e18e1f0df586782a992c24f49983dc8c2ec7ea271da39ce3a8bc18f3d79
#|9d3cf84d8a5af1d7a08e038351c6f06755317c3f40880df878b6a90ae53e96da0f6435c518fe29e9ffd4f6cf4567ff06
#|9e97b1673db38c12ccd53e22f0b698708e4d623f03debffe127b6d7e1d1de1ac2a0f35455a0ec7594760783f3be69486
#|887210c3f759074e09fdc52c45c6e64721394e68f029dceb066b71ac836b29fcf221bf732f49bb136cdcbaca5e5a1d90
#|15b8a2391a26688ee0a76f96c40fb01dafa88e4af742ae17e01e558216e8cca9f228fc3740874ee52edbed7192f7c67b
#|0026dffa607877caf01b3670462c8d6f584265e261aa0a958364c9bdbc05a2e6c4319c57439654fbe3c5572913e11225
#|bf6d77d2fa64a749c991bc3e8198b0ded85f504d52da6a440482f00f76e98b10a102e9ae0e948ea13ee5150cc14fe1d8
#|a875e6f209f673485477fb25dded777dabfb7895d63b04c59d8f2ea298fb19be502b424bd3d593ca6292e3345505834d
#|4029cfb1ceb34c5f3d617de153084778ce46b0b0a1c9f45996f27ad8da675d71e1b36415adb8f64b77017a765a76f23a
#|502ef5797fc40dfc0b2b62025e07dcc0bf26044fa47de68feee6af4057adaf51dc290e39273bc30eebf55361ca29d077
#|151c62384ed7a60802ae36d37d34e9d347fa7bb594e15384c33aeb84ff5b4b15def2eccc73043604fa7470fc16e78905
#|16fd29b1536e6876a23a64ba5c6eb83d9ae4ca736e8d3a244e19d827cf1a211c36d258a5bae300739d35da2244156f89
#|ab65a031a5bee0f023c0ab8d6148a1232384a6109c3bc32282d7199d60f7cb11d8d5649cf0f2c56131d271a5b2a6f457
#|3cbc0a032d0269a7f8b8ca832abdd3f15679ff55c72bcdb5579b65e2f28b7cd50d5d88d892e391f9456709cab4e2f1a9
#|d23e8f7b3d0cbf071e3c150a8c5ef11f17e1e9da1e1bc17b1c84a61a3fb43ef1315fcbfb091b2dad3394f257d2a75700
#|1aba7b54d1dbcf2cccecf783839be84b767cae2f7afdfca9fc5ec2469fb69c4e89acee6dc962927d8ebba24575323781
#|9a72d36f0971e69073d71439cbb3f4f29bf722f973accf59a22a9bd29740ba417a7d765b574cb1d9299256709fd2a7c6
#|99bdb2058fc39bb5e0d1d9b10742af6b5cb5d1d25b4ff43b1939884db1cc1e2cb715e185c79c25d260c85fe0a5b5da4b
#|8250e3c7d9aac5d58a7750ca1178a1e317c34ef2db8bbe286cad342692bc9e2af8a5165c25748e8757c1b0d9c9ae09f8
#|9197a9b39d78a8b1c48e0ec1eb83f1070aa2502403ba59f3b53545ef1bbd50b1a3d94635e65b986feda07582062deda6
#|ca7d6378361085f26b3d049029d48063c6f2a0a369a2d0087dc5f685b50f14a1f15863e64b44b0a48e0a2111877cf001
#|b3e33c60608727d9f80304703f689da0e583051861b4615c626e785662938e8a121ab15c12e79586c69fd4ce137941b4
#|29be9bf12a7ac76865451f7c3aa2d3f4052593e8245b5dd2ada373aea971c6faa9ccb665640f26c9cbc4710a4e5b11c6
#|60a8f7694a4335c9fdbd2649ea49e4ef3506febe42486d7159ec43e3ef35a5f3f78823278ad586815af04ad829a09e8c
#|d61a15631d97a724e13a4bada63aa5d3e9d72a7833937c9d65e4173549a41a2bd2e20bef1823771297dcb3ad69afb767
#|5bfaea575ff4ea52468da17d262f356b8a2e356b8c4bcd9a589186634e106cc3a5668d32b3149aa90d4f5a1339b54e25
#|8415567c91206416196d9d2c0dc7a36cee80d1d1359125c842a831b7b1d84ba21559364bf4a737aa94e2223f1db7f812
#|7a6e4c908cf020cb3475c6327c01819a426176116b0bae93651c65568aeed3f6022b680b28c22f002317146145b34b25
#|37ab20c3b64a719bb0e2ab0ee5146fff7f8c39e830
# END MEMBER
# BEGIN MEMBER  peel_audit/audit_clifford.py
#|"""Direct CNOT tableau replay on the complete two-sheet census and dual-cone path counts."""
#|from collections import Counter,deque
#|import json
#|from pathlib import Path
#|
#|
#|def bits(w):
#|    while w:
#|        a=w&-w;yield a.bit_length()-1;w^=a
#|
#|
#|def echelon(rows):
#|    p={}
#|    for w in rows:
#|        while w:
#|            i=w.bit_length()-1
#|            if i in p:w^=p[i]
#|            else:p[i]=w;break
#|    return p
#|
#|
#|def normalized_binary_lifts(base):
#|    # Build a breadth-first gauge tree rather than using the pivot-order tree.
#|    adjacency=[[] for _ in range(96)]
#|    all_rows=base[0]+base[1]
#|    for i,R in enumerate(all_rows):
#|        for q in R:
#|            adjacency[q].append(48+i);adjacency[48+i].append(q)
#|    parent={0:None};queue=deque([0]);tree=set()
#|    while queue:
#|        u=queue.popleft()
#|        for v in adjacency[u]:
#|            if v not in parent:
#|                parent[v]=u;queue.append(v);tree.add((min(u,v),max(u,v)))
#|    assert len(parent)==96
#|    e={};m=0
#|    for i,R in enumerate(all_rows):
#|        for q in R:
#|            if (q,48+i) in tree:e[i,q]=0
#|            else:e[i,q]=1<<m;m+=1
#|    equations=[]
#|    for i,R in enumerate(base[0]):
#|        for j,S in enumerate(base[1]):
#|            common=set(R)&set(S)
#|            assert len(common)%2==0
#|            w=0
#|            for q in common:w^=e[i,q]^e[24+j,q]
#|            equations.append(w)
#|    p=echelon(equations);g=[]
#|    for i in range(m):
#|        if i in p:continue
#|        v=1<<i
#|        for j in sorted(p):
#|            if (p[j]&v).bit_count()%2:v|=1<<j
#|        g.append(v)
#|    assert len(g)==9
#|    for mask in range(1<<len(g)):
#|        twist=0
#|        for j in bits(mask):twist^=g[j]
#|        rows=[[],[]]
#|        for s,block in enumerate(base):
#|            for i,R in enumerate(block):
#|                phase=[(twist&e[s*24+i,q]).bit_count()%2 for q in R]
#|                for b in range(2):
#|                    rows[s].append([2*q+(pp^b) for q,pp in zip(R,phase)])
#|        yield rows
#|
#|
#|def upper_cones(base,record):
#|    remaining=set(range(48));schedule=[]
#|    active=[set(v) for v in record['primary']]
#|    for s,i,q in record['pivots']:
#|        support=set(base[s][i])&remaining
#|        assert q in support
#|        assert all(q not in base[s][j] for j in active[s] if j!=i)
#|        active[s].remove(i);remaining.remove(q)
#|        schedule.append((s,q,support-{q}))
#|    assert not any(active)
#|    assert sorted(remaining)==record['remaining_types']
#|    pull=[]
#|    for axis in (0,1):
#|        table={}
#|        for t in remaining:
#|            counts=[0]*48;counts[t]=1
#|            for s,q,others in reversed(schedule):
#|                assert counts[q]==0
#|                if s!=axis:counts[q]+=sum(counts[j] for j in others)
#|            table[t]=counts
#|        pull.append(table)
#|    # Coefficients of an output X check are its physical pairings against
#|    # each pulled-back single Z axis, and vice versa. Per path the edge
#|    # permutation is a bijection, so its count suffices for any sheet number.
#|    upper={}
#|    for s,block in enumerate(base):
#|        for i,R in enumerate(block):
#|            if i in record['primary'][s]:continue
#|            upper[('X','Z')[s]+str(i)]=sum(pull[1-s][t][q] for t in remaining for q in R)
#|    spread={('X','Z')[s]:[sum(tab[t]) for t in sorted(remaining)] for s,tab in enumerate(pull)}
#|    return upper,spread
#|
#|
#|def physical(rows,coeff,m):
#|    n=48*m;Nrows=24*m
#|    cols=[[0]*n for _ in range(2)]
#|    for s,block in enumerate(rows):
#|        for i,R in enumerate(block):
#|            for q in R:cols[s][q]|=1<<i
#|    # Direct full-matrix commutation, including all non-primary checks.
#|    for R in rows[0]:
#|        h=0
#|        for q in R:h^=cols[1][q]
#|        assert not h
#|    rank_original=sum(len(echelon(B)) for B in cols)
#|    extras=[set(range(24))-set(v) for v in coeff['primary']]
#|    groups=[]
#|    for s,typ,pv in coeff['pivots']:
#|        cur=[];sites=set()
#|        for r in range(m*typ,m*(typ+1)):
#|            live=[q for q in range(n) if (cols[s][q]>>r)&1]
#|            anchors=[q for q in live if q//m==pv]
#|            assert len(anchors)==1
#|            assert not sites.intersection(live)
#|            sites.update(live)
#|            q=anchors[0]
#|            for v in live:
#|                if v!=q:
#|                    control,target=(q,v) if s==0 else (v,q)
#|                    cur.append((control,target))
#|        for a,b in cur:
#|            cols[0][b]^=cols[0][a]
#|            cols[1][a]^=cols[1][b]
#|        for r in range(m*typ,m*(typ+1)):
#|            out=[q for q in range(n) if (cols[s][q]>>r)&1]
#|            assert len(out)==1 and out[0]//m==pv
#|        groups.append(cur)
#|    left=[q for q in range(n) if q//m in coeff['remaining_types']]
#|    rank_virtual=sum(len(echelon([B[q] for q in left])) for B in cols)
#|    assert rank_original==40*m+rank_virtual
#|    # Check all decoded primary rows remain exactly the prescribed singles.
#|    for s,typ,pv in coeff['pivots']:
#|        for r in range(m*typ,m*(typ+1)):
#|            hit=[q for q in range(n) if (cols[s][q]>>r)&1]
#|            assert len(hit)==1 and hit[0]//m==pv and cols[1-s][hit[0]]==0
#|    actual={}
#|    for s,block in enumerate(cols):
#|        for i in extras[s]:
#|            weights=[sum((block[q]>>j)&1 for q in left) for j in range(m*i,m*(i+1))]
#|            actual[('X','Z')[s]+str(i)]=max(weights)
#|    # Directly propagate all virtual single-site axes backwards through CNOTs.
#|    # Columns store which virtual axes hit each physical site.
#|    pull=[[0 for _ in range(n)] for s in (0,1)]
#|    for t,q in enumerate(left):pull[0][q]=pull[1][q]=1<<t
#|    for cur in reversed(groups):
#|        for a,b in reversed(cur):
#|            pull[0][b]^=pull[0][a];pull[1][a]^=pull[1][b]
#|    spread=[[sum((w>>t)&1 for w in B) for t in range(len(left))] for B in pull]
#|    return actual, max(max(v) for v in spread), n-rank_original
#|
#|
#|def main():
#|    raw=json.loads(Path('coset48.json').read_text());base=[raw['X'],raw['Z']]
#|    cert=json.loads(Path('partial_certificate.json').read_text())
#|    upper,pull=upper_cones(base,cert)
#|    assert upper==cert['extra_weight_bounds']
#|    maxpull=max(max(v) for v in pull.values())
#|    observed=Counter();hist=Counter();spread=0
#|    for block in normalized_binary_lifts(base):
#|        got,sp,k=physical(block,cert,2)
#|        assert all(got[i]<=upper[i] for i in got) and sp<=maxpull
#|        observed|=Counter(got);hist[k]+=1;spread=max(spread,sp)
#|    result={'dual_path_bounds':upper,'inverse_single_site_cones_by_virtual_type':pull,
#|            'universal_max_pure_pullback':maxpull,'all_binary_covers':sum(hist.values()),
#|            'binary_full_code_K_histogram':hist,'observed_extra_maxima_over_binary_census':dict(observed),
#|            'observed_single_site_max_over_binary_census':spread}
#|    print(json.dumps(result,indent=2))
#|if __name__=='__main__':
#|    main()
#|
# END MEMBER
# BEGIN MEMBER  peeling/X_full.txt
#|0 8 14 24 40 42
#|1 9 19 25 43 45
#|0 2 20 26 27 46
#|3 16 21 27 32 34
#|4 5 17 28 33 46
#|5 6 16 29 30 47
#|2 6 12 30 36 38
#|7 18 23 31 37 47
#|2 7 8 32 33 35
#|3 9 23 24 33 41
#|4 10 12 34 35 40
#|11 13 22 26 35 41
#|3 12 13 36 37 39
#|1 8 13 25 37 44
#|14 15 22 38 39 43
#|10 15 20 29 39 44
#|9 15 16 26 28 40
#|1 10 17 27 41 42
#|11 18 19 28 32 42
#|0 5 19 29 31 43
#|11 20 21 30 44 45
#|7 17 21 31 36 45
#|6 18 22 24 34 46
#|4 14 23 25 38 47
#|
# END MEMBER
# BEGIN MEMBER  peeling/Z_full.txt
#|0 9 22 24 26 43
#|1 13 23 25 37 41
#|2 11 16 26 30 32
#|2 3 17 27 33 36
#|4 16 18 28 34 47
#|5 15 19 28 29 43
#|5 6 20 29 30 46
#|7 19 21 31 32 45
#|3 8 18 24 32 37
#|4 8 9 25 33 40
#|3 10 22 34 39 41
#|8 10 11 35 42 44
#|6 12 21 30 34 36
#|7 12 13 35 36 37
#|6 14 23 24 38 47
#|12 14 15 38 39 40
#|0 10 16 27 29 40
#|9 11 17 28 41 45
#|0 17 18 31 42 46
#|1 14 19 25 42 43
#|13 15 20 26 39 44
#|1 20 21 27 44 45
#|2 4 22 35 38 46
#|5 7 23 31 33 47
#|
# END MEMBER
# BEGIN MEMBER  peeling/all_intermediate.cpp
#|// Certify low-weight virtual presentations in partial covers of a 48-site CSS code.
#|// Input files list all 24 checks in each sector as six zero-based sites per row.
#|#include <algorithm>
#|#include <array>
#|#include <cstdint>
#|#include <fstream>
#|#include <iostream>
#|#include <string>
#|#include <vector>
#|using W=uint64_t;using U=uint32_t;
#|int pop(W v){return __builtin_popcountll(v);}
#|int first(W v){return __builtin_ctzll(v);}
#|W take(W v){return v&-v;}
#|constexpr U ALL24=(1U<<24)-1;
#|struct Random{
#| U v;explicit Random(U seed):v(seed?seed:17){}
#| U next(){v^=v<<13;v^=v>>17;v^=v<<5;return v;}
#|};
#|struct Base{
#| std::array<W,24> row{};std::vector<U> anchors,triples;std::vector<std::vector<int>> inside,subs;
#| std::vector<int> id;
#| explicit Base(const std::string& path): id(1<<24,-1){
#|     std::ifstream in(path);
#|     for(auto&r:row)for(int j=0,q;j<6;j++){in>>q;r|=W(1)<<q;}
#|     if(!in){std::cerr<<"Missing matrix\n";std::exit(2);}
#|     for(int a=0;a<24;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++){
#|         U removed=(1U<<a)|(1U<<b)|(1U<<c)|(1U<<d);std::array<W,48> basis{};int rank=0;
#|         for(U left=ALL24^removed;left;left&=left-1){W v=row[first(left)];while(v){int j=first(v);if(!basis[j]){basis[j]=v;rank++;break;}v^=basis[j];}}
#|         if(rank!=20)continue;
#|         int i=anchors.size();anchors.push_back(removed);subs.emplace_back();
#|         for(U vs=removed;vs;vs&=vs-1){U s=removed^U(take(vs));int j=id[s];
#|             if(j<0){j=triples.size();id[s]=j;triples.push_back(s);inside.emplace_back();}
#|             inside[j].push_back(i);subs.back().push_back(j);
#|         }
#|     }
#|     if(anchors.size()!=4992||triples.size()!=1632)std::exit(3);
#| }
#|};
#|int run(const Base& X,const Base& Z,U dx,U dz,Random& random){
#| const Base* base[]={&X,&Z};U removed[]={dx,dz},active[]={ALL24^dx,ALL24^dz}; W sites=(W(1)<<48)-1;
#| unsigned char counts[2][4][48]={};
#| for(int s=0;s<2;s++){
#|    int h=0;for(U a=removed[s];a;a&=a-1,h++)for(W b=base[s]->row[first(a)];b;b&=b-1)counts[s][h][first(b)]=1;
#| }
#| for(int step=0;step<40;step++){
#|    int best=0x7fffffff,sect=-1,i0=-1,q0=-1;
#|    for(int s=0;s<2;s++){
#|        W once=0,twice=0;for(U a=active[s];a;a&=a-1){W r=base[s]->row[first(a)]&sites;twice|=once&r;once|=r;}
#|        W priv=once&~twice;
#|        for(U a=active[s];a;a&=a-1){
#|            int i=first(a);W r=base[s]->row[i]&sites;
#|            for(W p=r&priv;p;p&=p-1){int q=first(p),load=0;
#|                for(int h=0;h<4;h++)load+=counts[s][h][q];
#|                int score=2*pop(r)*(1+3*load)+int(random.next()%74);
#|                if(score<best){best=score;sect=s;i0=i;q0=q;}
#|            }
#|        }
#|    }
#|    if(sect<0)return 1000;
#|    active[sect]^=1U<<i0;sites^=W(1)<<q0;W other=base[sect]->row[i0]&sites;
#|    for(int h=0;h<4;h++){const int add=counts[sect][h][q0];
#|       if(add)for(W a=other;a;a&=a-1){auto& v=counts[sect][h][first(a)];v=std::min(54,int(v)+add);}
#|    }
#| }
#| int worst=0;
#| for(int s=0;s<2;s++)for(int h=0;h<4;h++){int sum=0;
#|    for(W a=sites;a;a&=a-1)sum+=counts[s][h][first(a)];worst=std::max(worst,sum);}
#| return worst;
#|}
#|int main(int argc,char**argv){
#| if(argc<6){std::cerr<<"usage: all_intermediate X_full.txt Z_full.txt start end attempts [failed.tsv]\n";return 2;}
#| Base X(argv[1]),Z(argv[2]);int lo=std::stoi(argv[3]),hi=std::min(int(X.triples.size()),std::stoi(argv[4])),attempts=std::stoi(argv[5]);int n=Z.triples.size();
#| if(lo<0||hi<=lo||!attempts)return 2;
#| std::vector<unsigned char> covered((hi-lo)*n,0);auto at=[&](int i,int j)->unsigned char&{return covered[(i-lo)*n+j];};
#| int anchors=0,maxwt=0;uint64_t visits=0; 
#| for(int i=lo;i<hi;i++){for(int j=0;j<n;j++){if(at(i,j))continue;U c=U(i*n+j+1);Random rng(2654435761U*c+5489U);
#|     for(int t=0;t<attempts;t++){
#|         ++visits;const auto& a=X.inside[i];const auto&b=Z.inside[j];int x=a[rng.next()%a.size()],z=b[rng.next()%b.size()];
#|         int wt=run(X,Z,X.anchors[x],Z.anchors[z],rng);if(wt>=54)continue;anchors++;maxwt=std::max(maxwt,wt);
#|         for(int ii:X.subs[x]){if(ii<lo||ii>=hi)continue; for(int jj:Z.subs[z])at(ii,jj)=1;}break;
#|     }
#|   }
#|   if((i-lo+1)%80==0)std::cerr<<"processed "<<i+1<<" of "<<hi<<"\n";
#| }
#| std::ofstream out;if(argc>=7)out.open(argv[6]);
#| int success=0;for(int i=lo;i<hi;i++)for(int j=0;j<n;j++){if(at(i,j))success++;else if(out)out<<X.triples[i]<<" "<<Z.triples[j]<<"\n";}
#| std::cout<<"{\"first\":"<<lo<<",\"end\":"<<hi<<",\"pairs\":"<<(hi-lo)*n<<",\"certified\":"<<success<<",\"anchors\":"<<anchors<<",\"trials\":"<<visits<<",\"max_virtual_weight\":"<<maxwt<<"}\n";
#| return 0;
#|}
#|
# END MEMBER
# BEGIN MEMBER  peeling/census.json
#|{
#|  "initial_chunks": [
#|    {
#|      "first": 0,
#|      "end": 408,
#|      "pairs": 665856,
#|      "certified": 665168,
#|      "anchors": 170406,
#|      "trials": 411924,
#|      "max_virtual_weight": 52
#|    },
#|    {
#|      "first": 408,
#|      "end": 816,
#|      "pairs": 665856,
#|      "certified": 665260,
#|      "anchors": 176734,
#|      "trials": 397939,
#|      "max_virtual_weight": 52
#|    },
#|    {
#|      "first": 816,
#|      "end": 1224,
#|      "pairs": 665856,
#|      "certified": 665233,
#|      "anchors": 167617,
#|      "trials": 408010,
#|      "max_virtual_weight": 52
#|    },
#|    {
#|      "first": 1224,
#|      "end": 1632,
#|      "pairs": 665856,
#|      "certified": 665230,
#|      "anchors": 159859,
#|      "trials": 376247,
#|      "max_virtual_weight": 52
#|    }
#|  ],
#|  "recovered": 2533,
#|  "maximum_virtual_weight": 52,
#|  "tested_21_pairs": 2663424,
#|  "spanning_sizes_per_sector": [
#|    4992,
#|    1632,
#|    264,
#|    24,
#|    1
#|  ],
#|  "all_both_redundant_spanning_pairs": 3690241,
#|  "spanning_lists_all_cases": 47789569
#|}
#|
# END MEMBER
# BEGIN MEMBER  peeling/coset48.json
#|{
#|  "source": "https://qecchallenge.com/codes/48-8-6-b.html",
#|  "paper": "https://arxiv.org/abs/2606.17268",
#|  "X": [
#|    [
#|      0,
#|      8,
#|      14,
#|      24,
#|      40,
#|      42
#|    ],
#|    [
#|      1,
#|      9,
#|      19,
#|      25,
#|      43,
#|      45
#|    ],
#|    [
#|      0,
#|      2,
#|      20,
#|      26,
#|      27,
#|      46
#|    ],
#|    [
#|      3,
#|      16,
#|      21,
#|      27,
#|      32,
#|      34
#|    ],
#|    [
#|      4,
#|      5,
#|      17,
#|      28,
#|      33,
#|      46
#|    ],
#|    [
#|      5,
#|      6,
#|      16,
#|      29,
#|      30,
#|      47
#|    ],
#|    [
#|      2,
#|      6,
#|      12,
#|      30,
#|      36,
#|      38
#|    ],
#|    [
#|      7,
#|      18,
#|      23,
#|      31,
#|      37,
#|      47
#|    ],
#|    [
#|      2,
#|      7,
#|      8,
#|      32,
#|      33,
#|      35
#|    ],
#|    [
#|      3,
#|      9,
#|      23,
#|      24,
#|      33,
#|      41
#|    ],
#|    [
#|      4,
#|      10,
#|      12,
#|      34,
#|      35,
#|      40
#|    ],
#|    [
#|      11,
#|      13,
#|      22,
#|      26,
#|      35,
#|      41
#|    ],
#|    [
#|      3,
#|      12,
#|      13,
#|      36,
#|      37,
#|      39
#|    ],
#|    [
#|      1,
#|      8,
#|      13,
#|      25,
#|      37,
#|      44
#|    ],
#|    [
#|      14,
#|      15,
#|      22,
#|      38,
#|      39,
#|      43
#|    ],
#|    [
#|      10,
#|      15,
#|      20,
#|      29,
#|      39,
#|      44
#|    ],
#|    [
#|      9,
#|      15,
#|      16,
#|      26,
#|      28,
#|      40
#|    ],
#|    [
#|      1,
#|      10,
#|      17,
#|      27,
#|      41,
#|      42
#|    ],
#|    [
#|      11,
#|      18,
#|      19,
#|      28,
#|      32,
#|      42
#|    ],
#|    [
#|      0,
#|      5,
#|      19,
#|      29,
#|      31,
#|      43
#|    ],
#|    [
#|      11,
#|      20,
#|      21,
#|      30,
#|      44,
#|      45
#|    ],
#|    [
#|      7,
#|      17,
#|      21,
#|      31,
#|      36,
#|      45
#|    ],
#|    [
#|      6,
#|      18,
#|      22,
#|      24,
#|      34,
#|      46
#|    ],
#|    [
#|      4,
#|      14,
#|      23,
#|      25,
#|      38,
#|      47
#|    ]
#|  ],
#|  "Z": [
#|    [
#|      0,
#|      9,
#|      22,
#|      24,
#|      26,
#|      43
#|    ],
#|    [
#|      1,
#|      13,
#|      23,
#|      25,
#|      37,
#|      41
#|    ],
#|    [
#|      2,
#|      11,
#|      16,
#|      26,
#|      30,
#|      32
#|    ],
#|    [
#|      2,
#|      3,
#|      17,
#|      27,
#|      33,
#|      36
#|    ],
#|    [
#|      4,
#|      16,
#|      18,
#|      28,
#|      34,
#|      47
#|    ],
#|    [
#|      5,
#|      15,
#|      19,
#|      28,
#|      29,
#|      43
#|    ],
#|    [
#|      5,
#|      6,
#|      20,
#|      29,
#|      30,
#|      46
#|    ],
#|    [
#|      7,
#|      19,
#|      21,
#|      31,
#|      32,
#|      45
#|    ],
#|    [
#|      3,
#|      8,
#|      18,
#|      24,
#|      32,
#|      37
#|    ],
#|    [
#|      4,
#|      8,
#|      9,
#|      25,
#|      33,
#|      40
#|    ],
#|    [
#|      3,
#|      10,
#|      22,
#|      34,
#|      39,
#|      41
#|    ],
#|    [
#|      8,
#|      10,
#|      11,
#|      35,
#|      42,
#|      44
#|    ],
#|    [
#|      6,
#|      12,
#|      21,
#|      30,
#|      34,
#|      36
#|    ],
#|    [
#|      7,
#|      12,
#|      13,
#|      35,
#|      36,
#|      37
#|    ],
#|    [
#|      6,
#|      14,
#|      23,
#|      24,
#|      38,
#|      47
#|    ],
#|    [
#|      12,
#|      14,
#|      15,
#|      38,
#|      39,
#|      40
#|    ],
#|    [
#|      0,
#|      10,
#|      16,
#|      27,
#|      29,
#|      40
#|    ],
#|    [
#|      9,
#|      11,
#|      17,
#|      28,
#|      41,
#|      45
#|    ],
#|    [
#|      0,
#|      17,
#|      18,
#|      31,
#|      42,
#|      46
#|    ],
#|    [
#|      1,
#|      14,
#|      19,
#|      25,
#|      42,
#|      43
#|    ],
#|    [
#|      13,
#|      15,
#|      20,
#|      26,
#|      39,
#|      44
#|    ],
#|    [
#|      1,
#|      20,
#|      21,
#|      27,
#|      44,
#|      45
#|    ],
#|    [
#|      2,
#|      4,
#|      22,
#|      35,
#|      38,
#|      46
#|    ],
#|    [
#|      5,
#|      7,
#|      23,
#|      31,
#|      33,
#|      47
#|    ]
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  peeling/partial.py
#|"""Search and verify a cover-uniform simultaneous CSS elimination on the 48-type seed."""
#|import argparse, itertools, json, random
#|from pathlib import Path
#|ROOT=Path(__file__).resolve().parent
#|
#|def mask(inds):
#|    return sum(1<<i for i in inds)
#|
#|def bits(v):
#|    while v:
#|        b=v&-v
#|        yield b.bit_length()-1
#|        v^=b
#|
#|def choose_basis(checks,rng):
#|    order=list(range(len(checks)))
#|    rng.shuffle(order)
#|    piv={};keep=[]
#|    for i in order:
#|        w=checks[i]
#|        while w:
#|            j=w.bit_length()-1
#|            if j not in piv:
#|                piv[j]=w;keep.append(i)
#|                break
#|            w^=piv[j]
#|    return tuple(sorted(keep))
#|
#|def reduce_code(blocks,primary,rng,steps=None):
#|    alive=(1<<48)-1
#|    remaining=[set(v) for v in primary]
#|    extra={ (s,i): [int(j in set(bits(row))) for j in range(48)] for s,rows in enumerate(blocks)
#|            for i,row in enumerate(rows) if i not in remaining[s]}
#|    order=[]
#|    while remaining[0] or remaining[1]:
#|        eligible=[]
#|        for s,ids in enumerate(remaining):
#|            once=twice=0
#|            for i in ids:
#|                row=blocks[s][i]&alive
#|                twice|=once&row
#|                once|=row
#|            private=once&~twice
#|            for i in ids:
#|                supp=blocks[s][i]&alive
#|                for q in bits(supp&private):eligible.append((s,i,q))
#|        if not eligible:break
#|        if steps is None:
#|            # Favor light transfer and pivots that solve small remaining rows.
#|            def score(v):
#|                s,i,q=v
#|                load=sum(ys[q] for (t,_),ys in extra.items() if s==t)
#|                return (blocks[s][i]&alive).bit_count()*(0.35+load)+rng.gammavariate(1.6,3.0)
#|            v=min(eligible,key=score)
#|        else:
#|            if len(order)>=len(steps):raise AssertionError('truncated pivot certificate')
#|            v=tuple(steps[len(order)])
#|            assert v in eligible
#|        s,i,q=v
#|        remaining[s].remove(i)
#|        alive^=1<<q
#|        other=list(bits(blocks[s][i]&alive))
#|        for (t,_),counts in extra.items():
#|            if t==s and counts[q]:
#|                for j in other:counts[j]+=counts[q]
#|            counts[q]=0
#|        order.append(v)
#|    if len(order)!=40:return None
#|    sizes={('X' if s==0 else 'Z')+str(i):sum(v) for (s,i),v in extra.items()}
#|    return {'primary':[list(p) for p in primary], 'pivots':order, 'remaining_types':list(bits(alive)),
#|            'extra_weight_bounds':sizes,'max_weight':max(sizes.values())}
#|
#|def main():
#|    ap=argparse.ArgumentParser()
#|    ap.add_argument('--trials',type=int,default=0)
#|    ap.add_argument('--save',action='store_true')
#|    args=ap.parse_args()
#|    raw=json.loads((ROOT/'coset48.json').read_text())
#|    blocks=[[mask(a) for a in raw[s]] for s in ('X','Z')]
#|    if not args.trials:
#|        cx=json.loads((ROOT/'partial_certificate.json').read_text())
#|        best=reduce_code(blocks,cx['primary'],None,cx['pivots'])
#|        assert json.loads(json.dumps(best))==cx
#|        print('Verified virtual check weights',best['extra_weight_bounds'])
#|        return
#|    rng=random.Random(170891);best=None
#|    for rep in range(args.trials):
#|        if rep%4==1 and best:
#|            prim=best['primary']
#|        else:
#|            prim=[choose_basis(a,rng) for a in blocks]
#|        test=reduce_code(blocks,prim,rng)
#|        if test and (not best or (test['max_weight'],sum(test['extra_weight_bounds'].values())) <
#|                       (best['max_weight'],sum(best['extra_weight_bounds'].values()))):
#|            best=test;print(rep,test['max_weight'],sum(test['extra_weight_bounds'].values()),flush=True)
#|            if args.save:(ROOT/'partial_certificate.json').write_text(json.dumps(best,indent=2)+'\n')
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  peeling/partial_certificate.json
#|{
#|  "primary": [
#|    [
#|      1,
#|      2,
#|      3,
#|      4,
#|      5,
#|      6,
#|      8,
#|      10,
#|      11,
#|      12,
#|      14,
#|      15,
#|      16,
#|      17,
#|      18,
#|      19,
#|      20,
#|      21,
#|      22,
#|      23
#|    ],
#|    [
#|      0,
#|      1,
#|      4,
#|      5,
#|      7,
#|      8,
#|      9,
#|      10,
#|      11,
#|      12,
#|      13,
#|      14,
#|      15,
#|      17,
#|      18,
#|      19,
#|      20,
#|      21,
#|      22,
#|      23
#|    ]
#|  ],
#|  "pivots": [
#|    [
#|      1,
#|      4,
#|      16
#|    ],
#|    [
#|      1,
#|      22,
#|      2
#|    ],
#|    [
#|      1,
#|      5,
#|      29
#|    ],
#|    [
#|      0,
#|      8,
#|      8
#|    ],
#|    [
#|      1,
#|      12,
#|      30
#|    ],
#|    [
#|      0,
#|      22,
#|      24
#|    ],
#|    [
#|      0,
#|      12,
#|      37
#|    ],
#|    [
#|      1,
#|      21,
#|      27
#|    ],
#|    [
#|      1,
#|      14,
#|      6
#|    ],
#|    [
#|      0,
#|      23,
#|      23
#|    ],
#|    [
#|      0,
#|      5,
#|      47
#|    ],
#|    [
#|      1,
#|      23,
#|      5
#|    ],
#|    [
#|      0,
#|      3,
#|      3
#|    ],
#|    [
#|      0,
#|      18,
#|      18
#|    ],
#|    [
#|      1,
#|      18,
#|      46
#|    ],
#|    [
#|      0,
#|      21,
#|      7
#|    ],
#|    [
#|      1,
#|      13,
#|      36
#|    ],
#|    [
#|      0,
#|      4,
#|      33
#|    ],
#|    [
#|      1,
#|      9,
#|      4
#|    ],
#|    [
#|      0,
#|      14,
#|      14
#|    ],
#|    [
#|      0,
#|      6,
#|      38
#|    ],
#|    [
#|      0,
#|      19,
#|      31
#|    ],
#|    [
#|      1,
#|      7,
#|      21
#|    ],
#|    [
#|      1,
#|      8,
#|      32
#|    ],
#|    [
#|      0,
#|      2,
#|      0
#|    ],
#|    [
#|      0,
#|      1,
#|      25
#|    ],
#|    [
#|      0,
#|      11,
#|      13
#|    ],
#|    [
#|      1,
#|      20,
#|      20
#|    ],
#|    [
#|      0,
#|      20,
#|      45
#|    ],
#|    [
#|      1,
#|      0,
#|      26
#|    ],
#|    [
#|      0,
#|      16,
#|      9
#|    ],
#|    [
#|      1,
#|      17,
#|      17
#|    ],
#|    [
#|      0,
#|      17,
#|      41
#|    ],
#|    [
#|      1,
#|      10,
#|      34
#|    ],
#|    [
#|      1,
#|      15,
#|      15
#|    ],
#|    [
#|      0,
#|      15,
#|      39
#|    ],
#|    [
#|      0,
#|      10,
#|      35
#|    ],
#|    [
#|      1,
#|      11,
#|      10
#|    ],
#|    [
#|      1,
#|      19,
#|      19
#|    ],
#|    [
#|      1,
#|      1,
#|      1
#|    ]
#|  ],
#|  "remaining_types": [
#|    11,
#|    12,
#|    22,
#|    28,
#|    40,
#|    42,
#|    43,
#|    44
#|  ],
#|  "extra_weight_bounds": {
#|    "X0": 16,
#|    "X7": 24,
#|    "X9": 18,
#|    "X13": 24,
#|    "Z2": 22,
#|    "Z3": 16,
#|    "Z6": 22,
#|    "Z16": 24
#|  },
#|  "max_weight": 24
#|}
#|
# END MEMBER
# BEGIN MEMBER  peeling/rescue_certificates.tsv
#|22 131648 524310 131664 183646334 48
#|7 65539 32775 66563 1396517500 52
#|7 1311232 4103 1311240 3535213658 52
#|7 2097169 519 2162705 2614518956 52
#|28 1048600 29 1049112 531375616 50
#|13 2097169 525 2162705 4228410236 52
#|38 97 32806 32865 2474345564 44
#|38 65728 524326 2162880 2095862255 48
#|38 82048 262182 86144 2532313686 52
#|38 266272 16422 8654880 950299907 52
#|38 1314816 262182 1316864 479247893 48
#|38 10485761 2097190 10502145 2071000148 52
#|37 212992 4133 737280 195349640 52
#|37 344064 45 344072 3490888980 50
#|37 2359297 16421 2361345 88468255 52
#|35 294914 8388643 819202 930122144 50
#|35 524384 8227 524392 3121011098 50
#|35 524864 262179 528960 4027608570 52
#|35 526337 524323 657409 4009168365 48
#|35 542720 131107 542722 1720970497 48
#|35 786464 16419 786472 2031887162 46
#|35 10485761 8388643 10485825 3491044432 52
#|41 294916 262185 1343492 3459022605 50
#|50 10485761 1048626 11010049 1466292249 48
#|49 524368 16433 524400 594041379 50
#|49 10485761 131121 10485793 921742035 50
#|52 16424 2100 16440 103494841 48
#|56 704 2104 4195008 790140406 52
#|56 4259968 2097208 4259984 4022335479 50
#|104 8272 2152 12368 213539634 48
#|112 8257 262256 12353 974610066 46
#|112 8768 120 74304 4198693797 52
#|112 82048 16496 606336 3999360069 50
#|134 262178 2097286 327714 2187771415 52
#|134 262288 4194438 266384 2191676826 50
#|134 278656 524422 282752 2572442430 50
#|134 524424 524422 528520 1456965821 52
#|134 1049216 390 1049248 3222350643 52
#|134 2363392 16518 2363396 2215184797 52
#|134 2621472 524422 2623520 3609551788 50
#|134 8912900 1048710 9175044 2688936586 52
#|134 10485761 262278 11010049 3396265485 52
#|133 294916 262277 294917 3700526112 48
#|131 18464 387 280608 3379001911 48
#|131 262178 524419 278562 807159978 52
#|140 2359312 156 2359316 1029001945 50
#|137 266752 8388745 4461056 2244710879 52
#|152 4259968 664 4391040 2450280501 50
#|162 16424 262306 8405032 353001407 52
#|161 8392705 169 8392737 4210269099 52
#|168 1048600 232 1114136 1859928919 42
#|196 8389636 262340 8389644 1510288825 52
#|200 8272 262344 12368 2802287754 48
#|224 8272 226 12368 1574885130 48
#|273 1664 8388881 3712 1400222692 46
#|273 18440 275 19464 692761219 52
#|259 164096 1048835 164608 1661086000 52
#|280 131392 8388888 131408 1976817686 52
#|265 1664 33033 1672 1100031373 50
#|265 164096 4194569 164608 3872946172 52
#|268 1048600 396 1048604 827519881 52
#|268 6291712 300 6357248 1982628705 48
#|290 10368 418 141440 2466963201 52
#|290 16520 1048866 17032 1489566027 52
#|290 16528 1048866 17552 2862767236 52
#|290 20608 418 544896 2933835441 50
#|290 24704 418 548992 4035009861 48
#|290 266242 291 790530 377668148 48
#|290 532608 418 532610 3630942972 52
#|290 655488 2097442 917632 708190353 52
#|290 2113552 418 3162128 1991633939 52
#|290 2228480 2097442 2228512 3355583715 52
#|290 8388625 354 8392721 3166535190 52
#|290 8388800 2097442 9437376 653177050 48
#|290 8392705 1048866 8393729 3585185310 52
#|290 8396816 418 8921104 3939150669 52
#|290 8421380 8482 8422404 1688435393 46
#|290 10486016 1048866 11010304 3238262422 52
#|289 2688 1313 8391296 2830231859 52
#|289 164096 8388897 2261248 692274189 52
#|292 12582916 8388900 12591108 794884160 50
#|296 1048600 2097448 1114136 1907958439 52
#|336 8389636 338 8389764 777064478 52
#|328 4259968 840 4259972 348906889 48
#|352 8389636 16736 8389892 2130067599 52
#|386 4194434 898 4202626 2796068921 52
#|388 4194434 900 4194438 1703443020 52
#|388 10486016 4194692 10494208 96133602 48
#|416 8392705 65952 8409089 2816133824 50
#|416 8394752 480 8402944 1634491781 44
#|448 532496 4194752 8921104 269580299 44
#|448 4194434 480 4194438 2921074260 52
#|518 577 582 1601 2394782068 52
#|518 212992 33286 213120 647514542 52
#|518 1311232 582 1376768 2487502701 52
#|517 212992 2097669 245760 966466842 52
#|524 6291712 262668 6291840 2798084860 52
#|521 18440 524809 18696 114320561 52
#|530 8390657 1049106 8390673 2056667187 52
#|529 8390657 8389137 8390665 2532848630 44
#|580 6291712 262724 6291713 3748975968 50
#|578 532481 582 532737 1482406408 50
#|584 1344 8776 1360 2647246743 50
#|584 2098432 712 2229504 3756415088 52
#|584 6291712 712 6357248 3961833369 52
#|592 16904 131664 16936 1428041725 50
#|704 155648 524992 155650 2893379557 52
#|704 8421632 712 8683776 2369148081 52
#|770 164096 4195074 164608 667339612 48
#|770 8390657 834 8390913 3367055488 52
#|769 18440 2097921 18696 2534331677 52
#|772 8389636 774 8422404 2030361702 52
#|776 1664 840 1668 3416958468 48
#|776 18440 4195080 18952 1668665070 52
#|776 8389636 1800 8389892 524917059 50
#|832 6291712 17216 6291720 2480869898 50
#|1030 13 17414 15 250535712 50
#|1030 21 3078 4117 225768594 52
#|1030 32773 1286 8421381 2483707811 52
#|1030 65541 3078 65573 1644442897 40
#|1030 66049 1542 82433 2702852852 46
#|1030 131077 66566 655365 3549319425 52
#|1030 139265 66566 140289 1877993958 52
#|1030 196609 1542 196673 943356832 52
#|1030 197120 66566 197152 3883894251 52
#|1030 262149 66566 262181 3616344601 46
#|1030 294916 1286 295172 2554396565 52
#|1030 1049089 66566 1049097 2258957317 52
#|1030 1049092 525318 1049094 3313295160 52
#|1030 1114624 1286 5308928 2957614619 52
#|1030 1179649 525318 1179651 734133444 52
#|1030 1180160 525318 1180162 2626216284 52
#|1030 2097157 1031 2105349 2766565193 50
#|1030 3145729 66566 3407873 3969015800 50
#|1030 4259842 1094 4259906 3742008638 52
#|1029 294916 4195333 294917 2499223056 52
#|1044 1600 525332 1616 898750179 52
#|1044 8209 1556 4202513 2390025227 50
#|1044 266752 17428 266768 4138264214 48
#|1048 266752 1304 4461056 1247757479 52
#|1058 42 17442 170 470855871 52
#|1058 65570 1074 73762 4272921113 50
#|1058 139296 132130 139300 2107309645 52
#|1058 532496 33826 8921104 1319912723 50
#|1058 8392736 525346 9441312 642746121 52
#|1090 90112 525378 90624 2511235071 50
#|1104 8209 1112 8721 3378263619 44
#|1120 8272 132192 8396880 3863263043 48
#|1154 290 1170 2097442 3958228533 50
#|1154 546 66690 1049122 3881964670 50
#|1154 578 66690 33346 3120173744 50
#|1154 642 8389762 8389250 2596422587 52
#|1154 16418 9346 540706 4158060776 50
#|1154 16514 9346 16578 3372486962 50
#|1154 17024 5250 4211328 3877796410 52
#|1154 262178 8389762 786466 1251999836 44
#|1154 266242 132226 4460546 1897219906 52
#|1154 294914 1218 294915 971353200 52
#|1154 524832 8389762 557600 2886974095 40
#|1154 524928 8389762 525184 3500583279 48
#|1154 532496 1170 565264 1942533980 52
#|1154 4194338 5250 12582946 4062239231 52
#|1154 8913920 1666 8914432 34506365 52
#|1153 295168 1169 295169 3474829404 52
#|1156 1041 4195460 66577 3573754544 44
#|1156 1296 4195460 66832 334228639 52
#|1156 1600 132228 4195904 2235891443 50
#|1156 4116 1668 2101268 3909811942 52
#|1156 4120 1164 20504 2188834242 46
#|1156 4176 1164 4184 3587629357 52
#|1156 4368 263300 4372 1366483297 52
#|1156 8216 1164 4202520 162050410 50
#|1156 9232 1172 11280 1548495593 52
#|1156 69888 1172 70400 839634568 52
#|1156 262224 263300 262352 1745396248 50
#|1156 266256 1668 2363408 441446625 52
#|1156 266496 1668 2363648 2200533249 52
#|1156 266752 263300 268800 3618399139 52
#|1156 267264 1172 269312 4165109057 52
#|1156 525328 1049732 525584 4173733227 52
#|1156 4194372 4195460 4195396 644210743 46
#|1156 4194400 132228 4325472 170001933 50
#|1156 4195344 132228 4228112 173932195 40
#|1156 4259856 132228 4390928 178330749 52
#|1156 4259968 1172 6357120 1518401183 52
#|1156 4456464 4195460 4472848 4086687691 52
#|1156 4456704 4195460 4457728 2976470633 50
#|1156 6553600 4195460 6684672 1513647310 52
#|1156 8650768 8389764 8781840 781355624 52
#|1160 4368 8389768 4369 1738583544 46
#|1160 9232 1192 2106384 3650404353 50
#|1160 4194592 66696 4195104 3537028359 52
#|1168 4194592 1232 4456736 4233383049 50
#|1184 532496 9376 8921104 2024597651 48
#|1216 90112 4195520 4284416 4053065159 52
#|1282 8209 34050 40977 2019065983 50
#|1282 139776 9474 139778 686865636 52
#|1282 4259842 1794 4259843 2811219528 52
#|1284 6291712 1292 6291716 2245079953 52
#|1296 266752 9488 4461056 782745095 50
#|1312 8212 1320 40980 2140354207 52
#|1538 1311232 1666 1376768 2290450209 52
#|1538 8390657 1794 8390913 4273943164 52
#|1544 18440 132616 18696 957027101 50
#|1544 6291712 263688 6292736 864044345 52
#|1600 4198402 132672 4198406 135791316 52
#|1664 266242 18048 790530 3632366840 50
#|1792 1664 1796 34432 2255772019 52
#|2054 1048585 4196358 1052681 3127772789 50
#|2054 1311232 1050630 1344000 2610705704 52
#|2072 6291712 2104 6291840 845649172 44
#|2082 262178 264226 262179 2958614580 50
#|2082 524353 1050658 524361 1679482010 52
#|2082 655376 34850 1703952 1165496590 52
#|2082 2097188 2098 2097204 2405135955 46
#|2081 32773 2337 8421381 138769187 52
#|2081 33284 2097 41476 237623468 52
#|2081 34304 3105 165376 223646180 50
#|2081 34832 2085 8423440 3139659087 48
#|2081 82176 526369 82184 2234270916 52
#|2081 82432 526369 82496 2868725750 50
#|2081 98308 34849 98436 685247379 52
#|2081 98320 2085 102416 2843905675 52
#|2081 229376 2085 229632 3047467949 52
#|2081 262149 3105 266245 2244420138 50
#|2081 294916 2337 294932 1302674666 52
#|2081 295424 2337 295440 2826580646 52
#|2081 327684 34849 327692 126904440 52
#|2081 360448 67617 884736 232304889 48
#|2081 1048582 67617 1049606 3750601624 52
#|2081 1114624 2097 1118720 3624283973 50
#|2081 4292608 3105 4292640 2953134385 48
#|2081 4456449 3105 6553601 329315 52
#|2088 65680 2344 69776 4136302002 50
#|2088 4259968 264232 4259984 1006674639 52
#|2096 4194340 18480 4325412 3485398232 48
#|2116 1048600 8390724 3145752 2681853549 52
#|2144 8272 2152 24656 3111156103 50
#|2306 139265 10498 140289 3878431518 52
#|2305 164096 35073 229632 2699105959 52
#|2308 1048600 2316 1048601 143632992 50
#|2308 8389636 18692 8389644 3277772461 50
#|2336 8212 2400 9236 471080476 52
#|2336 73744 2400 77840 3876084162 52
#|2368 8389636 18752 8390148 2505487240 50
#|2562 8390657 35330 8390665 2064803066 52
#|2576 4259842 264720 4261890 4238043402 46
#|2624 14 35392 262158 3056088958 52
#|2624 4194310 2628 5242886 4260621491 52
#|2624 4194314 2632 4194570 4279420384 52
#|2816 204800 11008 206848 3036517567 46
#|3074 8705 3078 8721 2481453662 52
#|3074 139776 134146 140032 1143127001 52
#|3080 8209 35848 8721 3243448755 52
#|3088 1600 11280 4195904 1487007155 46
#|3088 8209 1051664 4202513 731168339 52
#|3136 4200448 3152 4265984 1962888896 50
#|4102 6176 266246 6184 2861683789 52
#|4102 33920 2101254 296064 259623021 50
#|4102 1048712 528390 1050760 3094066084 50
#|4102 1048720 36870 3145872 1119081274 52
#|4102 1048768 528390 1048784 3199221086 52
#|4102 1049728 4166 9438336 1593640835 50
#|4102 1081408 4358 1343552 3562738449 52
#|4102 1114240 1052678 1147008 1447441879 52
#|4102 1179776 36870 1187968 1288415081 50
#|4102 1572872 2101254 1638408 4274723119 50
#|4102 2097248 36870 2113632 2622831583 42
#|4102 2098240 4166 6292544 1833743147 52
#|4102 2099328 20486 2100352 1035801640 50
#|4102 2105345 36870 2105349 4097296813 52
#|4102 2105408 36870 2105416 594020882 46
#|4102 2129936 2101254 3178512 2310626819 52
#|4102 3145760 2101254 3276832 1993074212 52
#|4102 3145856 4103 7340160 3140582842 52
#|4102 3276800 36870 3277824 965831644 46
#|4102 6291520 1052678 6291528 1179718250 44
#|4099 42 528387 8388650 354251891 52
#|4099 66050 36867 68098 601964106 50
#|4099 294914 4103 311298 3905784186 52
#|4099 590336 135171 590400 2016727682 48
#|4099 1573376 266243 1589760 510498763 50
#|4105 18440 36873 8407048 2702572151 52
#|4114 663552 12306 2760704 199313770 52
#|4113 776 4625 8968 321192570 52
#|4113 4616 4198417 4618 3739470276 52
#|4113 16393 12305 147465 3030533096 52
#|4113 33025 4369 33089 3257792306 50
#|4113 49408 4198417 49424 1070029309 50
#|4113 73984 4198417 74048 1687664150 52
#|4113 131329 4198417 139521 607880177 44
#|4113 147712 12305 213248 2976052015 52
#|4113 262912 12305 262916 47225425 48
#|4113 266752 4369 266768 1425126830 52
#|4113 278784 4625 311552 3032429467 52
#|4113 4210944 4625 4211456 3061525215 52
#|4113 8388617 4625 12582921 2400663731 52
#|4113 8389376 4625 8389504 108292036 44
#|4113 8389636 6161 8422404 3355010250 52
#|4113 8390144 4625 8390160 2129600811 52
#|4120 6291712 4184 6291720 96497882 52
#|4132 5184 4198436 5185 3016879512 52
#|4132 32836 4148 98372 1400945672 50
#|4132 1314816 36900 1314944 2752625259 52
#|4132 5242944 20516 5374016 569115190 52
#|4132 9441280 1052708 9441288 1538434803 50
#|4129 37888 20513 103424 2084337583 48
#|4129 40962 20513 43010 4225459793 52
#|4129 49168 8392737 180240 3244385709 48
#|4129 49216 36897 49344 1421338348 50
#|4129 50176 20513 115712 742154119 48
#|4129 51200 4257 51712 621303630 40
#|4129 90112 4257 94208 3211262958 52
#|4129 278544 4257 4472848 3320022563 48
#|4129 540736 20513 540992 3025671821 52
#|4129 541696 4257 2638848 3080924410 52
#|4129 542720 20513 8931328 2776192331 52
#|4129 1053184 12321 1053216 841868859 50
#|4129 1073152 36897 5267456 1459670795 52
#|4129 1097728 20513 1101824 809999957 46
#|4129 1196032 4257 1196064 67758375 52
#|4129 4210720 4257 4341792 3243770804 52
#|4129 8388674 20513 8650818 4206745591 50
#|4129 8392705 12321 9441281 2321735554 52
#|4129 8405024 528417 8405536 803828044 52
#|4129 8421392 528417 9469968 308365475 52
#|4129 8437760 36897 8699904 102858790 52
#|4129 8552448 36897 8568832 1402128224 52
#|4162 1064968 36930 1069064 3320025113 48
#|4168 8421380 6216 9469956 2135803727 52
#|4192 1053184 266336 1085952 1567867086 48
#|4192 8421380 6240 8421444 1609442690 52
#|4226 663552 2101378 663808 2181024437 48
#|4256 17536 20640 279680 474720861 52
#|4256 532496 4272 548880 604794823 52
#|4256 1064968 4272 1069064 2867358233 52
#|4288 155648 4296 155904 3586466021 50
#|4288 1064968 4290 1069064 1404583877 50
#|4288 2130176 4304 6324480 989955995 52
#|4354 8960 2101506 9984 791828777 50
#|4354 2130176 4355 2134272 2806881965 52
#|4354 4194434 4358 4456578 527246469 50
#|4353 8202 266497 8266 3156561194 52
#|4356 8389636 20740 8651780 2279943655 50
#|4360 1664 1052936 1920 1028112831 50
#|4384 4360 4198688 528648 1896857192 52
#|4384 9232 4512 4203536 3137114746 46
#|4384 9280 4512 1057856 1489428514 48
#|4384 12304 8392992 12432 3586031139 50
#|4384 12352 12576 1060928 4075327425 52
#|4384 13312 2101536 13440 434250483 46
#|4384 1064968 12576 1073160 243508458 52
#|4384 4206592 4512 4206593 2050145520 40
#|4480 8394752 266624 8402944 383521253 50
#|4612 65800 37380 4260104 425360663 52
#|4612 6291712 20996 6291716 2731186225 52
#|4609 18440 528897 83976 4238159900 52
#|4736 16394 4199040 16458 2411016290 46
#|4736 2130176 5760 2134272 288914933 52
#|5124 6145 1053700 71681 3646864147 48
#|5124 2105360 37892 2105368 1104492026 46
#|5128 9232 5384 2106384 3365274381 52
#|5128 8421380 37896 8425476 1944721063 44
#|5136 1053184 5264 1053216 1620942927 52
#|5152 9280 267296 1057856 2017714690 52
#|5248 90112 8393856 94208 2423987022 44
#|6146 32774 2103298 32775 1189543464 52
#|6152 6291712 2103304 6291720 3375005042 46
#|6160 139266 8394768 139394 3754500435 50
#|6160 4259842 137232 4261890 3509514102 52
#|6176 1073152 38944 1073664 2966353959 46
#|6208 4198402 268352 4198466 2982344210 46
#|6400 4194434 4200704 4194690 13470675 52
#|7168 533504 7200 533760 2011133188 50
#|7168 4194434 8395776 4196482 4157514196 50
#|8209 164096 8217 164097 360904548 52
#|8209 8390657 8396817 8391169 2250106937 50
#|8195 524804 2105347 524836 238093621 52
#|8216 134 270360 2097286 2165084002 48
#|8216 552 8728 262696 1676807625 50
#|8216 584 12312 524872 1150144234 52
#|8216 644 8728 660 2633532014 52
#|8216 648 73752 4194952 1182671003 52
#|8216 772 12312 804 867932211 52
#|8216 776 8217 525064 2673435862 50
#|8216 896 12312 928 4231464435 52
#|8216 1664 73752 67200 3571938944 52
#|8216 2568 8472 133640 1201789028 46
#|8216 262408 8728 2359560 3947646537 50
#|8216 263424 270360 2360576 3544704405 52
#|8216 2097412 8728 2162948 2573449879 52
#|8216 4194688 8728 4260224 805302463 52
#|8216 6291712 8217 6308096 3157222987 52
#|8216 8388868 12312 8388900 3898822777 50
#|8216 8389124 270360 8397316 780415208 50
#|8216 8389248 8728 8913536 3603841209 46
#|8216 8397312 8472 8397344 4219860339 48
#|8216 8519688 8472 8519704 3719684042 50
#|8201 1664 4202505 1672 1646719429 52
#|8201 18440 8329 83976 3060280088 50
#|8226 8913920 2105378 8914432 901578881 44
#|8226 10485761 4202530 11010049 2511295785 50
#|8225 598016 270369 598528 394127357 50
#|8272 8706 8400 8707 1298103732 46
#|8272 32834 12368 4227138 3345240526 50
#|8272 40962 8396880 41026 2815854386 52
#|8272 90112 2105424 90624 2473176003 52
#|8272 8394752 9296 12589056 1267936271 48
#|8264 5128 41032 529416 3781561076 52
#|8264 5248 8296 70784 576395240 52
#|8264 8257 12360 41025 3447993092 52
#|8264 14336 12360 15360 3897597523 50
#|8264 24584 73800 8413192 3588521747 52
#|8264 1053184 8392 1118720 3076719187 50
#|8288 1064968 8290 9453576 2282323967 52
#|8322 4194434 4202626 4210818 2186092878 52
#|8321 2130176 24705 2130178 699444709 52
#|8328 2130176 8344 2130304 2950539628 52
#|8336 4194434 8337 4194690 3774809883 48
#|8352 2130176 532640 2130178 388798717 42
#|8384 4099 8400 8392707 3425189927 48
#|8384 24584 8896 24600 3957118502 44
#|8384 266242 41152 8654850 3322962479 48
#|8384 2130176 8400 2130180 3466526570 52
#|8464 1664 2105616 3712 1229273164 48
#|8456 1664 8488 67200 863872100 52
#|8456 8390657 41224 8391169 1146268337 46
#|8706 264194 8722 265218 1921437557 50
#|8706 8913920 8722 8914432 1087261865 50
#|8705 1664 8707 3712 3234159520 44
#|8705 164096 10753 164608 3629673148 52
#|8712 1664 9736 67200 6984188 50
#|8712 18440 25096 18442 1460738101 52
#|8712 73984 8968 74016 1314739393 46
#|8712 2098432 4203016 2098560 304653304 52
#|8720 9437696 9744 9437697 3448953000 52
#|8768 266 8397376 267 670684944 52
#|8768 4099 25152 20483 1853304282 52
#|8768 36866 8896 36930 198050894 46
#|8768 533504 8896 566272 1762124396 50
#|8768 4194562 8896 4260098 2735620425 52
#|8832 2130176 270976 2130178 2216783941 42
#|8832 4194338 8833 4194402 3979811114 48
#|8960 8390657 11008 8391169 671473409 48
#|9217 18440 140289 18696 1998585449 48
#|9217 164096 41985 229632 1053141079 50
#|9224 4864 11272 4866 1006029084 52
#|9224 18440 9352 18696 4037823305 50
#|9232 770 9233 771 632871816 48
#|9232 8720 271376 74256 1546883289 50
#|9280 69634 25664 2166786 501445810 48
#|9280 90112 1057856 91136 1706491288 52
#|9280 2130176 271424 6324480 627577139 52
#|9344 155648 9346 155904 75217313 52
#|9472 18440 9488 83976 925510784 52
#|10242 65666 26626 65674 3092192052 50
#|10242 294914 43010 819202 262373276 46
#|10242 598016 534530 2695168 3550010063 48
#|10242 1049216 10306 1049248 3778861827 52
#|10241 164096 1058817 180480 148645902 50
#|10272 8257 10288 8265 1969031162 46
#|10272 2105345 534560 2105349 167620213 50
#|10304 2105345 8398912 2106369 566920194 52
#|10496 204800 26880 204816 3157298534 52
#|10752 140288 272896 142336 908209841 52
#|12290 4099 12306 1052675 3120230518 50
#|12290 4194434 12306 4202626 1142053409 50
#|12289 2130176 4206593 2138368 2038595574 42
#|12296 2130176 13320 2138368 947655906 48
#|12320 4099 536608 4355 3746907999 52
#|12320 69634 536608 69762 291957914 52
#|12320 1064968 12336 1067016 12230428 50
#|12320 4194434 45088 4202626 2673457829 46
#|12544 1664 12546 3712 3207146716 52
#|12800 155648 12801 155904 805161053 52
#|12800 2105345 13056 3153921 742612006 50
#|13312 9280 144384 13376 1080723570 48
#|13312 2130176 13320 2138368 365136642 48
#|16402 18464 16403 542752 3271637780 52
#|16402 10485761 17426 10485825 2719714264 50
#|16389 294914 20485 311298 2073056466 48
#|16390 525376 16406 558144 3871384664 44
#|16390 10485761 18438 10485793 582880155 48
#|16408 1296 1064984 8389904 256927847 50
#|16408 1552 16412 8390160 245853527 46
#|16408 1600 18456 132672 3900986588 52
#|16408 4113 17432 8392721 1623687947 52
#|16408 8209 16472 139281 1099160300 52
#|16408 50176 4210712 181248 117803996 50
#|16408 69648 4210712 69776 2278238 48
#|16408 263169 18456 263681 2508979553 50
#|16408 263232 16409 2360384 4140080723 52
#|16408 266256 17432 266320 3875511974 48
#|16408 266752 16412 267008 3458381549 52
#|16408 267264 147480 283648 871186398 50
#|16408 2098192 17432 2098200 1232300881 48
#|16408 4194369 8405016 6291521 1054391327 52
#|16408 4195344 18456 4211728 432464886 52
#|16408 4195392 8405016 5243968 1842456562 52
#|16408 4228096 17432 4236288 39313422 50
#|16408 4325408 147480 4325412 1643609196 52
#|16408 4456452 16472 4456708 205794041 52
#|16408 4456480 4210712 6553632 1158223643 52
#|16408 4456704 17432 4456708 3314345881 46
#|16408 4457472 8405016 6554624 1677750491 52
#|16408 6292480 16472 6294528 76678888 52
#|16396 1048600 2113548 5242904 3045056206 52
#|16396 2098177 4210700 2098181 3548722164 48
#|16396 6291457 17420 6291461 1440201924 50
#|16418 82048 17442 213120 3865734764 52
#|16418 10485761 2113570 10485793 2004923151 46
#|16417 18464 20513 280608 2802497863 50
#|16417 4194338 2113569 4194594 2853287799 50
#|16424 163904 16488 229440 2872255292 50
#|16450 10485761 16578 10485793 4140461295 50
#|16480 33088 16496 37184 2091304565 52
#|16480 8421380 16484 8429572 2828045504 52
#|16514 18464 16578 542752 1686436808 50
#|16513 18464 20609 18465 1665519792 52
#|16513 8421377 16515 8421409 1651967523 52
#|16516 49280 8405124 57472 617511354 48
#|16516 53248 16580 118784 750850364 48
#|16516 295040 16517 819328 3649872189 50
#|16516 540736 16518 8929344 3867362927 52
#|16516 4210816 540804 6307968 2539039966 52
#|16516 8421377 540804 8421441 3577914640 52
#|16516 8912912 16580 8914960 1891488558 44
#|16516 8912928 16580 9044000 4270531329 50
#|16516 12599296 2113668 12599360 1740900194 52
#|16520 155648 82056 2252800 3770315458 50
#|16520 1064976 8405128 1066000 2349380704 52
#|16520 1065472 16552 1065474 4051761396 48
#|16520 8405024 8405128 8667168 3648776503 40
#|16528 704 17552 66240 1940514427 50
#|16528 17024 16529 541312 3487490709 48
#|16528 8388625 2113680 8388689 1343610290 50
#|16528 8405000 16560 8667144 2384750242 52
#|16528 8405024 16784 10502176 3399497266 52
#|16544 24608 2113696 57376 3106216361 52
#|16544 4194338 2113696 5242914 3700976794 50
#|16544 8421380 24736 8421412 1918273093 44
#|16576 90112 540864 90624 3868775127 48
#|16656 12583936 4210960 12600320 1298783035 52
#|16644 6291712 17156 6291840 2337004744 44
#|16672 20992 18720 21008 1203623258 50
#|16672 24640 1065248 24641 2140504716 50
#|16672 33088 8405280 37184 3134820677 52
#|16672 49216 4210976 49232 2436176834 52
#|16672 82048 16676 86144 4112812038 52
#|16672 86016 16676 118784 986793162 52
#|16672 1327104 16676 1327136 3689706673 52
#|16672 4198432 8405280 4200480 2731720276 52
#|16672 4210704 4210976 4210768 1840936754 48
#|16672 4210720 16736 4210736 3143512777 52
#|16672 4210752 16736 4210768 1817639654 52
#|16672 4211712 16800 4212224 3868636491 52
#|16672 4212736 16736 4213248 3600439362 52
#|16672 4214784 4210976 4214912 4119390040 48
#|16672 4227200 18720 4227202 2123942004 52
#|16672 4276224 16736 4276480 1697953540 48
#|16672 5259264 17696 5259266 3489809508 52
#|16672 6307840 16736 6307968 4257673707 50
#|16672 8392705 16673 8393729 2830586202 50
#|16672 8421380 16676 8425476 1857404263 52
#|16704 6291712 16736 6291716 319789081 48
#|16768 18560 16832 18576 1462953650 50
#|16912 12582913 8405520 12599297 3942317479 52
#|16912 12583936 16976 12583952 1914407559 52
#|17024 16514 21120 20610 708424146 52
#|17024 155648 17026 155649 3040040280 52
#|17409 525376 4211713 558144 3067748564 48
#|17424 1600 17936 1601 2315924544 50
#|17424 8209 17426 4202513 1595819123 52
#|17424 4341760 17426 4342784 1848182071 48
#|17472 33088 17474 49472 218969575 50
#|17536 49153 8406144 180225 3118017836 42
#|17536 4194338 17552 5242914 387589882 52
#|17536 4211712 21632 4342784 1843529960 52
#|17536 4358144 17600 4358160 3714657758 50
#|17536 4489216 21632 12877824 824906123 52
#|17536 8423424 21632 8431616 2254857210 52
#|17536 8437760 17568 8438016 1512980368 50
#|17536 12599296 21632 12730368 998936685 52
#|18436 4259842 18692 4259843 283313628 52
#|18440 4259842 18444 4260866 2078806145 52
#|18440 6292480 18504 6292488 1828592329 48
#|18448 1600 18450 1604 938530394 52
#|18944 1600 18946 4195904 2040054599 44
#|18944 4259842 18952 4260866 3336277133 52
#|19456 6145 19472 71681 714070279 48
#|20482 1049216 21506 1049248 615322095 52
#|20484 9438208 20485 9438210 3673845601 48
#|20544 1053184 20800 1085952 987898962 52
#|20608 598016 20610 598018 3125168796 48
#|20992 1664 21056 1920 3106363935 46
#|20992 525376 21056 558144 3590448356 48
#|20992 533504 21056 533760 91657180 52
#|20992 1065984 21056 9454592 655593947 50
#|21504 1053184 21632 1054208 3299375116 52
#|24592 770 8413200 8389378 4153099211 44
#|24592 17024 155664 17032 2394862117 52
#|24592 18464 25616 542752 2152156556 52
#|24592 294914 2121744 294915 600950856 52
#|24592 525056 8413200 525184 100269136 50
#|24592 525376 24594 529472 3211260510 52
#|24592 532481 8413200 1581057 4004624806 46
#|24592 532496 25616 532624 3875381836 52
#|24592 1049216 24593 9437824 3341097059 52
#|24592 1573376 25616 1573380 1565407585 52
#|24592 1605632 8413200 1609728 2669856317 48
#|24592 2654208 24593 2916352 3537860386 52
#|24592 8437760 24593 8437888 4235325231 50
#|24592 8913920 24848 9044992 1804998861 50
#|24578 1049216 25090 1573504 2471302305 48
#|24578 1572880 28674 1572912 476694459 44
#|24584 8195 24712 8259 3634904714 50
#|24584 9280 28680 9288 1993860134 46
#|24584 32774 26632 33798 1079799029 52
#|24584 40962 90120 8429570 2309765375 52
#|24584 533504 90120 533520 1536462423 50
#|24584 1049216 57352 9437824 4291910291 52
#|24584 1049602 26632 1051650 328503545 48
#|24584 1053184 4218888 9441792 3277802387 52
#|24584 1064968 24712 3162120 4136526670 52
#|24584 1064962 26632 1067010 3880148537 46
#|24584 1065984 4218888 1070080 4041323465 52
#|24584 1081346 28680 3178498 1076159565 44
#|24584 1089536 57352 1105920 3553218318 52
#|24584 1114114 26632 1116162 1242317417 46
#|24584 1196032 28680 1196064 1222325931 50
#|24584 1573888 28680 1573952 984608078 52
#|24584 3145730 26632 3276802 4163872942 52
#|24704 155648 8413312 8544256 4141374287 50
#|24832 4194338 90368 4210722 1253595150 52
#|25088 164096 549376 164097 655936644 52
#|28672 32774 28674 1081350 2737213091 46
#|28672 5242882 28928 5243906 2052647945 48
#|32808 2129936 32812 2131984 2278492506 52
#|32836 1048600 32838 5242904 3487336894 52
#|32834 2131968 36930 6326272 2349790103 50
#|32900 1314816 32901 3411968 254667645 52
#|32928 16424 32936 16440 1296739753 52
#|32928 8392705 49312 8392721 1552744742 46
#|33026 2082 33090 4196386 3189015119 52
#|33026 1050640 34050 1067024 1656329623 50
#|33026 1572872 164098 1574920 777832144 50
#|33026 2097155 33030 2113539 2836116318 52
#|33026 2097282 41218 2097286 2211135672 52
#|33026 2099202 8421634 2099203 1939718880 52
#|33026 2105345 8421634 2105409 1167799084 50
#|33026 2129922 41218 2134018 1589699959 48
#|33026 2131968 164098 2136064 2949891413 50
#|33026 2146304 164098 2154496 3410028272 52
#|33026 3145760 1081602 3407904 181549149 52
#|33026 3178496 34050 3182592 62762441 52
#|33032 1156 33033 2098308 95026294 52
#|33032 66688 33036 197760 1325153505 48
#|33032 67712 33096 68224 1895108537 50
#|33032 4259968 35080 4259976 378025586 50
#|33152 8394752 41344 8394880 2468267270 52
#|33152 8527872 33154 8544256 937957736 50
#|33152 14680064 37248 14684160 1819356823 50
#|33281 18433 49665 280577 2186476940 52
#|33281 19456 35329 19464 474464725 50
#|33281 82944 49665 115712 355088754 50
#|33281 83968 35329 84480 1315256836 50
#|33281 525376 295425 656448 1630974729 52
#|33284 525376 35332 525392 4153039347 52
#|33284 2097169 98820 2113553 1862495802 44
#|33344 4106 49728 4198410 2629260130 52
#|33344 9280 2130496 2106432 2246491487 52
#|33344 12290 49728 12802 2015196376 50
#|33344 33920 37440 8422528 4174172447 50
#|33344 36865 37440 4231169 3974455307 50
#|33344 37888 37440 39936 3834668897 52
#|33344 41984 34368 8430592 3150535487 50
#|33344 1053184 34368 1054208 1226433556 52
#|33344 1064968 34368 9453576 3373183523 52
#|33344 1085440 49728 3182592 4141739409 50
#|33344 1089536 49728 1091584 1710445661 50
#|33344 2129936 37440 2129968 3895066909 52
#|33344 2130944 164416 2130946 1929550033 50
#|33408 4194338 41600 4210722 3183199458 50
#|33794 525316 33858 527364 1877728756 50
#|33796 6145 558084 7169 759395380 50
#|33800 6145 34312 71681 3060607135 52
#|33856 204800 4228160 204804 2031105169 50
#|34048 204800 50432 206848 1019160847 50
#|34304 19456 34308 19712 393759459 52
#|34304 4259842 34312 4259843 285013080 50
#|34824 204800 100360 204802 1817161440 50
#|34848 82048 43040 82080 4153023361 44
#|34848 163904 34912 163936 1781250291 50
#|34848 525376 34856 2622528 4063185659 50
#|34848 1130496 34850 1134592 1866120462 52
#|36866 32774 2134018 33798 890493257 48
#|36866 525376 45058 1573952 4188547114 52
#|36872 9280 2134024 9288 1964606510 50
#|36872 1064968 36873 1065480 2590128771 52
#|36872 8389636 38920 8389892 4019210679 46
#|36928 8421380 36930 8429572 834294848 52
#|36992 32774 561280 32838 2443096466 52
#|36992 532484 37504 2629636 859202830 44
#|37120 1053184 38144 1054208 1717540984 48
#|37888 1053184 38144 1054208 1888734868 52
#|37888 2130176 37920 2654464 208170418 52
#|38912 32774 39936 36870 978747643 52
#|40962 38 41474 1048614 18609621 48
#|40962 42 41090 554 3752210272 48
#|40962 2082 43010 2594 2507402680 52
#|40962 1049216 41026 1049218 414102252 50
#|40968 2105345 565256 2105601 3423888773 52
#|41024 1572872 45120 3670024 2358518302 50
#|41024 2105345 45120 3153921 1258108822 52
#|43008 32774 43264 40966 2617120004 46
#|43008 2105345 44032 3153921 569936842 48
#|45056 532484 45568 532996 1193532102 50
#|49154 6176 49218 2103328 1188345754 52
#|49154 1572880 2146306 1572912 3353665611 42
#|49184 163904 50208 229440 842267144 50
#|49184 4194338 49248 4227106 1815652603 46
#|49216 4640 49344 4704 3091723718 52
#|49216 90112 49220 94208 4188119622 52
#|49216 163904 57408 163936 1827165591 48
#|49216 4194338 49472 4227106 54456103 50
#|49216 8423424 57408 8439808 3062696983 46
#|49280 8421377 49344 8945665 379194021 48
#|57344 1572872 581632 3670024 1798853326 50
#|57344 2129936 57856 2129968 1729422973 46
#|65541 212992 8454149 475136 2274780943 52
#|65541 294916 65543 360452 2501658896 48
#|65541 1311232 327685 1376768 2494648665 50
#|65548 1048600 589836 1048601 2867815152 46
#|65548 2097169 98316 2097177 3293239093 50
#|65548 4259968 1114124 4259984 359756979 40
#|65554 1311232 65682 1442304 3470918770 50
#|65560 294916 1114136 360452 2728356620 44
#|65608 294916 196680 294917 1107989916 52
#|65616 44 65620 60 2209094005 50
#|65616 131152 66128 655440 2572932500 52
#|65616 4194340 4259920 4456484 3743243721 52
#|65616 4194344 65624 4456488 920615145 52
#|65616 4325408 65648 4341792 361244562 50
#|65666 8390657 4259970 8521729 2280526581 50
#|65665 33040 66177 557328 470126744 52
#|65665 295168 65681 360704 392376739 50
#|65696 532496 65712 565264 1171160180 52
#|65728 16424 327872 8405032 3905943803 52
#|65728 16432 65744 1065008 589765761 50
#|65728 16464 4260032 1065040 2409336525 52
#|65728 17536 327872 17538 3720880896 52
#|65728 20482 65760 20738 874436931 44
#|65728 20992 65760 545280 585117033 50
#|65728 82048 82112 86144 2351349294 52
#|65728 2113552 65760 2113616 4221223142 52
#|65728 8392705 66240 12587009 863317643 52
#|65728 8421380 65736 8421444 2459366354 50
#|65794 164096 8454402 166144 2537194169 50
#|65794 8390657 65798 8390665 3270826694 52
#|65793 164096 65825 229632 2507111803 52
#|65796 294916 65798 295172 903821801 50
#|65796 1048600 65798 1048604 1952386633 52
#|65796 6291712 8454404 6357248 3557131017 46
#|65800 4259968 73992 4276352 2695427611 52
#|65824 1048600 65952 9437208 2379435203 52
#|65824 4259968 8454432 4264064 28608978 52
#|65856 44 328000 131116 4292942684 50
#|65856 1048600 65872 1114136 1283132515 52
#|66052 1311232 2163204 1344000 2923061252 52
#|66052 2097169 1114628 2097425 3775538247 52
#|66049 164096 590337 166144 1292600393 50
#|66049 212992 66177 212993 4139376624 52
#|66049 1311232 98817 1442304 1899901198 48
#|66064 8390657 68112 8391169 2324956745 50
#|66304 8209 8454912 9233 1556681884 50
#|66562 1180160 328706 9568768 488618603 52
#|66568 294916 82952 360452 1388839976 52
#|66576 266752 67088 266768 2274795314 48
#|66576 4194592 4260880 4194608 1668027925 50
#|66592 294916 66720 294917 184340904 52
#|66688 16656 4260992 16720 3075759506 52
#|66688 33040 67200 33168 539158395 52
#|66688 295168 328832 360704 492284179 50
#|66816 294916 1115392 294917 1579574748 50
#|67072 164096 329216 164608 2785243552 50
#|67586 1311232 4261890 1311233 1046015244 50
#|67585 294916 198657 1343492 3774664473 50
#|67585 1311232 329729 1376768 1897295925 50
#|67592 1048600 2164744 1114136 1306686091 52
#|67600 4194592 198672 12583200 996346559 46
#|67648 32773 67680 98309 2018730079 50
#|67648 1048600 8456256 1049112 2114697376 52
#|68096 1311232 68160 1344000 2021323988 52
#|68608 6145 1117184 71681 476573635 50
#|73730 524804 2170882 524932 1387292751 50
#|73729 33536 8462337 33664 2505120244 48
#|73729 164096 73737 164100 2821482661 50
#|73729 8390657 8462337 8521729 3587691849 52
#|73744 2336 74000 2352 330980079 48
#|73744 2592 74256 264736 3372381609 52
#|73744 8390657 8462352 8407041 1489548787 52
#|73792 49216 90176 50240 2419881211 52
#|73792 53248 90176 53250 2404300933 46
#|73792 90112 1122368 90144 3989961325 52
#|73792 163904 90176 229440 1716079760 52
#|73792 1064992 106560 1065056 1429472942 50
#|73792 1572872 90176 1638408 2811815443 52
#|73792 2115584 90176 2639872 4189921281 52
#|73792 2129924 73794 2130948 2714770925 52
#|73792 2129984 8462400 2130112 2888602720 50
#|73792 4227104 73794 4292640 3901006615 52
#|73792 5251072 106560 5251076 831009181 46
#|73792 5259264 1122368 5267456 4247180514 52
#|73792 6307840 90176 6311936 2230426267 50
#|73792 6324224 4268096 6324352 4009090587 52
#|73984 164096 336128 180480 3920174466 52
#|73984 8390657 73992 8521729 2339998125 52
#|74240 524291 2171392 786435 4275997893 50
#|74240 1180160 90624 1180192 2660367 52
#|74752 1114624 74754 1122816 3638200086 48
#|81928 1048600 81929 1048601 3002318160 50
#|81984 33088 82240 4227392 178675679 46
#|82176 1081856 82240 1081858 3393799417 50
#|98305 294916 98307 294948 1077987111 50
#|98305 4194338 622593 5242914 1948120534 48
#|98308 525376 229380 2622528 1832329055 44
#|98308 1048600 98820 1048664 1637184410 52
#|98336 82048 98340 82080 2778236761 50
#|98368 163904 98624 229440 3019141712 52
#|98368 8421380 98624 8425476 1306500691 48
#|98432 1572880 2195584 1572881 264179580 50
#|98560 165888 2195712 165904 2144722298 48
#|98560 1050112 98561 1181184 3815954132 52
#|98816 164096 98880 164100 1038624217 50
#|98816 1311232 98817 1442304 3365659282 42
#|99328 6145 99584 71681 1575756511 52
#|99328 1130496 1147904 1163264 2962727443 52
#|100352 1114624 100864 5308928 982084547 48
#|131089 524312 131345 524344 2671301857 48
#|131092 131392 131604 393536 2901835316 50
#|131077 2097169 135173 10485777 1408300751 52
#|131096 262150 131160 263174 3380527060 52
#|131081 524312 132105 786456 2871823906 50
#|131106 10485761 131170 11534337 2373559222 50
#|131105 524308 131109 524340 4144723165 52
#|131105 589840 655393 589872 390460093 52
#|131120 2088 196656 264232 3845792133 50
#|131120 131392 196656 131400 3230524765 46
#|131138 2130176 4325442 2134272 2439019325 52
#|131140 1048600 1179716 5242904 4266671482 48
#|131202 65666 655490 2162818 435278878 52
#|131202 1049216 2228354 1573504 939532605 52
#|131201 787456 655489 1836032 790903426 52
#|131204 2359552 131220 2375936 3777603091 50
#|131208 2097424 132232 2101520 1041696714 52
#|131208 2162944 4325512 2162946 552201049 52
#|131216 147464 393360 147480 1677754334 50
#|131216 262154 135312 786442 1410401564 46
#|131216 262150 4325520 393222 196675832 52
#|131264 8216 131272 8217 3250834740 48
#|131264 8328 135360 4202632 4146742139 50
#|131264 139328 131280 1187904 1496664393 52
#|131264 266242 131280 266370 2002248279 50
#|131264 1048712 131268 1048714 169241184 52
#|131264 2105360 131280 2109456 3572145006 52
#|131264 4194434 132288 4194438 1079909592 50
#|131264 8392712 2228416 8409096 1513114760 50
#|131264 8396816 2228416 8400912 1033562286 48
#|131264 8397824 164032 8397828 328747045 52
#|131344 131392 131408 393536 2664149576 52
#|131329 1664 132353 1920 304495743 48
#|131329 164096 131345 164608 1834721620 50
#|131330 2130176 131842 2654464 3545282074 44
#|131336 4259968 132360 4259972 3068657281 50
#|131360 148 131424 180 3887480905 52
#|131360 268 393504 4364 4053309293 52
#|131360 276 131368 1300 3157841200 52
#|131360 1156 131368 5252 3041212553 52
#|131360 65548 196896 66572 3883664957 50
#|131360 65576 131368 81960 2713953607 52
#|131360 65796 131368 66308 3130058811 48
#|131360 65920 131361 66432 2910938259 50
#|131360 131456 131368 131472 2166919130 48
#|131360 327688 131361 1376264 2139017314 50
#|131360 2162692 196896 3211268 332745071 48
#|131360 2162944 393504 6357248 1241451791 52
#|131360 2170880 131364 2170882 3628293324 44
#|131360 4194324 131424 4202516 1799319356 50
#|131360 4259848 131368 4263944 3031349647 50
#|131360 4259968 139552 4260480 3892309577 52
#|131360 8388868 131364 8913156 4154062221 50
#|131392 4259968 131520 4259984 1392551007 46
#|131392 8389636 135488 8389892 3285520755 52
#|131648 14 132672 4110 2877130867 52
#|131648 140288 131904 142336 2406279113 52
#|131648 4194314 164416 4456458 1578660622 52
#|131840 18440 1180416 83976 901688288 46
#|132097 6145 132099 7169 3476124796 42
#|132097 525316 132099 527364 3400446364 50
#|132104 6145 132136 6161 637370702 52
#|132160 525316 132288 656388 1142902940 50
#|132224 6145 197760 6161 3742302086 52
#|132352 204800 132360 206848 3618288715 52
#|132352 525316 132356 656388 4059426524 46
#|133122 65666 4327426 66690 352793380 52
#|133122 262150 165890 4456454 1276658231 52
#|133122 10485761 133138 11534337 1168287298 46
#|133128 2097169 165896 3145745 2688705754 50
#|133184 4194310 133186 4198406 2301358351 52
#|133184 4194314 134208 4198410 878684983 52
#|133376 204800 149760 204816 3912781706 48
#|134144 525316 134146 590852 4177789507 44
#|134144 4259842 1182720 4390914 843361125 48
#|135170 65666 151554 196738 1263603656 50
#|135170 663552 4329474 663584 268141671 50
#|135170 2129922 2232322 2138114 195030512 52
#|135170 2130176 151554 2134272 776621993 50
#|135169 525568 137217 526080 247130487 52
#|135172 1114120 151556 1114121 2244633720 52
#|135176 6291712 167944 6291840 1329947524 52
#|135184 1048712 135312 1052808 750367901 46
#|135200 266272 4329504 266400 1277070927 46
#|135200 1053184 135216 1053200 3388788170 52
#|135200 2102272 1183776 10490880 903421535 50
#|135296 2130176 397440 2138368 3730720134 50
#|135424 4194314 135936 4202506 199168832 48
#|135680 1664 659968 1920 2898221811 52
#|137216 32774 137232 163846 944787945 52
#|139296 82048 2236448 606336 971609853 52
#|139296 1572872 1187872 1574920 2458802080 48
#|139296 2097155 401440 2099203 1737861352 52
#|139392 663552 140416 664064 667230414 44
#|139392 2130176 663680 2146560 3475793347 52
#|139392 4194434 4333696 4194690 2010291711 46
#|143360 533504 667648 1582080 908533978 52
#|143360 2130176 4337664 2138368 4086656130 50
#|147472 4456450 1196048 4456451 555487236 48
#|147458 1572880 149506 1605648 1134236864 50
#|147460 2098177 212996 2100225 1583227444 52
#|147460 6291457 148484 7340033 3067603114 52
#|147464 2098177 213000 2098241 2635311638 50
#|147464 6292480 180232 6325248 3385363375 50
#|147488 33312 671776 4227616 1729068707 52
#|147488 73760 671776 1122336 1070733526 52
#|147488 81952 147492 82208 2096111043 52
#|147488 81984 180256 4276288 2785453775 40
#|147488 82048 148512 82112 2918119190 50
#|147488 163904 213024 229440 3299315552 52
#|147488 589888 147496 720960 3360408549 52
#|147488 1114240 671776 1116288 3301455473 52
#|147488 1130496 2244640 1130504 2904514068 50
#|147488 4194338 151584 4456482 1842898269 52
#|147488 4259872 147504 4390944 959034453 52
#|147584 38 147840 166 2557037858 52
#|147584 2082 155776 10274 766274189 50
#|147584 6146 671872 4200450 3214728203 52
#|147584 8225 155776 8737 3121330241 48
#|147584 8480 147586 8992 2181031228 52
#|147584 34818 155776 559106 2959838091 52
#|147584 65666 155776 66690 2050122220 52
#|147584 294914 2244736 294915 628968828 52
#|147584 295040 151680 4489344 78752411 50
#|147584 524322 151680 524330 1964721721 52
#|147584 524546 151680 524550 931509421 50
#|147584 524545 2244736 532737 4268575170 52
#|147584 533504 671872 549888 2543299831 48
#|147584 589826 147586 589890 3452981042 52
#|147584 663552 180352 663584 1291177203 52
#|147584 1064962 151680 1064970 2196620136 46
#|147584 2097155 151680 2162691 734098640 52
#|147584 2099202 147586 2230274 3158025706 48
#|147584 2113538 180352 2117634 1472832955 52
#|147584 2629632 2244736 2629636 2600066233 52
#|147584 8913920 2244736 8930304 1954547299 52
#|147712 1538 149760 3586 3063981316 50
#|147712 3073 148736 3585 1694917433 52
#|147712 3328 147728 527616 2638018390 50
#|147712 3584 148224 7680 923649833 46
#|147712 6145 2244864 6177 117750999 52
#|147712 8712 147728 8714 3840097536 44
#|147712 33793 151808 33809 1314782413 52
#|147712 66561 148736 82945 4284225403 52
#|147712 132608 180480 132672 140957570 52
#|147712 134144 149760 1182720 3425633001 44
#|147712 140288 148736 8528896 81427091 48
#|147712 141312 149760 141568 1049202929 50
#|147712 204800 147728 4399104 1187133527 52
#|147712 656384 148736 9044992 2072514359 52
#|147712 787456 147840 787472 4110963747 52
#|147712 4194307 147728 4194311 3972432660 52
#|147712 4196353 4342016 5244929 4084692610 52
#|147712 4196608 148736 4196616 3951492962 50
#|147712 4197376 4342016 4230144 3149610488 50
#|147712 4202498 149760 12591106 3853299623 48
#|147712 4202497 149760 4206593 1427928966 50
#|147712 4229120 148736 4229632 921082518 52
#|147712 4260864 149760 4293632 3188120636 52
#|147712 4325378 149760 4587522 3188709861 52
#|147712 4326400 147840 4326464 2996574194 52
#|147712 4333568 147728 5382144 2931194001 52
#|147968 132160 213504 140352 870306557 52
#|148480 82944 148484 115712 1778555610 46
#|148480 525316 148512 656388 3481976792 52
#|148480 1115136 148736 1115140 863052170 52
#|149504 4259842 2246656 4268034 3902184872 52
#|151552 525376 153600 2622528 2049534059 50
#|155648 1572872 157696 1835016 3814642845 50
#|163844 2098177 163876 3146753 1514687146 52
#|163968 2129936 168064 2138128 2828410520 52
#|164096 525316 164097 525332 387563197 52
#|165888 525316 169984 590852 2346024139 50
#|172032 1572872 172288 1835016 141683493 50
#|196610 212992 1245186 213504 1569383068 50
#|196610 663552 720898 663680 1408205572 50
#|196616 294916 2293768 294917 2784734244 46
#|196640 2097169 196641 2359313 1347384621 52
#|196672 13 197184 8388621 3507769487 52
#|196672 76 196676 92 1956755522 52
#|196672 32773 196680 32775 1936012380 52
#|196672 65546 196676 66570 1250011241 48
#|196672 66052 197184 68100 3704220498 52
#|196672 1048600 198720 1064984 289231518 52
#|196672 1049092 4390976 1049124 4082998383 52
#|196672 1052676 196676 1052708 4120741791 50
#|196672 1310724 196680 1343492 1007879995 52
#|196672 2097157 1245248 2105349 3101091137 52
#|196672 4198404 196680 4198532 2883334420 50
#|196672 5242888 196680 5251080 624332442 52
#|196672 6291712 1245248 6295808 1567216494 52
#|196672 8388613 196674 8392709 482588886 52
#|196736 2084 458880 2085 4262733960 48
#|196736 2096 229504 2099248 1847809834 52
#|196736 262408 2293888 262920 1032981688 52
#|196736 264194 2293888 8652802 2071417655 50
#|196736 264193 197760 268289 2935854474 52
#|196736 264208 197760 265232 1190600501 50
#|196736 268288 213120 8656896 513219371 52
#|196736 458752 197760 458754 1524350832 52
#|196736 524312 196737 532504 881831756 52
#|196736 524560 4391040 524561 2543173356 52
#|196736 526344 196737 1574920 2426747373 52
#|196736 526352 197760 530448 3733222974 52
#|196736 532496 197760 536592 276329634 52
#|196736 591872 196737 722944 1563584733 52
#|196736 786436 2293888 786468 1567412595 52
#|196736 786440 196737 851976 2729474684 52
#|196736 786448 196752 819216 3547534328 52
#|197632 6145 198144 4200449 3247969474 50
#|198656 204800 4392960 204816 1748852726 48
#|262162 2088 8650770 2216 924130816 46
#|262164 131392 262196 393536 1954150184 50
#|262150 655424 262278 655426 3380946757 50
#|262150 2097440 263174 2097456 553485291 48
#|262156 131392 2359308 4325696 4189288174 48
#|262156 262150 262188 393222 130591820 46
#|262178 524368 264226 525392 431628365 52
#|262178 2097440 8650786 2097568 3367765588 52
#|262177 524308 327713 524436 4185442563 52
#|262177 589840 262181 589872 14049985 48
#|262180 82048 262196 82112 3510241130 42
#|262210 82048 263234 86144 2543935302 52
#|262212 1048600 262724 3145752 891336573 52
#|262212 4259968 327748 4259984 2439046743 52
#|262216 4259968 262728 4259976 2245927574 48
#|262240 8421380 262248 8421444 3050051834 46
#|262273 524312 786561 525336 3366164093 52
#|262276 131392 262284 393536 1186532540 48
#|262288 4194592 262544 4456736 4011902313 52
#|262416 266752 2359568 267776 3672801102 42
#|262432 644 262496 676 709110591 48
#|262432 33028 262436 33540 3418990875 52
#|262432 4259968 2359584 4259976 1599976670 52
#|262464 8389636 264512 12583940 4070078567 50
#|262658 164096 4456962 164608 666446416 52
#|262658 655424 262722 655426 2734591717 50
#|262664 1664 262665 1920 3830059551 52
#|262664 18440 393736 18696 2751090329 52
#|262720 265 328256 8457 1172281338 44
#|262720 524 262976 525 1565497152 50
#|262720 644 262736 8836 371716169 50
#|262720 648 262728 680 2486751447 50
#|262720 1664 328256 3712 3646576708 50
#|262720 4108 2359872 1052684 320872677 52
#|262720 16904 262976 16936 3393267541 50
#|262720 131336 328256 655624 2805088304 46
#|262720 524420 262976 2621572 2111356750 44
#|262720 4194568 262724 4198664 3454430213 46
#|262720 8388620 328256 9437196 978726167 52
#|262720 8388872 262976 8392968 153534473 52
#|262720 8389124 263744 8389156 436839697 52
#|262720 8389636 328256 8389644 2278376869 52
#|262720 12582920 266816 12582952 2050569793 52
#|263176 4259968 295944 4391040 945445197 50
#|263184 4194592 263192 4194608 3466311517 52
#|263296 266752 296064 4461056 1186478099 52
#|264196 525316 264260 527364 312840328 46
#|264704 2088 264706 2092 3168668990 48
#|265216 525316 265728 590852 3031565563 50
#|266242 2130176 2363394 2138368 3316679262 46
#|266241 65794 266753 65858 3779228498 52
#|266241 525568 266497 787712 548278329 50
#|266244 1033 266308 1035 3377874540 46
#|266244 65548 397316 65580 3959195305 52
#|266244 65672 266308 82056 2111956436 52
#|266244 66568 266252 66584 834721131 52
#|266244 67592 266756 591880 2875688278 50
#|266244 133128 2363396 133640 1815010362 52
#|266244 1114120 266308 1638408 3539032606 52
#|266244 2097176 266500 2359320 2691837358 52
#|266244 2098184 266500 2622472 2220746086 52
#|266244 2162692 2363396 2162756 1175382302 50
#|266244 2162944 266500 2425088 751921161 52
#|266244 6291464 266252 6299656 3635953064 50
#|266244 6291712 266245 6291713 3919149816 50
#|266244 6356992 2363396 6357024 1359024745 52
#|266244 8389636 790532 12583940 1588967627 52
#|266248 6291712 266249 6291720 3961058126 52
#|266272 4162 1314848 528450 3581414216 50
#|266272 20482 266336 53250 2241931254 46
#|266272 24640 267296 24641 335651088 50
#|266272 36868 266336 37892 2379649879 48
#|266496 18440 2363648 18952 3078409626 44
#|266496 33152 267520 8421760 4065552383 52
#|266752 1664 266880 1920 221975883 50
#|266752 18440 266756 18952 1987227810 52
#|270352 2592 401424 2593 2723835576 52
#|270338 262178 2367490 786466 3040773500 52
#|270338 1049216 274434 1081984 2989138710 50
#|270400 8257 274496 41025 2515815704 52
#|270400 8512 272448 24896 3615158635 52
#|270400 12544 272448 4206848 3140721898 50
#|270400 32774 271424 33798 3530435417 52
#|270592 1664 1319168 1920 4239088995 50
#|270848 524552 336384 524568 3951302257 52
#|272384 262150 272448 262158 2369127948 52
#|294914 2097440 294915 2228512 4014475112 52
#|294913 264224 294945 264240 2520438207 52
#|294913 525316 295169 656388 1180819304 52
#|294913 527360 819201 527872 2206450169 50
#|294916 1114240 819204 1115264 3861253012 50
#|294916 6291488 295940 6357024 3555921932 52
#|294944 4259872 295072 4259876 53316193 50
#|294976 1092 294984 1604 3408167884 52
#|294976 1216 303168 17600 1800034399 52
#|294976 8260 294980 8396868 2558188175 52
#|294976 32836 295232 32852 4226146190 52
#|294976 1052736 1343552 1053760 1047444700 46
#|294976 1314816 819264 1314820 1608190813 52
#|294976 2097220 294980 10485828 1353402695 52
#|294976 6291488 297024 6291492 3883385208 52
#|294976 11534336 295232 11665408 2927566784 46
#|295168 66688 296192 66944 2396343928 50
#|295168 67712 1343744 2164864 3443440919 52
#|295168 2099216 296192 2115600 802999507 52
#|295424 1538 297472 1794 200214195 42
#|295424 3074 426496 4197378 3654985619 46
#|295424 131586 4489728 131590 2799835572 52
#|295424 133632 297472 133664 1119653211 52
#|295424 134144 296448 166912 3695292150 50
#|295424 264224 303616 268320 836588778 52
#|295424 264704 295425 264832 1549705624 52
#|295424 265216 4489728 269312 2697813366 52
#|295424 329728 426496 330240 3742582565 52
#|295424 525316 295425 525318 4104838440 52
#|295424 526344 1344000 526376 963221283 50
#|295424 527360 297472 543744 2566493899 52
#|295424 530432 4489728 531456 2170612891 52
#|295424 590080 295428 590144 2086191990 50
#|295424 590848 295428 607232 3951788887 52
#|295424 591872 303616 608256 1848282823 52
#|295424 1049602 295425 1049666 1275072026 50
#|295424 1116160 296448 5310464 465308231 44
#|295424 2100224 426496 2108416 1087514202 46
#|295936 525316 295944 656388 2667076592 52
#|295936 4259842 295938 4259874 965428981 52
#|296960 204800 296962 204802 2301089652 52
#|303104 6176 304128 2103328 763924162 52
#|327688 4259968 328712 4260224 814211044 52
#|327744 44 327752 2092 3697690444 52
#|327744 4194340 327872 4202532 801339606 52
#|328192 8390657 4522496 8391169 496823933 48
#|328704 1311232 328736 9699840 3248480807 50
#|335872 800 466944 801 334049388 52
#|335872 2592 335874 264736 2065669341 50
#|393232 2088 393240 264232 1224857061 48
#|393232 131392 393264 393536 1150672712 46
#|393232 524312 917520 786456 3674387230 52
#|393218 525316 458754 525318 2762440620 52
#|393218 663552 393250 663553 3933779892 46
#|393248 524308 393264 524309 1112776500 52
#|393248 589840 393250 589841 1734687720 52
#|394240 525316 4588544 527364 2993228488 52
#|395264 2088 403456 4196392 1974122075 48
#|395264 262150 395520 393222 3935045408 50
#|395264 525316 2492416 527364 2786080336 46
#|397312 525320 397568 656392 4160558996 50
#|401408 2082 434176 1050658 1423415229 50
#|425984 525316 950272 527364 2815661092 50
#|524306 266272 524310 266400 1089220371 52
#|524306 10485761 526354 10485763 2193322728 52
#|524305 212992 540689 475136 299199607 48
#|524294 41 524326 8388649 966687143 50
#|524294 2097169 525318 2097173 113058468 52
#|524297 294916 526345 294932 4250208386 48
#|524297 2097169 524809 2097173 2575459836 52
#|524300 294916 1572876 294917 123532896 52
#|524300 2097169 528396 2097173 313251648 52
#|524322 655424 8912930 655426 507365605 52
#|524321 212992 2621473 212993 2170002744 52
#|524354 18464 557122 18465 90223368 46
#|524354 82048 526402 2179200 347177410 52
#|524360 4116 589896 4628 2739920260 52
#|524360 4240 525384 8392848 1881002795 48
#|524360 16576 4718664 16592 2355101690 46
#|524360 2117632 2621512 2150400 3885414318 48
#|524360 8392705 557128 8392769 1480237912 52
#|524360 8421380 524488 9469956 3756796547 52
#|524384 4132 525408 36900 1758185094 52
#|524384 4384 526432 4385 2678510928 48
#|524384 8272 786528 24656 2724472939 48
#|524384 266272 525408 266400 3360070911 50
#|524384 524368 655456 8912976 414738191 46
#|524384 4198432 655456 4206624 2466745253 50
#|524384 8421380 655456 8429572 3690747296 52
#|524418 8912900 524930 8913028 2259448431 48
#|524417 18560 524929 51328 370504566 52
#|524432 704 524434 8896 870184469 52
#|524432 266242 786576 8654850 4213688051 48
#|524448 524360 532640 8912968 2442385943 52
#|524480 704 786624 8389312 675280355 50
#|524802 655424 8913410 655936 174861210 52
#|524802 10485761 2621954 11010049 2986237845 46
#|524804 212992 524812 213000 1704085093 50
#|524808 18440 524812 18441 78089520 52
#|524808 8389636 533000 12583940 1946384027 46
#|524864 16424 8913472 16440 696342697 52
#|524864 16514 524866 18562 2918968625 52
#|524864 20482 541248 20738 1411883787 50
#|524864 28672 8913472 28674 4048462273 48
#|524864 53248 528960 2150400 2112979426 50
#|524864 90112 787008 2187264 4224429058 52
#|524864 278656 541248 278664 1481333784 52
#|524864 295040 524866 296064 648243222 52
#|524864 4227200 524992 4229248 1989150544 52
#|524864 8388674 2622016 9437250 756167313 46
#|524864 8392706 8913472 8654850 2077056235 50
#|524864 8405120 541248 12599424 2122609763 52
#|524864 8409088 8913472 8409089 533369172 48
#|524864 8421377 2622016 8437761 145366916 52
#|524864 8650784 524992 8650792 4407038 48
#|524864 8683520 2622016 8683522 3728578224 52
#|524864 8913920 524992 8914432 1802511257 52
#|524864 10486784 541248 10494976 3639012438 46
#|524864 12599296 2622016 12599297 104791824 52
#|524864 12615680 525888 12746752 2513638953 52
#|525316 69633 8913924 70657 2738872566 48
#|525316 294916 525348 360452 3622412276 50
#|525316 2097169 541700 2162705 704741504 52
#|525320 69633 525336 70657 3363746190 52
#|525320 266241 590856 267265 3470603802 50
#|525320 331776 525352 348160 1119823748 52
#|525344 266272 541728 8654880 2547004991 50
#|525376 8421380 4719680 9469956 1981046363 52
#|525824 769 525825 525057 676941069 48
#|525824 65793 591360 196865 3771650816 52
#|525824 70144 525825 4264448 4101973331 50
#|525824 98560 525832 622848 2695448662 52
#|525824 131329 4720128 132353 1473862132 44
#|525824 196609 525832 212993 2706149132 52
#|525824 262401 525828 264449 3444101057 52
#|525824 262657 525825 786945 754696701 44
#|525824 295424 4720128 295426 261056964 52
#|525824 327712 525825 327716 1619999317 44
#|525824 328192 591360 852480 2415766365 50
#|525824 344064 591360 348160 1872843234 50
#|525824 540673 525828 544769 2567665997 50
#|525824 2097409 591360 2097417 4270918525 52
#|526338 38 8914946 32806 772640754 50
#|526337 212992 526345 213504 3708252880 52
#|526337 1311232 657409 1442304 1345617358 48
#|526344 65545 526348 65801 2236062761 52
#|526344 65541 591880 65605 994100846 52
#|526344 81928 534536 81960 158211121 52
#|526344 327688 526348 329736 2405271571 52
#|526344 525316 559112 2622468 3740974162 52
#|526344 1048585 657416 1048601 3627494737 50
#|526344 1114120 526360 1114122 3596059681 52
#|526344 1114113 526345 1146881 4253047555 50
#|526344 2097157 526856 6291461 1264044526 52
#|526344 2097172 526348 2097236 3494192966 52
#|526344 2162689 559112 2179073 819977768 52
#|526344 2162704 526348 2164752 2815171914 52
#|526344 2359297 526348 2360321 2943141042 48
#|526344 2424832 526376 2424834 930426336 52
#|526344 3211264 657416 3211268 2116216274 46
#|526344 6356992 526856 6619136 369545518 52
#|526352 262240 526356 262244 2352182977 50
#|526400 33088 1574976 33089 250982532 50
#|526400 524356 526432 524358 2376201085 50
#|526400 524608 788544 590144 2344703505 50
#|528388 524608 561156 8913216 3695443583 52
#|528400 704 528528 262848 221720900 50
#|528416 6291488 659488 6324256 3883276495 52
#|528448 8768 790592 41536 3165241988 46
#|528448 1064968 659520 1073160 3256266090 50
#|528512 704 529024 262848 638305784 44
#|528512 266242 659584 266370 1612728435 50
#|529408 8421380 529440 8425476 857408119 52
#|530432 32774 563200 33798 3219415349 50
#|532482 1049216 533506 9437824 880193663 52
#|532482 8913920 533506 8914432 4066393325 44
#|532488 704 532520 712 2339336521 52
#|532488 1048712 532616 1114248 2359887091 52
#|532488 1049216 532520 1081984 2769336750 44
#|532488 2097440 532616 2621728 836413858 46
#|532488 2099216 536584 2099248 1931402643 52
#|532488 2105360 2629640 2106384 2036047313 52
#|532488 2621568 1581064 2621576 906289249 48
#|532488 3153920 1581064 3153928 998361878 50
#|532488 8388800 1581064 8405184 344923039 50
#|532488 8912900 532520 8921092 3314799620 52
#|532488 9439232 536584 9570304 1618320452 52
#|532488 10485764 565256 10493956 3315163640 52
#|532608 18560 565376 4212864 110708734 52
#|532608 266242 532610 266370 304370043 52
#|532992 131586 533120 131650 2004829958 52
#|532992 524928 664064 557696 3263583739 50
#|532992 1049216 537088 1049218 1688878464 52
#|532992 8913920 535040 8930304 85153327 50
#|533504 32928 533506 41120 1557121746 46
#|533504 524864 664576 528960 447766362 46
#|533504 589856 533520 720928 3691771833 52
#|534528 532484 567296 532740 4278883589 52
#|534528 1049216 4728832 1049224 1918610185 52
#|536576 532484 537088 1581060 1557594861 52
#|540676 10485761 4734980 11534337 2091283726 52
#|540800 704 548992 262848 645003560 38
#|540800 18560 540832 8407168 3403210607 48
#|540800 1572880 540804 1573904 211149461 52
#|541696 528385 541728 528449 3622725914 44
#|542720 2129921 608256 2130945 3697766478 50
#|544768 10485761 545792 10502145 2924728664 50
#|548864 18464 549376 542752 1180771568 52
#|548864 1572880 1597440 1572912 2399059299 50
#|557058 38 688130 524326 1705858508 52
#|557058 82048 8945666 82112 3435092930 52
#|557058 2097440 8945666 2097568 3711174676 46
#|557057 6291488 819201 6291552 897485990 48
#|557120 163904 557122 163936 774702723 50
#|557184 266242 4751488 282626 1100754702 52
#|558080 1114240 558081 1114272 3999786001 48
#|558080 1130496 558144 1163264 714845251 50
#|573440 6176 573568 530464 1181260940 52
#|589832 294916 589960 1343492 1064915097 52
#|589832 2097169 589896 2097425 3916412271 52
#|589832 4259968 8978440 4259972 2823155653 52
#|589832 8421380 720904 8421444 93466982 48
#|589840 131152 590864 2228304 17277346 52
#|589856 524368 1638432 528464 3035563638 50
#|589888 100 606272 108 1816484413 52
#|589888 65824 622656 4260128 2088199679 50
#|589888 82048 606272 86144 742964934 50
#|589888 163904 589890 1212480 3434634189 50
#|589888 524368 622656 524496 3006147412 52
#|589888 524384 589904 1572960 4208763526 50
#|589888 4194400 589904 6291552 3742149827 46
#|589888 8388673 622656 10485825 3761360735 48
#|589888 8421408 589904 8421409 1794218340 52
#|589952 704 589954 262848 3582100268 50
#|589952 8912900 4784256 9175044 739561534 50
#|590336 262178 592384 262242 4064460698 48
#|590336 8390657 8978944 8407041 3213914779 52
#|590848 33284 721920 33348 3818458754 50
#|598016 49 598018 16433 3875078598 50
#|598016 262178 598048 262242 1652726450 52
#|598016 526368 614400 526384 415323495 46
#|598016 1638400 860160 1638912 345398280 50
#|598016 10485761 1646592 10485763 320398056 52
#|622592 6176 623616 1054752 556603365 42
#|655364 2097169 2752516 2099217 1214599360 52
#|655368 2097169 655496 3145745 2322614602 52
#|655392 524360 671776 2621512 382906162 52
#|655424 8260 656448 8772 767057718 50
#|655424 266272 655552 2363424 46308213 48
#|655424 8421380 655440 8429572 1411010084 52
#|655872 262147 918016 2359299 386730178 52
#|655872 327682 655874 329730 1722454973 52
#|655872 1311232 672256 1376768 2538223713 48
#|657408 65539 722944 67587 1577304953 46
#|657408 327682 657416 328706 2898896824 52
#|663552 2082 4857856 4196386 2165775995 52
#|663552 65666 663584 66690 4145736232 46
#|663552 1572872 2760704 1835016 2927524041 50
#|663552 10485761 2760704 10485793 518886987 52
#|671744 1572880 2768896 1573904 528970673 52
#|688128 525316 704512 527364 3887610400 46
#|786448 4456480 786452 4456488 3146610614 52
#|786448 10485761 787472 10502145 2948636924 52
#|786433 524560 786465 524592 4285231083 44
#|786433 8912900 819201 9175044 4081977682 50
#|786464 266272 917536 8654880 1913766995 48
#|786464 524608 2883616 540992 1370702323 52
#|786496 82048 790592 82056 1298569032 52
#|786560 8912900 786564 9175044 1511570878 48
#|786944 262178 788992 327714 3753195475 52
#|786944 8912900 787968 8913028 2860820715 52
#|787456 524368 791552 524372 161627653 48
#|788480 1049216 788512 1049224 3528617089 50
#|790528 532484 791552 532740 993570365 48
#|790528 532496 790529 548880 2161355083 52
#|794624 1049216 827392 1049218 520099068 50
#|794624 8912900 827392 8914948 3588681150 50
#|851968 2084 983040 526372 3285216680 52
#|851968 8912900 5046272 8912901 3197458980 52
#|1048582 139328 1049094 8527936 1930806671 52
#|1048582 2097440 1048838 2228512 3275491316 52
#|1048581 1114240 1064965 1245312 2567411048 52
#|1048588 139328 1050636 1187904 3156344385 50
#|1048593 2084 1179665 34852 1731167658 50
#|1048593 2088 1114129 526376 852401446 52
#|1048593 2096 1179665 2608 2060876236 52
#|1048593 131081 3145745 147465 2949233948 46
#|1048593 131096 1114129 131224 3120191259 44
#|1048593 131108 3145745 139300 3253880525 52
#|1048593 131616 1310737 148000 1904831106 52
#|1048593 133136 1064977 141328 3113813393 52
#|1048593 133152 1179665 165920 2497490406 52
#|1048593 165888 1179665 1214464 3841843329 46
#|1048593 264196 1179665 1312772 1660814409 48
#|1048593 395264 1114129 8783872 1351884647 52
#|1048593 524312 1114129 524568 3781442680 52
#|1048593 526352 1114129 526360 3928767506 52
#|1048593 526368 1049617 526880 14925509 52
#|1048593 786436 1114129 786468 1184229063 52
#|1048593 1312768 1179665 1312772 1785017113 52
#|1048593 2228256 1114129 2293792 1766073032 48
#|1048600 1216 1114136 5312 2192647950 50
#|1048616 1216 1081384 1220 103355545 48
#|1048616 4384 1048620 20768 2952146850 50
#|1048624 4640 1050672 1053216 1428582166 52
#|1048642 1216 1056834 1220 2267674825 46
#|1048642 1314816 9437250 1314880 2226944378 48
#|1048705 139392 1056897 141440 1345701187 52
#|1048705 9437312 1048961 9439360 1958312801 52
#|1048712 1216 1052808 1472 1699572364 50
#|1048720 704 1049744 66240 3718350583 50
#|1048720 139328 1048752 2236480 324817102 50
#|1048720 8388740 3145872 8389252 1576869927 48
#|1048720 8394752 1048722 8395008 3771549399 52
#|1048720 8650760 1573008 8651016 3557783765 52
#|1048720 8912900 1049744 9043972 2850827253 52
#|1048720 10485761 1048976 11534337 3727253230 50
#|1048720 12583040 1048976 12615808 2577514736 48
#|1048720 14680064 1049232 14680128 2795744366 48
#|1048736 532496 1048740 8921104 1642551527 52
#|1048834 139328 9437442 2236480 901535950 50
#|1048840 4259968 1052936 4259972 3793339873 52
#|1048840 10485764 1048841 10485828 3737650910 48
#|1048848 8389124 1310992 8389125 617003136 50
#|1048848 8390660 9437456 8652804 551451979 48
#|1048864 8421380 1179936 8421636 1920979660 52
#|1048960 4194434 1048992 4194690 1397996835 52
#|1049092 1114120 1049100 1114121 481071672 52
#|1049092 2097169 1049094 3145745 1207034386 52
#|1049096 18440 9437704 18952 1502749902 52
#|1049104 8519684 3146256 8520196 2812807588 52
#|1049216 42 1114752 65578 967692499 52
#|1049344 8389636 1180416 12583940 1447166819 50
#|1049344 8519684 3146496 8519812 3788096726 52
#|1049601 34820 1049605 34821 484355340 50
#|1049616 8209 1311760 12305 2219410086 52
#|1049616 4194592 1049680 4194656 4200440222 50
#|1049632 1216 1051680 17600 2748957403 52
#|1049664 9280 1049668 13376 4026569154 50
#|1049728 4228 1049760 4244 1425712250 48
#|1049728 9344 1049792 42112 2534021612 52
#|1049728 12416 1053824 12672 3053840537 46
#|1049728 12544 1053824 4206848 744019462 46
#|1049728 37120 1049792 37184 3382562222 52
#|1049728 37376 1053824 37392 711719582 46
#|1049728 40964 1049760 40980 1215386162 52
#|1049728 40992 1049792 40996 167649217 52
#|1049728 1053184 1053824 1118720 1065495331 52
#|1049728 1056832 1049792 1056960 1999480120 52
#|1049728 2101312 1049792 2166848 3260572123 50
#|1049728 2105360 1049792 2109456 3848202114 48
#|1049728 4198402 1049760 4200450 56518960 52
#|1049728 4227200 1082496 4231296 1745430665 52
#|1049728 8394752 1049792 8394760 1579504597 52
#|1049728 8413184 1049792 8413216 2386097341 52
#|1049728 8429568 1049792 12623872 1971292475 52
#|1049728 9437186 1057920 9961474 418232085 52
#|1049856 204800 1049920 204802 4289511960 52
#|1050112 1154 1050240 263298 2868553545 52
#|1050112 1664 1050128 34432 107040511 52
#|1050112 10241 1181184 141313 1946112093 52
#|1050112 10244 1050368 8398852 643601999 52
#|1050112 75776 1050368 2172928 2645816231 50
#|1050112 132100 1181184 394244 2278630843 48
#|1050112 132608 1050368 394752 1009719525 52
#|1050112 134144 1050368 658432 1776290768 52
#|1050112 140288 1050128 140800 3645608128 52
#|1050112 141312 1082880 8529920 2568495791 52
#|1050112 197632 1052160 4391936 3922459487 52
#|1050112 525316 1058304 529412 2266852121 52
#|1050112 656384 9438720 656448 4018556258 52
#|1050112 1058816 1052160 1124352 326653917 52
#|1050112 2099204 1312256 2361348 1681456184 42
#|1050112 4202498 1050128 4202626 841608856 48
#|1050112 4325378 1050128 4325442 4274143322 52
#|1050112 4333568 1082880 4334080 3308635926 52
#|1050625 204800 1050627 206848 4017232819 52
#|1050625 525316 1116161 527364 958218316 52
#|1050628 1114240 1050660 1245312 1744677404 50
#|1050640 2088 1051152 264232 3150375165 52
#|1050688 262150 1050690 264198 2931381329 46
#|1050880 139268 1083648 139270 3125327797 46
#|1051648 525316 1117184 656388 2837884844 52
#|1052676 1314816 1053188 1380352 3146065027 52
#|1052673 2082 1060865 2594 1285119040 48
#|1052673 32774 1052801 32775 957185148 50
#|1052673 532482 1085441 533506 2821575593 48
#|1052673 1048712 1060865 3145864 1774017106 46
#|1052673 1048706 1054721 1052802 4290143202 50
#|1052673 1050626 1069057 1051650 2860294841 50
#|1052673 1050752 1052677 1058944 791262197 52
#|1052673 1052674 1052929 1576962 1583276948 50
#|1052673 1056776 1054721 1057288 2601903532 50
#|1052673 1058816 1060865 1058817 1153066536 52
#|1052673 1064968 1054721 1065032 747803870 52
#|1052673 1064962 1054721 3162114 3198824362 52
#|1052673 1312768 1060865 1312769 2920283064 48
#|1052673 2099202 1085441 2099206 1999476589 40
#|1052673 2105345 1069057 2107393 1842759655 52
#|1052673 2130176 1054721 2138368 856262946 50
#|1052673 2361344 1060865 2394112 2567519732 50
#|1052680 1216 1054728 1224 1296595046 50
#|1052688 1216 1183760 1472 1336754056 50
#|1052688 4360 1052696 20744 1514505438 50
#|1052688 6152 1052752 6168 818789654 48
#|1052688 6176 1052752 6304 845515874 52
#|1052688 12416 3149840 13440 3527637594 52
#|1052688 12544 1052752 12545 2174241360 44
#|1052688 20608 1052696 20624 1689974678 48
#|1052688 69634 1183760 102402 1987886826 48
#|1052688 528392 1053200 528520 906259000 50
#|1052688 1052680 1052690 1052684 2419157149 52
#|1052688 1064968 1052696 1069064 765627101 52
#|1052688 2105360 1052696 2105368 1625025674 52
#|1052704 1216 1052832 1220 4046600353 46
#|1052736 8768 1052740 8776 3597376274 50
#|1052736 1053184 9441344 1061376 3953364509 46
#|1052736 1064968 9441344 1069064 2551665845 50
#|1052736 8421380 1060928 8421381 2280653628 52
#|1053696 1053184 1061888 1054208 3211457812 52
#|1053696 4198402 1184768 4214786 2575564818 52
#|1054720 204800 1185792 206848 1744599595 52
#|1056770 10485761 1056834 11010049 3442569021 50
#|1056770 10486784 1057026 10486912 1788580780 46
#|1056776 1048712 1056777 9437320 2927212199 52
#|1056776 2105360 1057032 2105488 2309089816 44
#|1056800 1216 9445408 5312 444327366 44
#|1056800 1314816 1318944 1314820 2159505289 50
#|1056832 6176 1187904 1054752 1242861657 52
#|1056832 8257 9445440 24641 2231654275 52
#|1057024 1664 1061120 263808 1888399773 52
#|1057792 6176 1058048 1054752 1953114201 48
#|1058816 6176 1058824 1054752 1785471237 52
#|1060864 6146 1585152 6402 711061143 50
#|1060864 2105345 1060928 3153921 4029100534 44
#|1060864 2130176 1585152 2130178 1488682273 50
#|1064962 1572880 1064963 1605648 1332563216 48
#|1064964 1314816 1064966 1314820 1620234373 50
#|1064968 6176 1064972 4200480 3181835207 52
#|1064968 6307840 1196040 6316032 3157613792 50
#|1064976 4129 1064978 4133 1934520420 52
#|1064976 4136 1589264 4264 1079150391 50
#|1064976 4256 1589264 4264 4256266705 52
#|1064976 16480 1196048 24672 1921353665 52
#|1064976 18464 1065008 280608 1599392611 50
#|1064976 32801 1589264 32817 3578022277 42
#|1064976 32928 1064978 32930 996586968 42
#|1064976 65569 1064978 65585 1878809283 50
#|1064976 196672 1589264 458816 3293987755 42
#|1064976 524356 3162128 524358 605658217 50
#|1064976 524368 1589264 528464 150904638 52
#|1064976 1314816 1589264 1316864 3827642405 52
#|1064976 1572880 9453584 1573008 1373361196 52
#|1064976 2097248 1065008 2359392 1934820381 46
#|1064976 2260992 1065040 2261056 2990967976 52
#|1064976 4194372 1065040 4194628 143804069 46
#|1064976 6291488 1065040 6357024 2099441180 52
#|1064976 8388656 1589264 8650800 3551196127 50
#|1064976 8392736 1064978 8392992 2407975215 52
#|1064976 8421440 1065008 8683584 3294541749 50
#|1064976 8519744 3162128 8519745 3508796928 52
#|1064976 10485792 1065008 10489888 2813734985 52
#|1064992 525376 1064994 2622528 1766991971 48
#|1064992 8421380 1065000 8421444 927037286 50
#|1065024 33088 1065280 4227392 992556035 50
#|1065216 1048600 1065220 1114136 3223261267 50
#|1065216 1053184 1065248 1053216 3510451551 50
#|1065216 1056832 1065248 1056864 1481315031 52
#|1065216 1097728 1069312 9486336 1264064099 46
#|1065216 1130496 1073408 1130560 2407624610 50
#|1065216 3149824 1097984 11538432 4054772795 52
#|1065472 1196032 1131008 5390336 3836695498 52
#|1065984 1053184 1065985 1061376 2974562981 52
#|1073152 6176 1073154 38944 2169598314 50
#|1073152 1572872 1597440 3670024 3371824426 52
#|1081346 139328 1146882 2236480 1925821438 46
#|1081346 1048712 1081378 1048714 912473412 50
#|1081346 2105345 1146882 2107393 2500790047 44
#|1081352 1048720 1081864 1052816 750124518 48
#|1081352 2129924 1081384 3178500 2717166851 52
#|1081376 163904 1085472 163936 2335495983 50
#|1081408 139328 9470016 139456 3704399560 46
#|1081472 139328 1081984 8527936 2445609071 52
#|1081600 2129924 1081728 2138116 2741090372 52
#|1082368 525316 1098752 590852 1783650991 46
#|1085440 6176 9474048 6304 2000455106 52
#|1085440 1114240 1085696 1114304 2880804998 50
#|1097728 2129936 1097984 2134032 2742409303 52
#|1114116 6291488 1114124 6291552 2411179574 46
#|1114113 1050640 1114117 1050644 3751277449 52
#|1114128 131108 1114136 131620 2451533296 50
#|1114128 131152 1114130 163920 694018962 50
#|1114128 139280 1245200 8527888 4155409295 52
#|1114240 16520 1638528 8405128 672393875 50
#|1114240 2097169 1114242 2097233 1482676898 52
#|1114368 2097169 1114369 2113553 1602526338 50
#|1115136 6145 9503744 6153 971436289 50
#|1115136 2099201 1115392 2623489 125734749 42
#|1122304 1572872 1123328 1573384 255548055 52
#|1130496 1572880 1130560 1572884 2738259793 50
#|1130496 5242912 3227648 5242976 959235278 52
#|1146880 6176 1277952 1054752 3130866357 46
#|1179652 6291488 1245188 14680096 3903579563 50
#|1179656 6291712 1245192 6292736 1767318521 42
#|1179664 262150 1183760 264198 1890640301 52
#|1179680 1314816 1703968 1314880 278004806 52
#|1179776 139328 1212544 8527936 2208282935 52
#|1179776 266242 1179778 8654850 1307998535 50
#|1179776 1050752 1180032 1050784 2481421995 52
#|1179776 2099328 1179784 2623616 839700021 52
#|1180672 6145 1704960 14337 4021809605 52
#|1180672 71680 1182720 79872 3400566317 48
#|1180672 204800 1246208 204816 4129649294 50
#|1180672 525316 1704960 527364 1603209496 52
#|1180672 1050640 1181184 1054736 1317464898 52
#|1181696 525316 3278848 527364 504324352 46
#|1187840 65666 1187904 65698 58852093 50
#|1196032 6176 1200128 6304 645340550 52
#|1196032 1116160 3293184 1378304 3875203437 50
#|1196032 2099208 1204224 2099336 2643448312 48
#|1196032 2686976 1196034 2689024 1648649982 52
#|1196032 3178496 1228800 7372800 1058402579 46
#|1310722 2097440 1310738 2097441 2125026828 50
#|1310728 2097412 1310732 2359556 2794112792 52
#|1310736 2088 1310800 2089 1954904844 48
#|1310784 8421380 1310788 8429572 2029502852 48
#|1310976 262150 1315072 264198 895292945 52
#|1311232 2088 1311240 2092 3715409258 52
#|1311232 8521728 1835520 8783872 3913371439 52
#|1311744 204800 1311760 204802 364954152 52
#|1314816 204800 9703424 204832 3523952835 50
#|1376256 2088 1376288 264232 2122137489 50
#|1572866 655424 1572930 655425 1381874352 48
#|1572866 2097440 1581058 2097568 2999887828 46
#|1572868 1114240 9961476 1118336 2922338274 48
#|1572868 2097169 1576964 2359313 657179157 50
#|1572872 1216 1605640 17600 991836595 52
#|1572872 6272 1638408 6274 2139606468 50
#|1572880 704 1574928 8896 1091056085 52
#|1572880 82048 1576976 82560 2101538763 52
#|1572896 266272 9961504 331808 3848164627 48
#|1572928 82048 1572930 2179200 2160447454 52
#|1572928 266272 9961536 8654880 3413133923 52
#|1572928 8421380 1589312 8421444 3858011834 48
#|1572992 704 1581184 262848 923970128 52
#|1572992 139328 1704064 1187904 990805473 52
#|1572992 266242 1572993 8654850 1620385379 52
#|1573376 65666 1638912 196738 4182492908 52
#|1573376 65696 1835520 69792 3031940982 50
#|1573376 131264 1638912 139456 2294359781 52
#|1573376 139328 1835520 2236480 3387447898 52
#|1573376 163968 1589760 4358272 1734320855 52
#|1573376 524322 1835520 589858 871061108 44
#|1573376 524576 1573504 524592 4144947193 44
#|1573376 655488 1573378 671872 2718668874 52
#|1573376 1049216 1638912 1057408 939014369 52
#|1573376 1114240 1835520 1116288 3151738409 50
#|1573376 2097312 1835520 2097568 509994159 52
#|1573376 2097440 1835520 2097442 903016105 52
#|1573888 65728 1704960 82112 3863792671 52
#|1573888 66112 1582080 66116 2416972322 52
#|1573888 82048 1573952 606336 3530831757 52
#|1573888 139328 1704960 139360 1138141515 52
#|1573888 163904 1639424 8552512 3351606815 52
#|1573888 196672 1606656 196673 1686646296 52
#|1573888 525376 1582080 541760 4148577499 52
#|1573888 589888 1573920 622656 3734192828 52
#|1573888 1314816 1704960 1314817 3051031332 52
#|1573888 2097248 1573920 2097250 3127910977 52
#|1573888 2113600 1606656 2121792 3704201573 52
#|1573888 2129924 1582080 2134020 3461942587 52
#|1573888 3145760 1606656 3145761 1392575304 50
#|1573888 3162112 1573952 3162114 717930564 48
#|1574912 2088 1607680 526376 3335946118 50
#|1581056 10485761 1581064 11010049 2905641369 52
#|1605632 6176 1605760 1054752 3277381557 52
#|1605632 6291488 1606656 6357024 1817108408 50
#|1638400 655424 1671168 655456 4218171951 48
#|1835008 82048 1835009 82080 759755173 44
#|2097158 65666 2162694 69762 3425085978 48
#|2097158 139328 2113542 2236480 4028338546 52
#|2097157 266272 2228229 266336 2000858582 52
#|2097170 139328 2621458 139456 4007187364 50
#|2097169 131392 2099217 131424 2866124055 52
#|2097169 524312 2097681 655384 981308793 50
#|2097185 704 2097201 4195008 3737761810 52
#|2097185 266242 2228257 266370 659906823 52
#|2097185 8388644 2097201 8650788 3751147675 52
#|2097185 8650816 2621473 8667200 19274071 52
#|2097185 8654848 2228257 8655872 1492352610 52
#|2097185 10747904 2228257 11272192 3619628757 50
#|2097224 266242 2097480 266370 2989211967 50
#|2097224 1064968 2097352 1069064 2256061781 42
#|2097224 2105360 2359368 2105368 140619974 52
#|2097232 2088 6291536 264232 864563889 46
#|2097282 65666 2097794 589954 1675733229 52
#|2097282 10486784 2097794 10503168 539165419 50
#|2097281 16520 2228353 2113672 2934228202 52
#|2097288 1216 2105480 5312 42379398 50
#|2097296 139328 6291600 139360 746537271 50
#|2097296 266242 2097297 8654850 863633567 50
#|2097312 16520 2097313 20616 761812397 52
#|2097312 17536 2105504 17538 3815053428 50
#|2097312 14680064 2101408 14942208 992927086 48
#|2097344 8394752 2113728 8402944 1016537561 44
#|2097409 16520 2097921 24712 3506249178 48
#|2097416 139328 10486024 2236480 43335598 52
#|2097416 4194434 2097928 4196482 2108552008 52
#|2097416 4259968 2097432 4264064 3049764054 52
#|2097440 8394752 2162976 8427520 2090279298 52
#|2097668 131392 2097676 393536 2427807884 50
#|2097665 16393 10486273 24585 634488714 38
#|2097666 212992 2621954 212993 1718685708 46
#|2097666 663552 2097682 663680 3827310700 50
#|2097672 266242 2228744 2363394 3686339433 44
#|2097672 10486784 2621960 10486786 2760187177 52
#|2097728 8394752 2099776 9443328 1869137229 50
#|2097792 704 2101888 262848 3032467676 50
#|2097792 16520 2097794 2113672 953117986 48
#|2097792 8913920 2097800 8914432 1062193469 42
#|2099201 131075 2099713 163843 3468957547 52
#|2099201 131336 2099203 131400 2436512438 52
#|2099201 131588 3147777 131620 2324671767 48
#|2099201 196610 2230273 196618 2149261021 50
#|2099201 262150 6293505 4456454 1657649039 52
#|2099201 263170 3147777 8651778 1434909491 52
#|2099201 265216 2361345 281600 3409483339 50
#|2099201 393218 2099209 409602 2219252730 52
#|2099201 394240 2099203 4588544 3233862934 52
#|2099201 526344 2099713 1574920 2361939225 52
#|2099201 786434 2230273 802818 784077283 50
#|2099201 786440 2361345 786472 3792391443 42
#|2099201 787456 2099713 787460 899578981 52
#|2099201 4326400 3147777 12715008 3059471963 52
#|2099201 8390657 3147777 8391169 1068612221 52
#|2099204 1179656 2361348 1245192 2879971819 48
#|2099208 10485764 10487816 10485828 4183517438 52
#|2099232 69 3147808 8261 349802153 48
#|2099232 1216 2103328 1220 921229489 50
#|2099232 4136 2099240 528424 2563576616 50
#|2099232 69636 2103328 4263940 2347382555 52
#|2099232 266244 2361376 266756 3936574338 52
#|2099232 528388 2099236 528390 1337453161 50
#|2099232 2101252 2103328 2101268 625240202 48
#|2099232 2105360 6293536 2170896 308222841 50
#|2099232 2113664 2099240 2113696 2705241699 40
#|2099232 2130048 2099296 2130050 524333256 52
#|2099264 1064968 2361408 1065032 1033969586 52
#|2099712 131082 2099776 133130 1462684793 52
#|2099712 262150 2099713 786438 638159817 52
#|2101252 2105360 10489860 2106384 2822590049 52
#|2101250 2105360 2101266 2109456 3801102582 50
#|2101256 2105360 2232328 2109456 801434466 48
#|2101264 1064968 2101520 1073160 2984804238 52
#|2101280 8272 10489888 8280 3477962042 48
#|2101280 8421380 2109472 8421444 3153578414 52
#|2101376 4194434 2134144 4202626 3694248821 46
#|2101376 8394752 2232448 8394760 806328253 52
#|2101504 139328 3150080 139456 1707896848 52
#|2101504 8394752 2134272 8394760 1723661353 48
#|2105346 65666 2105410 2162818 3954359338 44
#|2105346 598016 2105474 598018 3474459924 52
#|2105346 663552 2170882 663553 1927406340 52
#|2105346 2097440 2105378 2228512 371263880 50
#|2105345 8390657 2105347 8391169 4001228045 46
#|2105352 2105360 2105608 2106384 686602505 52
#|2105376 10486784 2629664 10486912 3401381164 48
#|2105408 2105360 2105410 2105368 3451083518 52
#|2105408 2130176 6299712 2654464 2140736758 52
#|2105472 4194434 2138240 12583042 2840945207 52
#|2107392 2105345 10496000 2105349 1907130025 52
#|2109440 2130176 2109472 2654464 4050984754 52
#|2113538 139328 2114050 139456 40378708 46
#|2113538 10485761 2113539 11010049 1986890301 50
#|2113537 18464 2121729 18720 3253903875 50
#|2113537 532496 2113541 8921104 3065200607 52
#|2113537 4210816 3162113 12599424 465397271 52
#|2113544 2105360 10502152 2138128 3255925064 50
#|2113792 295040 2114304 1343616 589690246 46
#|2113792 532496 2113856 8921104 742908575 52
#|2113792 8394752 2117888 8394760 2559898153 52
#|2129921 65666 2129925 69762 360079614 52
#|2129921 1314816 2129925 1331200 1401010158 52
#|2129921 3145856 2130177 7340160 4122033514 48
#|2129921 10485764 2129923 10485892 895298763 52
#|2129924 1048720 2129925 1048752 3077531401 52
#|2129924 6291488 2134020 6291496 2611706449 52
#|2129928 2105360 2129960 2105364 3987839713 52
#|2130048 18560 2130056 8407168 2429937515 46
#|2130176 139328 2195712 1187904 3584810409 52
#|2130176 14680064 2138368 14680192 2668558191 52
#|2130432 36992 2130436 37056 2997594628 46
#|2130432 1048712 2130496 1056904 4042072470 52
#|2130432 1056896 2195968 1056928 380489137 50
#|2130432 2101250 3179008 2134018 608610223 48
#|2130432 3145856 3179008 3408000 3001531136 48
#|2130432 11534336 2146816 15728640 2238461603 52
#|2131968 32774 3180544 32775 1242505524 52
#|2131968 33920 2131970 33936 3790166533 50
#|2131968 1048582 2140160 3145734 3797846110 52
#|2131968 1054720 2140160 1055744 3055260364 50
#|2131968 2129924 2136064 2129956 2503979305 52
#|2131968 2129936 2197504 2138128 2038933928 52
#|2131968 3146752 2131972 7341056 529955723 52
#|2134016 69634 2134272 102402 427443570 50
#|2138112 6176 2138624 38944 886964538 52
#|2146304 2129936 2146560 3178512 3262676099 48
#|2162696 2097169 2179080 2359313 4198991937 50
#|2162720 4259968 2195488 4259972 4152140677 48
#|2162944 16520 10551552 16584 2730813974 48
#|2164736 1179656 2164768 1180168 140064880 52
#|2164736 1310728 3213312 1376264 1637841151 52
#|2164736 1441792 2426880 1442304 3860464708 52
#|2170880 65666 2301952 66690 3262654360 52
#|2170880 131202 3219456 131458 2736792939 44
#|2170880 139392 2170882 139648 1192931777 44
#|2170880 655424 2170912 655440 3861138230 50
#|2170880 663552 3219456 663568 3861988226 52
#|2170880 1572872 2170882 1638408 1830515767 52
#|2170880 2097282 2301952 2099330 3501067972 52
#|2170880 2097440 2170896 2097441 3069226872 50
#|2170880 2130176 2171392 2134272 2782984133 52
#|2170880 2228480 2301952 2294016 9582535 52
#|2170880 2244608 2301952 2768896 3528433053 48
#|2170880 10485761 2187264 10502145 3309507188 52
#|2170880 10616832 2170882 10616896 4245751012 52
#|2170880 11534336 2170882 11534338 2692200253 44
#|2179072 6176 2179074 1054752 542422413 52
#|2179072 1572880 2179200 1572912 738230007 52
#|2195456 6176 2195584 530464 950045048 50
#|2228225 262150 2228353 262158 3676505496 52
#|2228228 262150 2232324 262158 3647014272 46
#|2228232 262150 2228360 262158 1178607324 44
#|2228232 1048712 2244616 1048714 2289825552 52
#|2228288 16520 2228320 20616 1498222493 52
#|2228736 262150 2228800 264198 1149435701 52
#|2230272 262150 2230336 262662 1593042567 52
#|2293760 262150 2293888 786438 2480260497 50
#|2293760 1310728 2293768 3407880 4181622597 50
#|2359298 82048 10747906 606336 3809189973 48
#|2359298 2097440 2363394 2228512 1306530596 52
#|2359297 524312 2359299 525336 2675418953 52
#|2359300 2088 2883588 2104 923486331 50
#|2359424 524312 2363520 786456 780995410 44
#|2359424 532496 2359440 565264 369327200 52
#|2359552 10486016 2363648 10486144 262875436 50
#|2361344 2088 2361408 264232 2391680445 50
#|2361344 204800 10749952 206848 555973063 50
#|2363392 12416 2363394 12480 3687608020 52
#|2363392 2105360 2887680 2138128 2671423952 50
#|2392064 164 2916352 676 4292053227 52
#|2392064 6176 2916352 1054752 507692673 52
#|2392064 1048768 2400256 1048784 2953565606 50
#|2392064 10485764 2392066 10489860 2259156355 52
#|2392064 10485888 2392072 11010176 1961072889 48
#|2621444 266242 2621476 266370 956445723 46
#|2621456 266242 2629648 8654850 1691882495 52
#|2621472 82048 2637856 82080 635415457 52
#|2621472 14680064 2883616 14688256 2909830448 50
#|2621504 14680064 2654272 14688256 1090564520 48
#|2621952 266242 3670528 282626 2564716710 52
#|2625536 266242 2658304 8654850 3435963851 52
#|2629632 704 2629634 8389312 2957842187 48
#|2637824 704 11026432 262848 2605994048 46
#|2654208 139328 2654209 139330 1905050809 52
#|2752512 266242 2760704 266370 1082980863 50
#|2883584 82048 2949120 606336 3473253441 52
#|2883584 1049216 2883600 1049218 538582536 52
#|2883584 2097440 2883648 2097456 368492991 50
#|2883584 8912900 2887680 8912932 441658729 52
#|3145760 1216 3153952 5312 608979882 46
#|3145760 139328 3153952 139456 1429613680 52
#|3145792 6272 3276864 39040 2650742766 48
#|3145856 1216 3149952 1472 3460832284 52
#|3145856 139328 3146368 1187904 3410968065 52
#|3145856 14680064 3149952 14811136 2809215189 52
#|3145984 266242 3150080 2363394 1038488397 48
#|3145984 8394752 3146000 8394760 3079816381 52
#|3147776 139328 3278848 139456 1953473548 46
#|3147776 262150 3155968 264198 2662978637 42
#|3149824 139328 3166208 139456 1253056924 52
#|3149824 2105360 3182592 2105488 132903136 42
#|3153920 139328 3153921 139344 1349619686 52
#|3153920 1048720 3219456 1048752 2750865553 50
#|3162112 1048720 11550720 1052816 676551378 46
#|3178496 2129924 3702784 2129988 1825648994 48
#|3178496 5243008 3244032 5245056 1827862168 46
#|3211264 65672 3211392 65676 171956293 50
#|3407872 525316 3440640 656388 124013972 48
#|3670016 10486016 3670032 10486018 3973640605 50
#|4194310 577 4194311 4194881 3256153894 52
#|4194309 212992 4198405 213120 4280644730 52
#|4194309 294916 4194311 294932 395750042 52
#|4194313 1600 4227081 132672 2602218128 52
#|4194322 131137 4718610 393281 2391553592 52
#|4194322 262688 4718610 786976 385651676 46
#|4194340 1600 4194468 263744 1648043073 50
#|4194340 82048 4196388 86144 437938338 50
#|4194338 82048 4202530 114816 72399151 50
#|4194338 524608 4325410 524640 3731309535 46
#|4194344 69633 4194600 70657 4181733222 52
#|4194370 33088 12582978 4227392 1289618603 50
#|4194370 82048 4202562 82112 1149095090 52
#|4194384 1600 6291536 4195904 3035408423 52
#|4194384 8421380 4194392 8421444 3978372602 46
#|4194436 131392 4194948 393536 2248428956 52
#|4194464 532496 4194720 8921104 3092506823 46
#|4194464 1064968 4194720 1069064 2852288525 50
#|4194464 8392705 4194468 8392721 3759861314 46
#|4194562 521 4194594 1049097 1287236794 52
#|4194562 648 4195074 712 4272398848 50
#|4194562 2305 4195074 3329 2170344436 52
#|4194562 2561 4194563 35329 1791032730 40
#|4194562 16393 4194594 24585 603848910 52
#|4194562 16656 4194563 16720 3304196594 50
#|4194562 17664 4194563 21760 3248283557 46
#|4194562 33025 4194566 8421633 3449976419 50
#|4194562 131592 4195074 131608 1878783854 52
#|4194562 131840 4195074 131842 2390667612 44
#|4194562 147712 4195074 147728 1866037034 46
#|4194562 264704 4194563 330240 3395431017 46
#|4194562 524801 12583170 1573377 449939326 50
#|4194562 4195072 4194578 4195104 2183930547 50
#|4194562 8388617 4325634 8388681 1928475184 52
#|4194562 8388865 4194566 8389889 2846581816 52
#|4194562 8389121 4325634 8389185 110737288 52
#|4194562 8389136 4195074 8393232 830033383 50
#|4194562 8390144 4194563 8390145 2502562020 50
#|4194562 8390657 4194566 8521729 2373499065 52
#|4194561 164096 6291713 164608 557452672 48
#|4194564 8389636 4210948 8389644 4147003297 48
#|4194568 6291712 4260104 6291840 4146361888 52
#|4194820 212992 4456964 245760 1932654558 52
#|4194818 212992 4325890 212993 161780004 48
#|4195329 8209 4719617 8241 2946855481 48
#|4195329 164096 4195345 229632 1765522663 48
#|4195344 1600 4719632 263744 1115488305 50
#|4195344 8209 4195376 4202513 275771567 50
#|4195392 266752 4228160 4461056 4218802799 46
#|4195456 131392 4199552 393536 283675556 46
#|4195456 266752 4203648 283136 3755774972 52
#|4196353 4259842 4196357 4390914 2422759245 48
#|4196356 1600 4720644 4195904 636990803 48
#|4196360 6145 4204552 7169 2903965276 52
#|4196368 1600 6293520 525888 964161898 52
#|4196368 8209 4196880 9233 226582576 48
#|4196384 4259842 4200480 4259843 864588456 48
#|4197376 4259842 4262912 4259843 2982714612 52
#|4198404 328 4198412 4194632 297830159 52
#|4198404 1344 4199428 1360 2449008387 52
#|4198401 18440 4214785 18952 408531954 52
#|4198402 2082 4198530 1050658 557038473 50
#|4198402 131138 4198530 393282 847785751 52
#|4198416 1096 4198448 1100 3578543618 52
#|4198416 1344 4198672 1360 3770011983 52
#|4198432 1064968 4460576 9453576 3665103971 52
#|4198432 8392705 4231200 8393729 3069382638 52
#|4198464 6145 4460608 7169 3205290748 42
#|4198464 4198402 4460608 4206594 3799417793 48
#|4198912 18440 4200960 18696 3190160681 50
#|4200448 8209 4200960 10257 1345144793 52
#|4202498 294914 4202499 311298 148747902 52
#|4202504 6400 4203016 4200704 4285130542 50
#|4202528 1064968 4464672 1065032 72339374 50
#|4202528 8392705 12591136 8392769 4018056412 52
#|4202560 2105345 4202568 2106369 1524986526 52
#|4202624 4194592 12591232 4456736 4221812685 48
#|4202624 10486016 4202626 10494208 262766730 48
#|4203520 6400 4205568 6408 1278728557 52
#|4204544 4259842 6301696 4259906 3716759210 52
#|4210690 10485761 4210691 10485793 12572619 48
#|4210689 1065472 4734977 1066496 2001396352 48
#|4210689 8421377 4734977 8422401 528089406 52
#|4210692 1600 4210948 1616 730437231 52
#|4210704 1600 6307856 525888 570363766 50
#|4210720 1600 4211744 1601 2569517388 48
#|4210944 8209 4211456 9233 2136263320 52
#|4211712 1600 4244480 4195904 2082105395 48
#|4227074 545 4243458 549 2938972488 52
#|4227074 8225 4227586 40993 3628964540 48
#|4227074 18464 4227075 18592 3298163882 50
#|4227074 32801 4292610 98337 770603875 52
#|4227074 524291 4243458 540675 1979081262 40
#|4227074 525376 4751362 2622528 2984681051 50
#|4227074 540673 4489218 802817 2700570873 50
#|4227074 1048609 4243458 1048673 1222330166 52
#|4227074 1310752 4489218 1311264 588985852 52
#|4227074 1572880 4227586 1572881 1049985876 52
#|4227074 1572896 4243458 9961504 3284691215 46
#|4227074 2097185 4292610 2097193 2528384029 52
#|4227074 2097440 4229122 2101536 3366686873 50
#|4227074 2621472 4243458 2621476 2550239640 44
#|4227074 4194338 4227106 4210722 1169230662 52
#|4227074 5242912 4227138 5243424 2927374143 50
#|4227080 9232 4227144 8397840 2592044243 50
#|4227080 66576 4227144 67088 826221364 50
#|4227104 8272 4227112 24656 708124015 44
#|4227136 33088 4358208 49472 1371175711 52
#|4227328 1104 4229376 1232 2330885378 48
#|4227328 3088 4228352 527376 1867576748 50
#|4227328 3584 4229376 3585 2820347736 46
#|4227328 6160 4229376 6416 2342420859 52
#|4227328 9232 4229376 9360 1267543647 50
#|4227328 66576 4228352 66704 4274015846 52
#|4227328 70656 4229376 70784 2055152018 52
#|4227328 71680 4229376 71808 2523080294 50
#|4227328 75776 4229376 76288 2962718777 52
#|4227328 263184 4228352 265232 1983882905 50
#|4227328 1052688 4227336 1118224 1874037403 52
#|4227328 1053696 4228352 1053697 1075113720 50
#|4227328 1115136 4489472 1246208 3164423756 52
#|4227328 4195336 4227336 12583944 1179981275 52
#|4227328 4195344 4227336 12583952 2215585079 52
#|4227328 4196384 4489472 4196640 1644355888 52
#|4227328 4260864 4229376 4260868 3850249213 52
#|4227328 6291712 4489472 6308096 2308810231 52
#|4228096 6145 4752384 14337 3425216777 52
#|4228096 4259842 4490240 4521986 2962724722 52
#|4229120 1600 4229376 1616 4189145295 52
#|4243456 1130496 4243458 1163264 1081703431 50
#|4259841 212992 4259857 212993 152717904 50
#|4259904 1064968 4784192 1065480 3716179023 50
#|4259904 4198432 4260032 4198496 1251350042 50
#|4259968 266752 4391040 283136 835226756 52
#|4259968 4194592 4259970 4195104 3715993287 52
#|4268032 2305 4268544 526593 1033259733 50
#|4268032 2561 4268288 3585 1728265756 52
#|4268032 16897 4268040 8405505 4070781983 52
#|4268032 33025 4269056 2130177 4120415350 52
#|4268032 33296 4268033 41488 355740044 50
#|4268032 33536 4268096 33540 209273402 52
#|4268032 34304 4268544 34308 3859791362 52
#|4268032 35328 4268034 43520 4229013246 52
#|4268032 49664 4268033 53760 1913509591 50
#|4268032 66064 4268033 67088 593406365 50
#|4268032 66304 4268033 66432 1799695408 50
#|4268032 82176 4269056 213248 3966726296 48
#|4268032 82432 4268288 83456 1843325897 52
#|4268032 98560 4268034 102656 3601064741 52
#|4268032 164096 4268040 164608 3408079288 52
#|4268032 212992 4268033 213248 3002181843 50
#|4268032 295424 4268034 295428 1120953697 52
#|4268032 590336 4268033 590368 1230138109 50
#|4268032 622592 4268033 622656 3010320794 44
#|4268032 4194561 4268033 4456705 152108553 44
#|4268032 8388865 4268064 8913153 3716994645 52
#|4276224 1600 4276288 1601 628457352 48
#|4325377 524312 4358145 786456 2611883722 52
#|4325440 4198432 4325448 4198440 3861286777 50
#|4325504 524312 4329600 655384 2628555213 52
#|4326400 6145 4326528 268289 3090230372 52
#|4326400 4259842 4391936 4260866 533315117 50
#|4327424 1600 4335616 4195904 2875416575 42
#|4327424 4259842 6424576 4260866 1797190037 52
#|4329472 525316 4329474 525332 3839650849 52
#|4341760 8209 4341764 139281 2874452144 52
#|4341760 4259842 6438912 4261890 1654212150 52
#|4358144 6145 4620288 14337 1795390625 52
#|4456450 2097440 4464642 2097568 1625470456 48
#|4456449 524312 4464641 786456 1008309298 52
#|4456452 131392 4457476 393536 2481668564 52
#|4456452 524312 4457476 524344 3698983825 52
#|4456456 266752 4460552 4461056 2557757411 48
#|4456464 131392 4456466 393536 3063359684 52
#|4456464 524312 4456466 786456 151021654 44
#|4456704 524312 4489472 526360 3636664674 52
#|4457472 266752 4588544 268800 3928585639 52
#|4489216 266496 5013504 266560 3753627458 50
#|4521984 131392 12910592 393536 3501346844 50
#|4587520 164096 5111808 164224 1102915191 52
#|4587520 524312 4595712 786456 556087858 52
#|4587520 4194592 4620288 4456736 36749253 50
#|4718594 524608 4784130 540992 4271330899 52
#|4718593 212992 4722689 213504 2573135836 52
#|4718596 294916 4718598 294932 4247693606 52
#|4718600 266241 4718616 4460545 693975635 52
#|4718600 267264 4718604 791552 3992699720 50
#|4718600 294916 4718616 294932 2797946474 50
#|4718600 331776 4718604 348160 4254838280 52
#|4718600 2097169 4751368 3145745 3215937934 52
#|4718608 82048 4720656 86144 1265825478 48
#|4718656 4384 4784192 4385 1533692916 52
#|4718656 33088 4980800 37184 2826939773 50
#|4719104 2097409 4784640 2097411 1714685460 48
#|4719104 8388865 4735488 8392961 1171410222 52
#|4719616 4113 4719617 4121 1461660061 52
#|4719616 266241 4785152 266245 4287096157 50
#|4726784 290 4857856 65826 279209815 50
#|4726784 532484 13115392 2629636 3378306982 50
#|4726784 532512 4726786 1581088 3755620750 50
#|4726784 790528 4730880 790544 495327458 48
#|4726784 1048736 4743168 1179808 3711156764 50
#|4734976 10485761 4743168 10485825 1330632928 52
#|4751360 73760 4753408 77856 326815542 48
#|6291457 278536 6291585 8667144 1506805163 52
#|6291457 409600 6553601 409601 801056880 50
#|6291488 8392705 6815776 8409089 2298449180 52
#|6291520 1064968 6422592 1073160 2591232654 52
#|6291520 8394752 6291536 8402944 1284827201 52
#|6291584 131392 6295680 393536 440818868 48
#|6291968 147464 6292224 147976 107049630 50
#|6291968 278536 6292096 278552 3222974138 52
#|6291968 524312 6292224 786456 3011349706 44
#|6295552 1064968 6295808 3162120 2038229374 52
#|6299648 8322 6303744 8834 1162349271 52
#|6299648 12416 6299904 12420 1823662057 52
#|6299648 24704 6299904 24768 108325202 52
#|6299648 139520 6299776 140032 1968280996 52
#|6299648 266242 6303744 266306 3525896642 50
#|6299648 532496 6561792 536592 3866720970 52
#|6299648 532736 6299904 565504 786245252 50
#|6299648 2097410 6303744 2097442 2290914987 50
#|6299648 2105346 6303744 2109442 4157791410 46
#|6299648 2105472 6299904 6299776 376036343 48
#|6299648 2629632 6299776 2646016 3673030795 46
#|6299648 4194434 6299712 4194690 3685730067 52
#|6299648 8394752 6299776 12589056 520421783 50
#|6299648 8396802 6299649 8429570 2837198527 52
#|6299648 8397824 6299904 8397840 2792008707 52
#|6299648 8921088 6299776 9969664 2221571506 52
#|6324224 4168 6324288 4184 2533593434 40
#|6324224 4192 6328320 4193 448714152 52
#|6324224 8232 6324256 8396840 3807393863 52
#|6324224 16456 6324288 8405064 3907765943 50
#|6324224 16704 6848512 4211008 3763016974 52
#|6324224 20481 6324256 20497 1255056014 48
#|6324224 33088 6324288 33089 1327451856 52
#|6324224 41024 6340608 41056 4038185679 52
#|6324224 69696 6340608 70208 3933911080 52
#|6324224 73760 6324288 73776 2169668295 52
#|6324224 81984 6328320 81985 4050306468 50
#|6324224 266272 6340608 266276 2187976981 52
#|6324224 2097192 6340608 2097193 18366336 52
#|6324224 2097344 6848512 2097376 3420956511 52
#|6324224 2105360 6324352 2106384 3427936649 52
#|6324224 4198432 6328320 4198496 1724811206 52
#|6324224 6291488 6848512 6307872 3478781730 52
#|6324224 8392705 6324288 8393729 2920640214 52
#|6324224 8394752 6848512 8394760 1798054789 52
#|6356992 56 6357008 60 1643237029 52
#|6356992 65553 6357248 69649 3744551010 52
#|6356992 131144 6359040 132168 4075710043 52
#|6356992 131392 6356996 8520000 3804215063 52
#|6356992 196624 6619136 204816 1241343221 50
#|6356992 196640 6357008 196641 1135930188 46
#|6356992 262280 6357008 262536 3267900617 48
#|6356992 262720 6357008 279104 280479211 52
#|6356992 393232 6488064 917520 214955024 48
#|6356992 393280 6357008 1441856 1796078769 50
#|6356992 393472 6357120 395520 382324841 52
#|6356992 2097169 6359040 2097425 2508817935 52
#|6356992 4325440 6357008 4325442 4257711877 52
#|6356992 4460544 6881280 4460546 2386599169 52
#|6356992 4587520 6389760 4587522 3296951905 52
#|6422528 131392 6422529 393536 306551216 52
#|6422528 262150 6422560 786438 1805654457 52
#|6422528 524312 6422560 525336 2737121081 50
#|6553600 524312 6557696 524344 2806945225 50
#|8388625 1065472 8388657 1589760 2400442029 48
#|8388611 294914 8388739 295426 1297251028 48
#|8388628 1600 8388692 4195904 673062743 52
#|8388628 4194592 8388692 4195104 4040097675 50
#|8388632 266752 8389144 266768 626391098 52
#|8388632 4194592 8390680 4260128 30969415 52
#|8388641 16424 8388643 20520 2723113025 52
#|8388641 18464 8392737 542752 1436437664 52
#|8388648 532496 12582952 548880 3155050495 52
#|8388688 4194592 8912976 4194608 588169033 52
#|8388676 4194338 8421444 12582946 1609622951 52
#|8388680 90112 8390728 2187264 3599005654 50
#|8388704 1064968 8912992 1073160 2560054710 52
#|8388737 8392705 8421505 8392721 3837018758 44
#|8388752 8552448 8388816 8552464 702767594 50
#|8388880 266752 8397072 266768 4243035278 50
#|8388865 18464 8421633 542752 1931124656 52
#|8388872 656 12583176 664 2732449549 50
#|8388872 4194944 9437448 4211328 1391081478 50
#|8388928 4198402 8390976 4198406 2158993440 52
#|8388992 17024 9437568 17040 3769823486 52
#|8389122 1049216 8405506 1573504 3695307105 50
#|8389136 17024 9437712 541312 171416925 50
#|8389184 8423424 8389440 8423440 2537237043 52
#|8389633 1065472 8389641 1589760 3114177201 50
#|8389636 1600 8389700 263744 2189368605 52
#|8389640 8209 8389641 4202513 671312039 50
#|8389664 266752 8651808 267008 2310148097 52
#|8389664 8421380 8393760 9469956 3146930831 52
#|8389696 90112 8389700 122880 1699573555 48
#|8389760 4194592 12584064 4196640 2898127576 50
#|8389888 8209 8398080 4202513 1934861471 48
#|8389888 4196384 8389896 4200480 3415468782 50
#|8390658 1049216 12584962 1311360 156796832 52
#|8390660 1049104 8390676 1049108 963651805 50
#|8390660 5243392 12584964 5244416 2374370669 52
#|8390664 772 8390680 788 1990709378 50
#|8390664 1041 8390920 1105 225279338 50
#|8390664 1296 8391688 525584 2608244012 52
#|8390664 5632 12584968 5888 957510039 50
#|8390664 8209 8652808 139281 3756184232 52
#|8390664 8720 8390680 8397328 2483860295 52
#|8390664 9232 8652808 9236 1431443629 52
#|8390664 10256 8407048 10260 668764333 50
#|8390664 14336 8390920 1062912 1036842789 50
#|8390664 4194321 8390680 4259857 3048506660 48
#|8390664 4195332 9439240 4457476 306445221 52
#|8390664 4195344 8391688 4195408 3712332458 50
#|8390664 4196354 12584968 4196482 3234517348 48
#|8390664 4196360 8391688 4196872 1972222914 52
#|8390664 4196368 8652808 4196400 2460553611 52
#|8390664 4196384 8390680 6293536 1545501539 50
#|8390664 4202497 8390920 4202505 79845506 50
#|8390664 4202500 8391688 4202756 1396971017 52
#|8390664 4202504 8390920 5251080 1407886869 48
#|8390664 4210704 8391688 4210736 3504832489 50
#|8390664 4218880 8391688 6316032 4241388718 52
#|8390664 4268032 8407048 4399104 2132937813 52
#|8390664 4327424 8390728 4327456 4257144183 50
#|8390672 8209 8390680 12305 51581898 52
#|8390672 4198912 8652816 4198920 1145911381 46
#|8390672 4259842 8394768 4521986 3552633490 52
#|8390912 8209 8390914 9233 2630967340 52
#|8390912 4202528 12585216 6299680 540550451 48
#|8391680 8209 8391682 40977 761348371 52
#|8392706 2130176 8392707 2134272 3044465105 52
#|8392705 294914 8393217 360450 3466986487 52
#|8392705 4194338 12587009 4194402 1183883294 48
#|8392708 28672 8392964 28800 47587696 50
#|8392708 33088 8392724 33089 2824108692 50
#|8392708 36865 8916996 38913 2292327211 50
#|8392708 40962 8409092 41474 3123453412 50
#|8392708 41216 8392772 41728 793009948 48
#|8392708 57344 8393732 1105920 3069643785 50
#|8392708 90112 8393732 4284416 3122049383 52
#|8392708 1053184 8393732 1053186 2142180408 52
#|8392708 4194338 8392964 4210722 810757146 52
#|8392708 4210752 8392772 6307904 3077299846 52
#|8392708 4218880 8409092 4218882 2906206609 48
#|8392708 4227200 10489860 4358272 3716959280 50
#|8392708 8421380 8916996 8421412 2236998229 50
#|8392708 8425472 8392772 8425474 1455614316 48
#|8392708 12615680 12587012 12615712 3991184605 52
#|8392720 1600 8392722 4195904 1294438643 48
#|8392736 8392705 10489888 8409089 2335566872 50
#|8392768 4198402 8392896 4231170 1695378559 46
#|8392832 155648 8425600 155904 1385786189 40
#|8393216 155648 8393217 8544256 3280610783 50
#|8393216 4194338 8393217 12582946 2044738595 50
#|8393216 8389636 8393280 8389644 1761186445 52
#|8394752 32774 10491904 1081350 156686723 52
#|8396816 17024 8396817 17040 1378867910 50
#|8396832 294914 8921120 819202 300258908 48
#|8396864 598016 8396992 2695168 2781297347 50
#|8396864 4194338 8397888 4210722 2387445114 48
#|8396864 8423424 8429632 8439808 2462336239 52
#|8396928 532496 8659072 548880 3863541499 50
#|8396928 4194338 10494080 4210722 3061472934 52
#|8397056 1049216 12591360 1049218 1046187840 48
#|8398848 32774 8923136 1081350 3751146275 46
#|8400896 294914 8401920 819202 266223740 44
#|8405008 294914 8407056 294915 3553346268 52
#|8404994 532496 8405506 565264 2652170624 52
#|8405024 18464 10502176 542752 2160220808 40
#|8405120 8421377 8413312 8421409 427584531 50
#|8405504 294914 8929792 295426 947293036 52
#|8405504 4194338 8405512 4227106 1373814055 52
#|8407040 8209 8472576 4202513 1397423615 44
#|8409088 4194338 9457664 12582946 1152928775 50
#|8413184 294914 8445952 311298 3138624162 52
#|8413184 1049216 8445952 1049218 772125768 52
#|8421377 525376 8421409 525378 327242460 52
#|8421384 49184 8486920 180256 1046713040 52
#|8421384 541696 8421385 2638848 2357274922 50
#|8421384 1097728 8421416 1228800 1495305548 50
#|8421384 8421377 8421448 8945665 2776891569 50
#|8421384 8552448 8421448 9076736 4151438745 52
#|8421408 4640 8421409 12832 3794773205 50
#|8421440 90112 8423488 614400 2180913645 52
#|8421440 4194338 8421952 12582946 3794114915 52
#|8421504 4194338 8421508 4194594 3695320335 50
#|8421632 1053184 8421634 1085952 2649907746 48
#|8421632 2392064 8421633 2392096 3325407063 52
#|8421632 8945664 8421636 8945665 580535652 52
#|8423424 32774 9472000 33030 1399386892 52
#|8423424 525376 9472000 558144 324355748 52
#|8423424 1212416 8427520 1212544 1525559751 50
#|8423424 2105345 12617728 2105601 1258923521 52
#|8423424 4194338 8488960 12582946 854110703 52
#|8423424 4259842 9472000 4260866 4103625965 46
#|8425472 32774 8425474 36870 3057982447 52
#|8437760 32774 8438016 40966 1441144472 52
#|8437760 1196032 8438016 1196034 3941410884 52
#|8437760 2129921 12632064 2129953 4075724919 48
#|8437760 4194338 8445952 4259874 3860129888 52
#|8454145 294914 8454657 2392066 2802592161 48
#|8454148 1048593 8455172 1048601 3791405160 52
#|8454148 1049104 8486916 1050128 2329590389 52
#|8454160 4194592 8462352 4260128 4095707683 52
#|8454176 524368 10551328 528464 2181317790 52
#|8454208 33088 9502784 557376 127676518 52
#|8454272 532496 8978560 565264 1227048080 52
#|8454400 4196864 8454912 4262400 2001238917 48
#|8456192 1049104 8472576 1081872 2026196228 50
#|8456192 5242896 12650496 5308432 51940161 48
#|8456192 5243392 12650496 5308928 3924159165 50
#|8486912 163904 8495104 164416 839364978 50
#|8650756 52 8650772 2097204 336844990 52
#|8650756 56 12845060 60 3081528889 52
#|8650756 784 12845060 792 4078277690 44
#|8650756 16912 8650772 21008 2053979707 46
#|8650756 131137 12845060 393281 270349400 52
#|8650756 262720 8650772 262752 3968674911 46
#|8650756 655376 12845060 1703952 733220134 48
#|8650756 4194592 8650884 4196640 3379956028 52
#|8650756 4194848 8651780 4260384 1632567356 50
#|8650756 4194880 12845060 4198976 2182861242 44
#|8650756 4325392 8683524 4333584 449280485 52
#|8650756 4325408 8650884 4333600 1036214765 52
#|8650756 4456960 12845060 4456961 3378430032 52
#|8650760 656 12845064 8389264 2430705395 50
#|8650760 4194448 8651272 4194452 1733758824 50
#|8650784 532496 8650786 548880 3217253227 50
#|8651008 656 8653056 8848 862335041 52
#|8651008 4194944 8651136 4194952 505555141 50
#|8652800 139268 8653824 140292 3542219287 50
#|8654848 262 8654976 524550 478979217 50
#|8654848 322 8654976 354 2144677347 52
#|8654848 8480 12849152 8608 1585877943 52
#|8654848 8512 12849152 74048 1504004757 48
#|8654848 12544 8654976 12608 1914089006 46
#|8654848 24832 8663040 4219136 124025603 48
#|8654848 33026 8654880 33538 1496596420 52
#|8654848 40962 8654976 2138114 1714968309 48
#|8654848 155648 8654850 156672 385739203 52
#|8654848 266242 9179136 2363394 2736859473 52
#|8654848 1196032 8654856 1196048 3092997494 50
#|8654848 2130176 8654976 2138368 2747849046 52
#|8654848 4194434 8655104 4196482 3409360360 52
#|8654848 8406016 8655360 12600320 2007091907 44
#|8658944 1049216 8659072 1081984 1844449662 52
#|8683520 578 9207808 582 2271883765 52
#|8683520 672 9732096 262816 2556439233 52
#|8683520 16544 8683522 24736 1894790526 50
#|8683520 65602 8683522 327746 1128142111 52
#|8683520 81952 8683524 81960 3877284661 52
#|8683520 163904 9207808 1212480 2902388433 50
#|8683520 262178 9207808 786466 3916975232 52
#|8683520 327712 9207808 360480 3837253088 46
#|8683520 524360 8685568 524361 331835580 52
#|8683520 524368 8691712 8912976 1110043967 52
#|8683520 524480 8685568 524488 226032434 52
#|8683520 524864 9732096 524872 3258253718 52
#|8683520 541184 8683522 541185 2963139732 42
#|8683520 589888 9732096 593984 4102086198 50
#|8683520 655424 8683552 655552 1048686148 52
#|8683520 786944 8683552 787072 2425313752 52
#|8683520 2621472 8683648 2629664 479197997 52
#|8683520 2623488 9207808 2624512 1084460645 50
#|8683520 6291488 8683522 6291552 2917472870 52
#|8683520 8929280 8691712 8931328 2908005630 46
#|8683520 9437248 8683522 9445440 4171282362 48
#|8912897 212992 8913921 212993 3008189688 50
#|8912898 18464 8912914 542752 3904500284 52
#|8912898 262178 11010050 262242 3596688050 50
#|8912900 294916 8913412 295172 3788093477 52
#|8912904 704 8912936 262848 1695322844 52
#|8912904 16432 8913032 540720 1739727212 46
#|8912904 524368 8912920 589904 801347001 52
#|8912904 532496 8978440 8921104 988769519 52
#|8912904 8388625 8913032 8519697 1012324400 52
#|8912904 8388656 11010056 12582960 3128546339 50
#|8912904 8388896 8912936 8388912 407773527 48
#|8912904 8388928 8913928 8393024 722200997 52
#|8912904 8392705 13107208 8392707 2065393464 52
#|8912904 8405024 8912920 8405536 2407661884 44
#|8912904 8421392 8913928 8425488 836603371 50
#|8912904 9437200 8912920 9437264 2257145534 50
#|8912904 10485761 11010056 10487809 3118574299 52
#|8912928 16424 9961504 16440 1656682573 46
#|8912928 10485761 8917024 10485793 4028651847 48
#|8912960 4194338 8913088 4227106 207368971 46
#|8913024 16528 8913028 16592 3722292206 46
#|8913024 532496 8978560 565264 4048241996 52
#|8913408 532496 8913409 565264 1144986680 46
#|8913408 4194338 9961984 4194594 3931085283 52
#|8913408 8913920 8913412 8913928 1796170418 52
#|8914944 18464 8914945 18465 1864049988 52
#|8914944 32801 8914946 294945 1416134313 42
#|8914944 524293 8980480 526341 3999817036 52
#|8914944 524608 13109248 524612 2430213589 52
#|8914944 525376 8923136 1573952 3132403798 50
#|8914944 528385 13109248 536577 3857237381 50
#|8914944 557057 8914945 557569 1658235135 52
#|8914944 8421377 8915008 8422401 1018901058 52
#|8914944 8945664 8914945 9207808 1779048274 52
#|8914944 10485761 8914945 11010049 864875469 52
#|8921088 578 8921120 16962 3410948551 48
#|8921088 8913920 9969664 8914432 4025074109 50
#|8929280 18464 8933376 542752 2036836892 44
#|8945664 82048 8962048 82056 3249702804 52
#|9437186 139328 9437187 204864 3143881544 52
#|9437185 294914 11534337 294915 3839876940 52
#|9437185 525376 9437441 1573952 2519742070 52
#|9437185 1589248 9438209 1589250 3456425544 50
#|9437185 8423424 9961473 8431616 4274450130 44
#|9437188 525376 9437444 1573952 984758206 52
#|9437188 1314816 9437220 1314820 3442536757 50
#|9437188 1327104 9437700 5521408 2313124211 46
#|9437192 1216 9437256 5312 1732437954 48
#|9437192 1052800 9453576 1060992 320863673 48
#|9437200 1600 9437712 1601 2050113816 52
#|9437312 17536 9470080 17538 1403665200 50
#|9437312 8552448 9437328 8568832 3377275964 50
#|9437696 266242 9445888 8654850 2529433199 50
#|9439232 262150 9439236 266246 430757310 52
#|9453568 6176 9457664 6304 145701458 50
#|9469952 2392064 9470016 2394112 3414927187 50
#|10485761 8423424 11534337 8439808 2303276455 52
#|10485764 266242 10489860 282626 2438977038 52
#|10485764 8388744 10485796 8389000 2062790777 50
#|10485764 8396864 10485892 8527936 47867025 52
#|10485764 8423424 10486276 8423440 780923259 52
#|10485764 8683520 10486020 9732096 3667953838 50
#|10485768 266242 10551304 8654850 1790315747 52
#|10485792 266242 10747936 2363394 1982942637 52
#|10485792 8392705 10493984 8392737 3589347495 48
#|10485824 532496 11010112 536592 2011402350 50
#|10485888 16520 10485890 147592 2661913136 48
#|10486016 8394752 10486018 8395264 4062694984 50
#|10486272 8421378 11534848 8421506 2622646875 50
#|10487808 6146 10487872 6274 3523435214 52
#|10487808 8216 10487810 8280 819762986 50
#|10487808 9218 10491904 2106370 1066732881 50
#|10487808 12290 10487816 77826 544864243 52
#|10487808 12416 10491904 12448 3426139887 52
#|10487808 16898 10504192 17026 2905574307 52
#|10487808 24578 10491904 2121730 3458905606 52
#|10487808 32898 10496000 163970 3268424969 52
#|10487808 36866 10496000 36994 3989164803 52
#|10487808 139266 10487872 204802 3787479811 50
#|10487808 155648 10487810 8544256 695705171 44
#|10487808 528392 10487810 528393 3824606796 48
#|10487808 528512 10496000 790656 2644795545 48
#|10487808 532482 10487872 598018 4211153721 52
#|10487808 532992 10487872 533120 3898100980 52
#|10487808 540674 10491904 540706 2242292773 46
#|10487808 565248 10491904 565249 704646288 52
#|10487808 1056776 10496000 1122312 3180685135 52
#|10487808 1056896 10491904 1056928 2768009581 50
#|10487808 1081346 10491904 3178498 4007834169 44
#|10487808 1572866 10504192 1638402 3647115273 52
#|10487808 2105345 10487810 6299649 4035918791 52
#|10487808 2109440 10496000 2109472 1039824339 52
#|10487808 3153920 10487872 3158016 2097298566 50
#|10487808 4198402 10487810 4206594 3352741529 50
#|10487808 5242882 10496000 5259266 3428653711 46
#|10487808 8392712 10487810 8392744 949520559 50
#|10487808 8394752 10487810 10491904 54763882 52
#|10487808 8913920 10487872 8914432 4204914701 50
#|10487808 9445376 10491904 9445408 864449569 46
#|10493952 663552 11018240 663554 2539198213 50
#|10551296 8388752 10551808 8389776 1793271580 50
#|10551296 8913920 10551328 8914432 1705409081 48
#|10551296 10485764 11075584 10485828 1698131102 50
#|10551296 10485776 11075584 10489872 3178075843 52
#|10747904 18560 10756096 542848 2067681681 50
#|10747904 262280 10748032 262536 3453395357 48
#|10747904 266242 11796480 8654850 1716493919 52
#|10747904 8912900 10749952 8912901 2483590284 50
#|11010048 266242 11075584 2363394 2001203085 52
#|12582944 266752 12582952 266768 3105182858 52
#|12583936 8209 12584064 8721 3832797615 52
#|12584960 4194307 12584962 4194311 3246719412 48
#|12584960 4259842 12585984 4261890 64136226 52
#|12584960 12582913 12617728 12582921 1879459490 48
#|12615680 49184 12615712 53280 2418338501 48
#|12615680 1064968 13139968 1064970 4035189660 52
#|12615680 1064976 12615744 3162128 3585441334 46
#|12615680 4194338 12615808 4227106 2380131955 50
#|12615680 4227073 12632064 4227585 1957014591 52
#|12615680 4227136 12615681 4227137 608034720 50
#|12648448 295168 12650496 295169 278259240 50
#|12845056 266752 12877824 266756 2119319797 52
#|12845056 295168 12845312 360704 3212388967 48
#|14680064 20992 14696448 4215296 3182060938 44
#|14680064 532496 15204352 565264 781317992 52
#|14680064 8392705 14682112 9441281 872073334 52
#|14680064 8421632 14680128 8421634 985605145 46
#|14680064 8552448 15204352 9076736 214050933 52
#|14680064 8667136 14680096 8798208 4104083564 52
#|131264 8394752 131520 8394760 2128577377 52
#|295424 787456 1344000 803840 810614767 52
#|525824 82176 787968 86272 192140814 52
#|525824 212992 4720128 245760 611994738 52
#|1050112 204800 1050240 204804 1905719389 52
#|1573888 6291488 1573920 7340064 2571992062 52
#|2099216 262150 2103312 262662 2411458335 52
#|4227328 6145 4227336 14337 1092317621 52
#|8912904 16424 8913032 16488 336242222 52
#|
# END MEMBER
# BEGIN MEMBER  peeling/verify_all.py
#|"""Recompute the 2,663,424 size-21-pair census, including containment and all second-pass certificates."""
#|import argparse,json,pathlib,subprocess,tempfile
#|from concurrent.futures import ThreadPoolExecutor
#|ROOT=pathlib.Path(__file__).resolve().parent
#|
#|def main():
#|    ap=argparse.ArgumentParser()
#|    ap.add_argument('--jobs',type=int,default=2,choices=range(1,5))
#|    args=ap.parse_args()
#|    src=json.loads((ROOT/'coset48.json').read_text())
#|    for s in ('X','Z'):
#|        assert [list(map(int,r.split())) for r in (ROOT/(s+'_full.txt')).read_text().splitlines()]==src[s]
#|    add=[tuple(map(int,r.split())) for r in (ROOT/'rescue_certificates.tsv').read_text().splitlines()]
#|    assert len({r[:2] for r in add})==len(add)==2533
#|    reference=json.loads((ROOT/'census.json').read_text())
#|    with tempfile.TemporaryDirectory() as tmp:
#|        t=pathlib.Path(tmp)
#|        initial=t/'initial';rescues=t/'recheck'
#|        for name,exe in [('all_intermediate.cpp',initial),('verify_rescues.cpp',rescues)]:
#|            subprocess.run(['c++','-O3','-std=c++17',str(ROOT/name),'-o',str(exe)],check=True)
#|        def piece(a):
#|            missing=t/('holes'+str(a)+'.tsv')
#|            proc=subprocess.run([str(initial),'X_full.txt','Z_full.txt',str(a),str(a+408),'32',str(missing)],
#|                                cwd=ROOT,check=True,capture_output=True,text=True)
#|            rows={tuple(map(int,r.split())) for r in missing.read_text().splitlines()}
#|            result=json.loads(proc.stdout)
#|            assert result['pairs']-result['certified']==len(rows)
#|            return result,rows
#|        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
#|            data=list(pool.map(piece,(0,408,816,1224)))
#|        assert [d for d,r in data]==reference['initial_chunks']
#|        assert set.union(*(r for d,r in data))=={r[:2] for r in add}
#|        subprocess.run([str(rescues),'rescue_certificates.tsv'],cwd=ROOT,check=True)
#|    assert sum(d['certified'] for d,r in data)+len(add)==1632**2
#|    print('All 2,663,424 spanning pairs with 21 rows per sector have a verified 40-pivot anchor.')
#|    print('Every spanning superset with at least 21 rows per sector inherits one.')
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  peeling/verify_rescues.cpp
#|#define main initial_driver_main
#|#include "all_intermediate.cpp"
#|#undef main
#|#include <set>
#|int main(int argc,char**argv){
#|    if(argc!=2)return 2;Base X("X_full.txt"),Z("Z_full.txt");
#|    std::set<U> XA(X.anchors.begin(),X.anchors.end()),ZA(Z.anchors.begin(),Z.anchors.end());
#|    std::ifstream f(argv[1]);U a,b,x,z,seed;int declared,n=0;
#|    while(f>>a>>b>>x>>z>>seed>>declared){
#|        if(!XA.count(x)||!ZA.count(z)||(a&x)!=a||(b&z)!=b||pop(a)!=3||pop(b)!=3)return 3;
#|        Random rng(seed);int actual=run(X,Z,x,z,rng);
#|        if(declared!=actual||actual>=54)return 4;
#|        n++;
#|    }
#|    std::cout<<"Verified "<<n<<" additional private-pivot certificates.\n";return 0;
#|}
#|
# END MEMBER
# BEGIN MEMBER  topology/ALL_INDEPENDENT_BASES.md
#|# A logarithmic distance ceiling for every independent six-site presentation of the 48-qubit seed
#|
#|## Statement
#|
#|Take the published CSS `[[48,8,6]]` code of Aydin, Tamo and Barg on its given 48 physical qubits. Choose **any independent generating set of stabilizers of weight at most six**. For any positive integer $m$, give its Tanner graph an $m$-sheet cover whose lifted X and Z checks commute. Each data-qubit type and each check type then has $m$ copies, and every individual incidence lifts as a bijection between its two fibres. The checks can use arbitrary permutations. The cover need not be connected or regular.
#|
#|The overall quantum distance satisfies
#|
#|```
#|D ≤ max(32, 4 ceil(log base 1.1 of (20m)) + 4).
#|```
#|
#|For the independent presentation underlying the `[[3408,568,16]]` code, **both** CSS sector distances obey the sharper bound
#|
#|```
#|D_X, D_Z ≤ 2 ceil(log base 1.1 of (20m)) + 2.
#|```
#|
#|Here $m$ is the total number of sheets over the 48-qubit graph, so the 3,408-qubit parent has $m=71$. Compositions of covers qualify. The bound also applies to its later covers with arbitrary nonabelian deck groups. In particular its distance cannot be bounded below by a positive constant times the square root of the blocklength on any unbounded sequence of these covers. Previously verified exact finite distances and uniform constant lower bounds are compatible with this upper bound.
#|
#|This theorem addresses independent measurements on these particular 48 original qubits. A redundant generator list may impose additional independent checks after lifting. Such a list has a different Tanner-graph covering problem. Replacing the original code or adding original physical sites also changes the problem.
#|
#|## All candidate bases
#|
#|Each of the published X and Z lists has 24 rows of binary rank 20. Enumerating all $2^{20}$ combinations in each span finds exactly 24 nonidentity stabilizers of weight at most six, all of weight six. Their supports equal the 24 respective published rows. The X and Z lists have no support in common. A mixed six-site stabilizer would have to have its nonidentity X and Z components on exactly the same six sites. Consequently the complete list of candidate nonidentity generators consists of the original 24 X and 24 Z rows. An independent basis has 20 of each. Direct binary elimination gives 4,992 choices per sector and 24,920,064 pairs. Signs and ordering do not change the support argument.
#|
#|## Why degree-one pivots persist in every cover
#|
#|Let $H$ denote the checks that a pure error must commute with, and $O$ its same-sector stabilizer generators. The error space is the binary kernel of $H$, modulo the row span of $O$. If a column $q$ meets a single remaining parity row $a$, the lifted incidence is an invertible permutation matrix. Once the other coordinates are fixed, there is a unique assignment of all copies of $q$ that satisfies the whole $a$ fibre. Remove row type $a$ and coordinate type $q$, retain all other coordinates, and puncture every $O$ row at $q$. A centralizer in the reduced system extends uniquely to one in the original. Puncturing an original stabilizer gives a reduced stabilizer. A nontrivial reduced logical therefore extends to a nontrivial original logical. Undoing a single pivot adds at most as many bits as the reduced error already uses.
#|
#|The script always removes the smallest remaining degree-one coordinate type. For 4,920 of 4,992 choices in each sector this removes all 20 parity types. Start from one physical copy of one surviving data type and reconstruct the original word in reverse. The XOR of its values over each fibre is exactly the base reconstruction, because permutations preserve that XOR. A lifted stabilizer would project into the base stabilizer span. Testing against the complete original opposite row span gives a nontrivial base reconstruction for each of these 4,920 choices, independent of which opposite basis was selected. An upper bound on physical weight is computed without knowing any permutations. If the number of occupied bits of each other type in a pivot row is bounded by $t_i$, the number introduced at its pivot is at most their sum. The maximum, over all these selections, of the best such certified bound is 32 for X parity and 30 for Z parity. This covers 24,914,880 pairs with at least one completely removable parity presentation. Some individual cases admit stronger bounds.
#|
#|## Finding short nontrivial cycles in the other presentations
#|
#|For either type of parity, exactly 36 bases have no pivot and exactly 36 have one pivot before the process stops. The remaining physical types all have degree two or three into the remaining parity checks. Let $E$ be the degree-two types. Every supported coordinate becomes an edge joining the two corresponding lifted parity-check vertices. Any graph cycle satisfies every remaining parity. There are $|E|m$ edges and at most $v m$ active vertices, where $v$ counts the parity types incident to $E$.
#|
#|An opposite stabilizer confined to these graph edges has coefficients $y_a$ on the fibres of the opposite row types. Each $y_a$ is a binary vector of length $m$. Outside $E$ the stabilizer must vanish. At each remaining complementary data type $q$ this gives one vector equation
#|
#|```
#|sum over incidences (a,q) of (P_aq y_a) = 0,
#|```
#|
#|where each $P_{aq}$ is a permutation matrix. If all but one of the row types in an equation are known, that equation determines the remaining row vector in full. A set of $k$ seed row types from which this operation recovers all 20 therefore bounds the dimension of the stabilizer space supported on $E$ by $km$. Coefficient dependencies only lower its actual dimension. The checker finds a seed set, runs this propagation, and verifies the edge surplus (|E|-k-v) for every pair.
#|
#|Choose a set of coordinates on which restriction is injective for the graph-supported stabilizer space. Such an information set of size equal to its dimension is obtained by Gaussian elimination. Delete those at most $km$ edges. Any surviving cycle has a nonzero binary incidence vector supported away from the information set and therefore cannot be a stabilizer. Every tested pair has $|E|-k-v≥1$ in both sectors. Thus at least $(v+1)m$ edges remain on at most $vm$ vertices, where $v≤20$. The average degree is at least $2+2/20=2.1$.
#|
#|Parallel edges give a two-cycle. Otherwise delete leaves and isolated vertices, which preserves or increases this average degree. The irregular Moore bound gives a cycle of length at most $2\lceil\log_{1.1}(20m)\rceil+2$. In the cases with one prior pivot, reconstructing doubles its weight at worst. This proves the stated upper bound. For the 72 by 72 non-fully-peeled pairs, all 5,184 pairs passed the positive surplus test separately in both sectors. In either parity family the margins 1, 2, 3, 4 occur 1,176, 576, 840, 2,592 times respectively.
#|
#|## The exact presentation of the 3,408-qubit parent
#|
#|The original row deletions are X 2, 5, 12, 18 and Z 7, 9, 10, 14, indexed from zero. Each sector starts with 24 degree-two data types and 20 check vertices. In the complement restriction of the opposite 20 row types, two have empty support. Degree-two complementary columns connect 16 other types in one graph. Each of the last two types can be solved from a three-term equation using two types in that connected piece. One vector from the connected piece, plus the two unconstrained vectors, determines all 20 row coefficients. Hence $k=3$ suffices on any cover, and the graph surplus is $24-3-20=1$. There is no pivot cost. Details for both parity matrices are saved in `graph_certificate.json`.
#|
#|## Reproduction and sources
#|
#|Run `python verify_graph.py` with Python 3.10 or newer from any directory. It reads the adjacent public check lists, enumerates the pure stabilizer spans and all independent bases, and compares the full census with the recorded JSON. `python verify_graph.py --record` emits a fresh census in full. All linear algebra is exact over the binary field. The check lists in `coset48.json` contain a link to the source as well as their associated paper.
#|
#|- A. Aydin, I. Tamo and A. Barg, *Breaking the bicycle frame: Coset-based quantum LDPC codes*, 2026. https://arxiv.org/abs/2606.17268
#|- Published 48-qubit parity lists. https://qecchallenge.com/codes/48-8-6-b.html
#|- N. Alon, S. Hoory and N. Linial, *The Moore bound for irregular graphs*, Graphs and Combinatorics 18 (2002), 53–57. https://doi.org/10.1007/s003730200002
#|
#|
# END MEMBER
# BEGIN MEMBER  topology/FULL_REDUNDANT_RATE.md
#|# Encoding-rate obstruction for the full redundant 48-qubit presentation
#|
#|## Result
#|
#|Retain all 24 X and all 24 Z generators in the published 48-qubit CSS instance. In every connected, commuting cover with $m>1$ sheets,
#|
#|$$K\le7m,\qquad N=48m.$$
#|
#|Its rate is at most $7/48$, about 14.58%, for **every** nontrivial sheet count. The original one-sheet code encodes eight qubits. The proof first gives $K\le7m+1$ by counting components and then excludes equality for $m>1$. This complements the separate logarithmic distance obstruction for every independent six-local generating basis on these same 48 qubits.
#|
#|## A dependency measures the cost of connecting sheets
#|
#|In the following argument symbols are binary and $m$-dimensional row-coefficient vectors record the coefficients of all copies of a check type. A row dependency in the lifted X matrix is an assignment to its 24 types such that at each data type the permutation-weighted sum of its three incident row vectors vanishes. The Z sector has the same description.
#|
#|Use the following two sets of row types and three outside row types in each sector, indexed from zero in the original published row order.
#|
#|| Parity | Dependency support $T$ | Outside seeds |
#||---|---|---|
#|| X | 1, 2, 3, 4, 8, 10, 12, 13, 15, 16, 19, 21 | 0, 5, 7 |
#|| Z | 0, 1, 2, 4, 7, 12, 13, 14, 17, 18, 19, 22 | 3, 5, 6 |
#|
#|Each data type has zero or two marked incident rows. The two marked rows are endpoints of an edge labeled by that data type. Each of the two graphs $D_X,D_Z$ so obtained has 12 row vertices, 36 data edges, is connected, and contains data qubit zero. Equivalently, subdivide each edge at its data vertex, which is convenient for choosing the same root in both graphs.
#|
#|At a data type disjoint from $T$, a row dependency satisfies an equation in the three outside row types. Once two of its vectors are known, the third is unique, since the incidence blocks are bijections. Starting from the three displayed outside seeds, nine singleton steps determine all 12 outside row types. The image of the outside restriction of the dependency space thus has dimension at most $3m$. If all outside coefficients vanish, every marked data edge equates the two endpoint values after transporting them to that data. Hence the kernel of this restriction consists exactly of coefficient assignments constant on each connected component of the lifted graph $D_T$. Write $c_T$ for their number. The parity matrix has at most $3m+c_T$ independent row dependencies. Its rank is consequently at least $21m-c_T$.
#|
#|## Why the two dependency graphs witness full connectedness
#|
#|Connect the Tanner graph over its 96 vertices by a spanning tree and relabel fibres independently so all tree incidences have identity permutation. The 288 Tanner edges leave 193 normalized generators. The 192 opposite-check pairs with exactly two common data sites force a square relation: the two length-two paths between those checks give identical fibre permutations. To see this, if an X and a Z copy meet above one of the two data types they must also meet above the other to commute. This works sheet by sheet for arbitrary permutations. No equations are assumed on any of the 12 four-site overlaps.
#|
#|With data qubit zero as a common basepoint, the based loops in $D_X$ and $D_Z$ together generate every normalized generator modulo the 192 compulsory relations. The accompanying finite calculation proves this group statement directly. Construct 25 fundamental loops in each graph using its spanning tree. In a partial permutation action in which these loops fix the distinguished point, give names to the intermediate points of these paths. Labeled edges are invertible. Whenever a complete compulsory relation starts and ends at two named points they must coincide. If exactly one transition is missing in such a relation, both its endpoints are forced. Apply these two inferences to both orientations and all cyclic shifts of each relation. The calculation introduces 48 path vertices, identifies all 48, and proves that each of the 193 generators and its inverse fixes the distinguished point. All identifications hold in every completion of the partial action. Applying the result to the action on cosets of the subgroup generated by the 50 based loops proves that the subgroup is the entire group. This uses the raw Tanner generators directly and does not require a search limit or a simplification of the group presentation.
#|
#|In any connected $m$-sheet Tanner cover the full monodromy is transitive. The components above each of the two dependency graphs biject with its subgroup orbits on the common root fibre. Add a spanning forest on the sheets within each partition into orbits. Their union is connected because the two subgroups together generate all normalized moves. The two forests have $m-c_X$ and $m-c_Z$ edges, and any connected graph on $m$ vertices requires at least $m-1$ edges. This proves
#|
#|$$(m-c_X)+(m-c_Z)\ge m-1.$$
#|
#|Summing the two parity rank bounds gives $r_X+r_Z\ge 42m-c_X-c_Z\ge41m-1$. The CSS dimension formula $K=48m-r_X-r_Z$ gives the first ceiling.
#|
#|## Excluding equality for every nontrivial connected cover
#|
#|Write $\Delta_X=r_X-20m$ and $\Delta_Z=r_Z-20m$. Suppose their sum equals its first lower bound, $m-1$. For any two certified dependency supports whose based loops generate a transitive joint action, form the bipartite multigraph with an X-orbit and a Z-orbit as vertices, and one edge for each root sheet, joining its two orbits. The graph is connected. The rank inequalities force $c_X+c_Z\ge m+1$; connectedness forces $c_X+c_Z\le m+1$. It has $m$ edges and $m+1$ vertices, so it is a tree. In particular two distinct sheets never lie in the same X-orbit and the same Z-orbit for this pair.
#|
#|Any based word belonging to both of those subgroups therefore fixes every sheet. Its evaluation sends each sheet to one lying in the very same two orbits, whose intersection is a singleton. This implication holds for every valid choice of the two dependency supports, common root, and word, provided the subgroups generate the entire normalized group modulo the relations already obtained.
#|
#|The 22 subgroup-pair certificates in **strict_cases.json** implement the implication in two rounds. The first 21 pairs prove 213 normalized words globally trivial conditional on equality. Given those consequences, one more pair proves 121 additional words globally trivial. For each pair the verifier checks the outside-row forcing count, independently folds each of the two based subgroups to certify membership of every listed word, and folds their union to certify that it generates all normalized moves. A word proven globally trivial is imposed as a relation at every vertex in the next round. A final fold with no based subgroup assumptions then forces all 193 generators to be identity. This would make every sheet a separate component when $m>1$. Equality is impossible, so $\Delta_X+\Delta_Z\ge m$ for every connected $m>1$. This proves the strict finite rate ceiling $K\le7m$.
#|
#|This also addresses arbitrary disconnected covers for the asymptotic rate-and-distance question. If such a cover has a one-sheet component, that component supplies a logical of weight six. If all its components have more than one sheet, summing their encoding-dimension bounds gives rate at most $7/48$.
#|
#|Run **python verify_strict.py** to replay the strict inequality in addition to the initial rate proof.
#|
#|
#|## Reproduction
#|
#|Run **python verify_redundant.py** with Python 3.10 or later. It checks the published lists, constructs both dependency graphs and their 50 based loops, rebuilds the entire 193-generator folding proof, and compares the outcome with the recorded **redundant_certificate.json**. With **--record**, it writes the calculated certificate to standard output. No nonstandard package is used.
#|
#|The original code comes from Arda Aydin, Itzhak Tamo and Alexander Barg, *Breaking the bicycle frame: Coset-based quantum LDPC codes* (2026). https://arxiv.org/abs/2606.17268
#|
#|Parity lists: https://qecchallenge.com/codes/48-8-6-b.html
#|
#|
#|## Four sheets, including primitive permutation groups
#|
#|There is a stronger finite consequence when $m=4$. The previously checked complete small-cover census of these same full lists gives $K_2\le12$ and $K_3\le16$ for connected two- and three-sheet actions respectively. These finite inputs are recorded in the earlier replay as **all_c2.json**, **cyclic3.json** and **all_s3.json**.
#|
#|Consider a transitive permutation group on four physical sheets. If it preserves a partition into two pairs, the binary permutation module on the sheets has an invariant subspace of words constant on each pair, isomorphic to the two-sheet module on pairs. The quotient, obtained by taking pair parities, is a second copy of the same module. Every incidence is a group permutation preserving that filtration. In block triangular form, the ranks of both physical parity matrices are at least the sums of their factor ranks. The quotient on the two pairs gives a connected commuting two-sheet code. Therefore $K_4\le2K_2\le24$.
#|
#|Otherwise the action is transitive on the three partitions into two pairs, since any intransitive action on three objects has a fixed object. In the four-sheet binary permutation module the line of all ones is contained in the even-weight submodule. Both the line and the quotient by even-weight words are trivial. The two-dimensional middle factor consists of zero and the three complementary-pair partitions: its nonzero elements are the three classes of pairs of two-site indicators differing by all ones. The three-sheet binary permutation module on those partitions is trivial plus this middle factor, because the three-site sum map splits over the binary field. All CSS checks on the middle factor follow by passage to a subquotient, and the trivial factors commute at base level. The resulting three-sheet action thus gives a connected commuting cover. The same rank inequality gives $K_4\le K_1+K_3\le8+16=24$. This includes nonregular primitive four-sheet actions.
#|
#|
# END MEMBER
# BEGIN MEMBER  topology/coset48.json
#|{
#|  "source": "https://qecchallenge.com/codes/48-8-6-b.html",
#|  "paper": "https://arxiv.org/abs/2606.17268",
#|  "X": [
#|    [
#|      0,
#|      8,
#|      14,
#|      24,
#|      40,
#|      42
#|    ],
#|    [
#|      1,
#|      9,
#|      19,
#|      25,
#|      43,
#|      45
#|    ],
#|    [
#|      0,
#|      2,
#|      20,
#|      26,
#|      27,
#|      46
#|    ],
#|    [
#|      3,
#|      16,
#|      21,
#|      27,
#|      32,
#|      34
#|    ],
#|    [
#|      4,
#|      5,
#|      17,
#|      28,
#|      33,
#|      46
#|    ],
#|    [
#|      5,
#|      6,
#|      16,
#|      29,
#|      30,
#|      47
#|    ],
#|    [
#|      2,
#|      6,
#|      12,
#|      30,
#|      36,
#|      38
#|    ],
#|    [
#|      7,
#|      18,
#|      23,
#|      31,
#|      37,
#|      47
#|    ],
#|    [
#|      2,
#|      7,
#|      8,
#|      32,
#|      33,
#|      35
#|    ],
#|    [
#|      3,
#|      9,
#|      23,
#|      24,
#|      33,
#|      41
#|    ],
#|    [
#|      4,
#|      10,
#|      12,
#|      34,
#|      35,
#|      40
#|    ],
#|    [
#|      11,
#|      13,
#|      22,
#|      26,
#|      35,
#|      41
#|    ],
#|    [
#|      3,
#|      12,
#|      13,
#|      36,
#|      37,
#|      39
#|    ],
#|    [
#|      1,
#|      8,
#|      13,
#|      25,
#|      37,
#|      44
#|    ],
#|    [
#|      14,
#|      15,
#|      22,
#|      38,
#|      39,
#|      43
#|    ],
#|    [
#|      10,
#|      15,
#|      20,
#|      29,
#|      39,
#|      44
#|    ],
#|    [
#|      9,
#|      15,
#|      16,
#|      26,
#|      28,
#|      40
#|    ],
#|    [
#|      1,
#|      10,
#|      17,
#|      27,
#|      41,
#|      42
#|    ],
#|    [
#|      11,
#|      18,
#|      19,
#|      28,
#|      32,
#|      42
#|    ],
#|    [
#|      0,
#|      5,
#|      19,
#|      29,
#|      31,
#|      43
#|    ],
#|    [
#|      11,
#|      20,
#|      21,
#|      30,
#|      44,
#|      45
#|    ],
#|    [
#|      7,
#|      17,
#|      21,
#|      31,
#|      36,
#|      45
#|    ],
#|    [
#|      6,
#|      18,
#|      22,
#|      24,
#|      34,
#|      46
#|    ],
#|    [
#|      4,
#|      14,
#|      23,
#|      25,
#|      38,
#|      47
#|    ]
#|  ],
#|  "Z": [
#|    [
#|      0,
#|      9,
#|      22,
#|      24,
#|      26,
#|      43
#|    ],
#|    [
#|      1,
#|      13,
#|      23,
#|      25,
#|      37,
#|      41
#|    ],
#|    [
#|      2,
#|      11,
#|      16,
#|      26,
#|      30,
#|      32
#|    ],
#|    [
#|      2,
#|      3,
#|      17,
#|      27,
#|      33,
#|      36
#|    ],
#|    [
#|      4,
#|      16,
#|      18,
#|      28,
#|      34,
#|      47
#|    ],
#|    [
#|      5,
#|      15,
#|      19,
#|      28,
#|      29,
#|      43
#|    ],
#|    [
#|      5,
#|      6,
#|      20,
#|      29,
#|      30,
#|      46
#|    ],
#|    [
#|      7,
#|      19,
#|      21,
#|      31,
#|      32,
#|      45
#|    ],
#|    [
#|      3,
#|      8,
#|      18,
#|      24,
#|      32,
#|      37
#|    ],
#|    [
#|      4,
#|      8,
#|      9,
#|      25,
#|      33,
#|      40
#|    ],
#|    [
#|      3,
#|      10,
#|      22,
#|      34,
#|      39,
#|      41
#|    ],
#|    [
#|      8,
#|      10,
#|      11,
#|      35,
#|      42,
#|      44
#|    ],
#|    [
#|      6,
#|      12,
#|      21,
#|      30,
#|      34,
#|      36
#|    ],
#|    [
#|      7,
#|      12,
#|      13,
#|      35,
#|      36,
#|      37
#|    ],
#|    [
#|      6,
#|      14,
#|      23,
#|      24,
#|      38,
#|      47
#|    ],
#|    [
#|      12,
#|      14,
#|      15,
#|      38,
#|      39,
#|      40
#|    ],
#|    [
#|      0,
#|      10,
#|      16,
#|      27,
#|      29,
#|      40
#|    ],
#|    [
#|      9,
#|      11,
#|      17,
#|      28,
#|      41,
#|      45
#|    ],
#|    [
#|      0,
#|      17,
#|      18,
#|      31,
#|      42,
#|      46
#|    ],
#|    [
#|      1,
#|      14,
#|      19,
#|      25,
#|      42,
#|      43
#|    ],
#|    [
#|      13,
#|      15,
#|      20,
#|      26,
#|      39,
#|      44
#|    ],
#|    [
#|      1,
#|      20,
#|      21,
#|      27,
#|      44,
#|      45
#|    ],
#|    [
#|      2,
#|      4,
#|      22,
#|      35,
#|      38,
#|      46
#|    ],
#|    [
#|      5,
#|      7,
#|      23,
#|      31,
#|      33,
#|      47
#|    ]
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  topology/graph_certificate.json
#|{
#|  "source_sha256": "e369d9510c38944c227541102030d2358e0d3f2d5d7623227a3effa8166485ca",
#|  "ranks": [
#|    20,
#|    20
#|  ],
#|  "pure_stabilizers_of_weight_at_most_six": [
#|    24,
#|    24
#|  ],
#|  "common_six_site_supports": 0,
#|  "row_selections": {
#|    "X": {
#|      "total": 4992,
#|      "fully_peeled": 4920,
#|      "full_peel_unit_lift_upper_limits": {
#|        "6": 1106,
#|        "8": 1200,
#|        "10": 1078,
#|        "12": 646,
#|        "14": 435,
#|        "16": 244,
#|        "18": 97,
#|        "20": 74,
#|        "22": 10,
#|        "24": 18,
#|        "26": 4,
#|        "28": 5,
#|        "30": 1,
#|        "32": 2
#|      },
#|      "partly_peeled": {
#|        "0": 36,
#|        "1": 36
#|      }
#|    },
#|    "Z": {
#|      "total": 4992,
#|      "fully_peeled": 4920,
#|      "full_peel_unit_lift_upper_limits": {
#|        "6": 1448,
#|        "8": 1191,
#|        "10": 896,
#|        "12": 581,
#|        "14": 370,
#|        "16": 192,
#|        "18": 115,
#|        "20": 61,
#|        "22": 31,
#|        "24": 15,
#|        "26": 11,
#|        "28": 7,
#|        "30": 2
#|      },
#|      "partly_peeled": {
#|        "0": 36,
#|        "1": 36
#|      }
#|    }
#|  },
#|  "positive_graph_margins": {
#|    "X_parity": {
#|      "1": 1176,
#|      "2": 576,
#|      "3": 840,
#|      "4": 2592
#|    },
#|    "Z_parity": {
#|      "1": 1176,
#|      "2": 576,
#|      "3": 840,
#|      "4": 2592
#|    }
#|  },
#|  "named_71_parent": {
#|    "X_parity": {
#|      "parity_rows_removed": [
#|        2,
#|        5,
#|        12,
#|        18
#|      ],
#|      "other_rows_removed": [
#|        7,
#|        9,
#|        10,
#|        14
#|      ],
#|      "peels": 0,
#|      "degree_two_edge_types": [
#|        0,
#|        2,
#|        3,
#|        5,
#|        6,
#|        11,
#|        12,
#|        13,
#|        16,
#|        18,
#|        19,
#|        20,
#|        26,
#|        27,
#|        28,
#|        29,
#|        30,
#|        32,
#|        36,
#|        37,
#|        39,
#|        42,
#|        46,
#|        47
#|      ],
#|      "active_parity_types": 20,
#|      "arbitrary_opposite_row_indices_in_kept_order": [
#|        0,
#|        2,
#|        6
#|      ],
#|      "upper_bound_supported_stabilizer_dimension_per_sheet": 3,
#|      "cycle_edge_excess_per_sheet": 1
#|    },
#|    "Z_parity": {
#|      "parity_rows_removed": [
#|        7,
#|        9,
#|        10,
#|        14
#|      ],
#|      "other_rows_removed": [
#|        2,
#|        5,
#|        12,
#|        18
#|      ],
#|      "peels": 0,
#|      "degree_two_edge_types": [
#|        3,
#|        4,
#|        6,
#|        7,
#|        8,
#|        9,
#|        10,
#|        14,
#|        19,
#|        21,
#|        22,
#|        23,
#|        24,
#|        25,
#|        31,
#|        32,
#|        33,
#|        34,
#|        38,
#|        39,
#|        40,
#|        41,
#|        45,
#|        47
#|      ],
#|      "active_parity_types": 20,
#|      "arbitrary_opposite_row_indices_in_kept_order": [
#|        0,
#|        7,
#|        19
#|      ],
#|      "upper_bound_supported_stabilizer_dimension_per_sheet": 3,
#|      "cycle_edge_excess_per_sheet": 1
#|    }
#|  },
#|  "paired_margins_for_unpeeled_or_single_pivot_selections": {
#|    "(1, 1)": 384,
#|    "(1, 2)": 48,
#|    "(1, 3)": 384,
#|    "(1, 4)": 1152,
#|    "(2, 2)": 168,
#|    "(2, 3)": 192,
#|    "(2, 4)": 576,
#|    "(3, 3)": 120,
#|    "(3, 4)": 864,
#|    "(4, 4)": 1296
#|  },
#|  "paired_selections": 24920064,
#|  "pairs_with_a_constant_bound": 24914880,
#|  "pairs_checked_by_graph_in_both_sectors": 5184
#|}
#|
# END MEMBER
# BEGIN MEMBER  topology/redundant_certificate.json
#|{
#|  "root_qubit": 0,
#|  "tree_normalized_generator_count": 193,
#|  "opposite_check_overlap_histogram": {
#|    "0": 372,
#|    "2": 192,
#|    "4": 12
#|  },
#|  "enforced_two_overlap_squares": 192,
#|  "X_dependency_support": [
#|    1,
#|    2,
#|    3,
#|    4,
#|    8,
#|    10,
#|    12,
#|    13,
#|    15,
#|    16,
#|    19,
#|    21
#|  ],
#|  "Z_dependency_support": [
#|    0,
#|    1,
#|    2,
#|    4,
#|    7,
#|    12,
#|    13,
#|    14,
#|    17,
#|    18,
#|    19,
#|    22
#|  ],
#|  "X_outside_seeds": [
#|    0,
#|    5,
#|    7
#|  ],
#|  "Z_outside_seeds": [
#|    3,
#|    5,
#|    6
#|  ],
#|  "X_outside_singleton_steps": [
#|    [
#|      11,
#|      23
#|    ],
#|    [
#|      2,
#|      14
#|    ],
#|    [
#|      5,
#|      9
#|    ],
#|    [
#|      6,
#|      22
#|    ],
#|    [
#|      0,
#|      6
#|    ],
#|    [
#|      3,
#|      18
#|    ],
#|    [
#|      4,
#|      11
#|    ],
#|    [
#|      1,
#|      20
#|    ],
#|    [
#|      9,
#|      17
#|    ]
#|  ],
#|  "Z_outside_singleton_steps": [
#|    [
#|      1,
#|      23
#|    ],
#|    [
#|      7,
#|      16
#|    ],
#|    [
#|      6,
#|      21
#|    ],
#|    [
#|      5,
#|      20
#|    ],
#|    [
#|      4,
#|      15
#|    ],
#|    [
#|      8,
#|      9
#|    ],
#|    [
#|      9,
#|      10
#|    ],
#|    [
#|      0,
#|      8
#|    ],
#|    [
#|      2,
#|      11
#|    ]
#|  ],
#|  "X_connected_graph": {
#|    "check_vertices": 12,
#|    "qubit_edges": 36,
#|    "fundamental_loops": 25
#|  },
#|  "Z_connected_graph": {
#|    "check_vertices": 12,
#|    "qubit_edges": 36,
#|    "fundamental_loops": 25
#|  },
#|  "folding": {
#|    "introduced_path_vertices": 48,
#|    "identified_classes": 1,
#|    "sweeps": 2,
#|    "fixed_generator_count": 193
#|  },
#|  "rank_gain_lower_bound": "m-1",
#|  "connected_K_upper_bound": "7m+1"
#|}
#|
# END MEMBER
# BEGIN MEMBER  topology/strict_cases.json
#|[[0,0,875489,10959442,32774,13,[[-152],[-141,-4],[-137,67],[-135,67],[-131],[-129],[-123,-7],[-121,-7],[-120,-7],[-119,-7],[-97,12],[-94,12],[-71,-7],[-68,67],[-67,-107],[-67,-104],[-58,15],[-48,15],[-38],[-35],[-32,12],[-17],[-16,15],[-15,-185],[-15,-159],[-15,-130],[-15,-125],[-14,-7],[-12,-161],[-12,-160],[-12,-124],[-12,-37],[-5],[-1,-166],[-1,-165],[-1,-157],[-1,-52],[-1,-51],[-1,-49],[4,-8],[7,-154],[7,-92],[7,-90],[7,-10]]],[0,0,875489,13476922,32774,69,[[-99,12],[-34]]],[0,0,11143019,1457633,148,522,[[-161,-6],[-160,-6],[-147,-2],[-146,65],[-144,65],[-124,-6],[-116,-6],[-114,-6],[-106],[-66,65],[-37,-6],[-36,-6],[-21,-133],[-21,-33],[-9,-6],[2,-98],[2,-95],[2,-87],[2,-73],[2,-56],[2,-3],[6,-97],[6,-94],[6,-88],[6,-85],[6,-78],[6,-74],[6,-53],[6,-50],[6,-47],[6,-32],[6,-12],[52,-166],[52,-165]]],[0,0,11143019,5140631,148,104,[[-172,39],[-169,39],[-43,39],[-40,39]]],[0,0,15871173,11601843,50,76,[[-181,22],[-180,22],[-179,22],[-159,-16],[-125,-16],[-79,22],[-41,22],[-22,-178],[3,-87],[3,-56],[7,-46],[16,-58],[44,-82],[44,-80]]],[0,0,15871173,8639661,50,322,[[-181,41],[-180,41],[-179,41],[-153,-26],[-149,-26],[-138,-3],[-79,41],[-69,-26]]],[0,0,5778350,10959442,1041,13,[[-171],[-133],[-57,15],[-33],[-23],[-21]]],[0,0,8630901,1457633,386,522,[[99,-174]]],[0,0,2733342,1457633,161,522,[[3,-98],[3,-95],[3,-73]]],[0,1,10968202,15289029,21,266,[[-170],[39,-172],[39,-169],[39,-43],[39,-40],[41,-181],[41,-180],[41,-179]]],[0,1,11143019,5786998,148,521,[[42,-83],[80,-82]]],[0,1,15871173,11601843,50,76,[[-178,-22],[22,-181],[22,-180],[22,-179],[22,-79],[22,-41]]],[0,3,10968202,8168329,21,70,[[-153,69],[-149,69],[-142,-20],[-139,-20],[-88,6],[-85,6],[-78,6],[-74,6],[-62,-20],[-53,6],[-47,6],[-6,-116],[-6,-114],[-6,-36],[-6,-9],[20,-118],[20,-115]]],[0,3,10968202,9824588,21,35,[[7,-8]]],[0,3,11143019,1457633,148,522,[[-113,109],[-112,60],[-110,60],[-97,6],[-94,6],[-50,6],[-32,6],[-12,6],[-6,-161],[-6,-160],[-6,-124],[-6,-37]]],[0,3,11143019,5786998,148,521,[[-112,110],[-83,42]]],[0,3,8630901,1457633,386,522,[[-177,-18]]],[0,4,10968202,15289029,21,266,[[-190],[-154,7],[-104],[-92,7],[-90,7],[-68],[-59,-52],[-26,-153],[-26,-149],[-26,-69],[-15,-146],[-15,-144],[-15,-66],[-15,-65],[-10,7],[-8,7],[-7,-123],[-7,-121],[-7,-120],[-7,-119],[-7,-71],[-7,-14],[52,-64]]],[0,4,15871173,11601843,50,76,[[-161,-12],[-160,-12],[-124,-12],[-46,7],[-37,-12],[12,-97],[12,-94],[12,-32],[70,-98],[70,-95],[70,-73],[189,-191]]],[0,4,8176977,11601843,518,76,[[73,-98],[73,-95],[100,-103]]],[0,5,875489,10959442,32774,13,[[-191],[-166,-1],[-165,-1],[-157,-1],[-98,73],[-95,73],[-52,-1],[-51,-1],[-49,-1],[-31,30]]],[1,0,875489,1457633,32774,522,[[-185],[-181],[-180],[-179],[-178],[-177],[-174],[-173],[-172],[-169],[-166],[-165],[-161],[-160],[-159],[-157],[-154],[-153],[-150],[-149],[-147],[-146],[-144],[-142],[-141],[-140],[-139],[-138],[-134],[-130],[-125],[-124],[-123],[-121],[-120],[-119],[-118],[-116],[-115],[-114],[-113],[-112],[-110],[-109],[-103],[-100],[-99],[-98],[-97],[-95],[-94],[-92],[-90],[-88],[-87],[-85],[-83],[-82],[-80],[-79],[-78],[-74],[-73],[-71],[-70],[-69],[-66],[-65],[-64],[-63],[-62],[-60],[-59],[-58],[-57],[-56],[-55],[-54],[-53],[-52],[-51],[-50],[-49],[-48],[-47],[-46],[-45],[-44],[-43],[-42],[-41],[-40],[-39],[-37],[-36],[-32],[-31],[-30],[-29],[-28],[-27],[-26],[-25],[-24],[-22],[-20],[-18],[-16],[-15],[-14],[-12],[-11],[-10],[-9],[-8],[-7],[-6],[-4],[-3],[-2],[-1]]]]
#|
# END MEMBER
# BEGIN MEMBER  topology/verify_graph.py
#|"""Reproduce the all-independent-presentation logarithmic obstruction using Python 3.10+."""
#|from collections import Counter
#|from itertools import combinations
#|from pathlib import Path
#|import argparse
#|import hashlib
#|import json
#|
#|HERE = Path(__file__).resolve().parent
#|
#|
#|def mask(sites):
#|    return sum(1 << site for site in sites)
#|
#|
#|def indices(bits):
#|    while bits:
#|        bit = bits & -bits
#|        yield bit.bit_length() - 1
#|        bits ^= bit
#|
#|
#|def reduced(word, pivots):
#|    while word:
#|        leading = word.bit_length() - 1
#|        if leading not in pivots:
#|            return word
#|        word ^= pivots[leading]
#|    return 0
#|
#|
#|def basis(rows):
#|    pivots = {}
#|    for row in rows:
#|        word = reduced(row, pivots)
#|        if word:
#|            pivots[word.bit_length() - 1] = word
#|    return pivots
#|
#|
#|def independent_deletions(matrix):
#|    words = list(map(mask, matrix))
#|    for deleted in combinations(range(24), 4):
#|        if len(basis(w for i, w in enumerate(words) if i not in deleted)) == 20:
#|            yield deleted
#|
#|
#|def check_short_stabilizers(matrix):
#|    generators = list(basis(map(mask, matrix)).values())
#|    short = set()
#|    word = 0
#|    for index in range(1, 1 << len(generators)):
#|        word ^= generators[(index & -index).bit_length() - 1]
#|        if word.bit_count() <= 6:
#|            short.add(word)
#|    assert short == set(map(mask, matrix))
#|    assert all(w.bit_count() == 6 for w in short)
#|    return short
#|
#|
#|def peel(rows):
#|    active = set(range(len(rows)))
#|    sites = set(range(48))
#|    incidences = {q: {i for i, row in enumerate(rows) if q in row} for q in sites}
#|    steps = []
#|    while True:
#|        q = next((q for q in sorted(sites) if len(incidences[q]) == 1), None)
#|        if q is None:
#|            break
#|        check, = incidences[q]
#|        steps.append((q, check))
#|        sites.remove(q)
#|        active.remove(check)
#|        for j in rows[check]:
#|            incidences[j].discard(check)
#|    return steps, sites, [set(rows[i]) & sites for i in sorted(active)]
#|
#|
#|def unpeel_unit(rows, steps, q):
#|    # Counts bound the possible number of data bits of each type in any lift.
#|    counts = {q: 1}
#|    word = 1 << q
#|    for pivot, check in reversed(steps):
#|        others = set(rows[check]) - {pivot}
#|        counts[pivot] = sum(counts.get(p, 0) for p in others)
#|        if (mask(others) & word).bit_count() % 2:
#|            word |= 1 << pivot
#|    assert all((word & mask(row)).bit_count() % 2 == 0 for row in rows)
#|    return word, sum(counts.values())
#|
#|
#|def presentations(raw, other):
#|    opposite_pivots = basis(map(mask, other))
#|    fixed, remaining = {}, {}
#|    for removed in independent_deletions(raw):
#|        rows = [r for j, r in enumerate(raw) if j not in removed]
#|        steps, sites, current = peel(rows)
#|        if not current:
#|            witnesses = []
#|            for q in sites:
#|                word, cost = unpeel_unit(rows, steps, q)
#|                if reduced(word, opposite_pivots):
#|                    witnesses.append((cost, q, word))
#|            assert witnesses
#|            fixed[removed] = min(witnesses)[0]
#|        else:
#|            assert len(steps) in (0, 1)
#|            degree = {q: sum(q in row for row in current) for q in sites}
#|            assert set(degree.values()) <= {2, 3}
#|            edges = {q for q in sites if degree[q] == 2}
#|            vertices = sum(bool(row & edges) for row in current)
#|            remaining[removed] = (rows, steps, sites, edges, vertices)
#|    return fixed, remaining
#|
#|
#|def grow(known, equations):
#|    while True:
#|        old = known
#|        for row in equations:
#|            missing = row & ~known
#|            if missing and (missing & (missing - 1)) == 0:
#|                known |= missing
#|        if known == old:
#|            return known
#|
#|
#|def forcing_seeds(opposite, complement):
#|    # A seed records one arbitrary vector of m bits. The rest are determined
#|    # by solving equations with exactly one unknown type in every fibre.
#|    n = len(opposite)
#|    all_types = (1 << n) - 1
#|    equations = [mask(i for i, row in enumerate(opposite) if q in row)
#|                 for q in sorted(complement)]
#|    present = 0
#|    for equation in equations:
#|        present |= equation
#|    free = all_types ^ present
#|    initial = grow(free, equations)
#|    graph = [eq for eq in equations if eq.bit_count() == 2]
#|    seen = initial
#|    candidates = []
#|    for i in indices(all_types ^ initial):
#|        if seen & (1 << i):
#|            continue
#|        candidates.append(i)
#|        seen |= grow(1 << i, graph)
#|    for k in range(len(candidates) + 1):
#|        for extra in combinations(candidates, k):
#|            seeds = free | mask(extra)
#|            if grow(seeds, equations) == all_types:
#|                return list(indices(seeds))
#|    raise AssertionError("using all row types must suffice")
#|
#|
#|def summarize():
#|    source = (HERE / 'coset48.json').read_bytes()
#|    data = json.loads(source)
#|    X, Z = data['X'], data['Z']
#|    assert all((mask(x) & mask(z)).bit_count() % 2 == 0 for x in X for z in Z)
#|    short_x = check_short_stabilizers(X)
#|    short_z = check_short_stabilizers(Z)
#|    assert short_x.isdisjoint(short_z)
#|    records = {'X': presentations(X, Z), 'Z': presentations(Z, X)}
#|    output = {
#|        'source_sha256': hashlib.sha256(source).hexdigest(),
#|        'ranks': [len(basis(map(mask, M))) for M in (X, Z)],
#|        'pure_stabilizers_of_weight_at_most_six': [len(short_x), len(short_z)],
#|        'common_six_site_supports': len(short_x & short_z),
#|        'row_selections': {}, 'positive_graph_margins': {},
#|    }
#|    for name, (fixed, rest) in records.items():
#|        assert len(fixed) == 4920 and len(rest) == 72
#|        output['row_selections'][name] = {
#|            'total': len(fixed) + len(rest),
#|            'fully_peeled': len(fixed),
#|            'full_peel_unit_lift_upper_limits': dict(sorted(Counter(fixed.values()).items())),
#|            'partly_peeled': dict(sorted(Counter(len(v[1]) for v in rest.values()).items()))
#|        }
#|    all_margins = {}
#|    named = {'X': (2, 5, 12, 18), 'Z': (7, 9, 10, 14)}
#|    output['named_71_parent'] = {}
#|    for tag, other in [('X', 'Z'), ('Z', 'X')]:
#|        table = {}
#|        for r, (rows, steps, sites, edges, vertices) in records[tag][1].items():
#|            for s, (opp, *_) in records[other][1].items():
#|                seeds = forcing_seeds(opp, sites - edges)
#|                excess = len(edges) - len(seeds) - vertices
#|                assert excess >= 1 and vertices <= 20
#|                table[r, s] = excess
#|                if r == named[tag] and s == named[other]:
#|                    output['named_71_parent'][tag + '_parity'] = {
#|                        'parity_rows_removed': r, 'other_rows_removed': s,
#|                        'peels': len(steps), 'degree_two_edge_types': sorted(edges),
#|                        'active_parity_types': vertices,
#|                        'arbitrary_opposite_row_indices_in_kept_order': seeds,
#|                        'upper_bound_supported_stabilizer_dimension_per_sheet': len(seeds),
#|                        'cycle_edge_excess_per_sheet': excess
#|                    }
#|        all_margins[tag] = table
#|        output['positive_graph_margins'][tag + '_parity'] = dict(sorted(Counter(table.values()).items()))
#|    pairs = Counter(tuple(sorted((v, all_margins['Z'][s, r])))
#|                    for (r, s), v in all_margins['X'].items())
#|    output['paired_margins_for_unpeeled_or_single_pivot_selections'] = {str(k): v for k, v in sorted(pairs.items())}
#|    output['paired_selections'] = 4992 ** 2
#|    output['pairs_with_a_constant_bound'] = 4992 ** 2 - 72 ** 2
#|    output['pairs_checked_by_graph_in_both_sectors'] = 72 ** 2
#|    return output
#|
#|
#|if __name__ == '__main__':
#|    parser = argparse.ArgumentParser(description=__doc__)
#|    parser.add_argument('--record', action='store_true', help='print calculated result without loading the saved result')
#|    args = parser.parse_args()
#|    result = json.dumps(summarize(), indent=2) + '\n'
#|    if args.record:
#|        print(result, end='')
#|    else:
#|        assert json.loads(result) == json.loads((HERE / 'graph_certificate.json').read_text())
#|        print('Passed 2 x 2^20 stabilizers, 2 x 4,992 bases and both sectors of 5,184 graph pairs.')
#|
#|
# END MEMBER
# BEGIN MEMBER  topology/verify_redundant.py
#|"""Certify the rank ceiling for connected covers of the full redundant 48-qubit seed."""
#|from collections import Counter, defaultdict, deque
#|from pathlib import Path
#|import argparse
#|import json
#|
#|HERE = Path(__file__).resolve().parent
#|X_SUPPORT = [1, 2, 3, 4, 8, 10, 12, 13, 15, 16, 19, 21]
#|Z_SUPPORT = [0, 1, 2, 4, 7, 12, 13, 14, 17, 18, 19, 22]
#|X_OUTSIDE_SEEDS = [0, 5, 7]
#|Z_OUTSIDE_SEEDS = [3, 5, 6]
#|
#|
#|def inverse(word):
#|    return tuple(-s for s in reversed(word))
#|
#|
#|def reduce_word(word):
#|    out = []
#|    for g in word:
#|        if g == 0:
#|            continue
#|        if out and out[-1] == -g:
#|            out.pop()
#|        else:
#|            out.append(g)
#|    return tuple(out)
#|
#|
#|def presentation(X, Z):
#|    # Vertices 0..47 are data and 48..95 are checks. Gauge a spanning tree
#|    # so that its edges are identity. Every other oriented edge is a generator.
#|    rows = X + Z
#|    parent = list(range(48 + len(rows)))
#|
#|    def rep(i):
#|        while parent[i] != i:
#|            parent[i] = parent[parent[i]]
#|            i = parent[i]
#|        return i
#|
#|    labels = {}
#|    generators = 0
#|    for a, row in enumerate(rows):
#|        for q in row:
#|            i, j = rep(48 + a), rep(q)
#|            if i != j:
#|                parent[i] = j
#|                labels[a, q] = 0
#|            else:
#|                generators += 1
#|                labels[a, q] = generators
#|    assert len({rep(i) for i in range(len(parent))}) == 1
#|    square_words = []
#|    overlaps = Counter()
#|    for a, x in enumerate(X):
#|        for b0, z in enumerate(Z):
#|            shared = sorted(set(x) & set(z))
#|            overlaps[len(shared)] += 1
#|            if len(shared) == 2:
#|                q, r = shared
#|                b = b0 + len(X)
#|                word = reduce_word((labels[a, q], -labels[b, q],
#|                                    labels[b, r], -labels[a, r]))
#|                assert word
#|                square_words.append(word)
#|    return generators, labels, square_words, dict(sorted(overlaps.items()))
#|
#|
#|def dependency_graph(rows, selection, seeds):
#|    selected = set(selection)
#|    all_rows = set(range(len(rows)))
#|    triples = [tuple(i for i, row in enumerate(rows) if q in row) for q in range(48)]
#|    edges = []
#|    outside_equations = []
#|    for q, near in enumerate(triples):
#|        active = tuple(i for i in near if i in selected)
#|        assert len(active) in (0, 2)
#|        if active:
#|            edges.append((q, active))
#|        else:
#|            outside_equations.append(set(near))
#|
#|    # Determine the row coefficients outside the dependency support using
#|    # three free m-bit vectors and singleton elimination over any permuted lift.
#|    known = set(seeds)
#|    trace = []
#|    while True:
#|        move = next(((j, eq - known) for j, eq in enumerate(outside_equations)
#|                     if len(eq - known) == 1), None)
#|        if move is None:
#|            break
#|        j, singleton = move
#|        row, = singleton
#|        trace.append([j, row])
#|        known.add(row)
#|    assert known == all_rows - selected
#|    return edges, trace
#|
#|
#|def based_loops(edges, labels, x_offset, root_qubit=0):
#|    # A spanning tree of the selected dependency graph yields all fundamental loops.
#|    adj = defaultdict(list)
#|    for q, pair in edges:
#|        for index in pair:
#|            a = 48 + x_offset + index
#|            edge = labels[x_offset + index, q]
#|            path = (edge,) if edge else ()
#|            adj[a].append((q, path))
#|            adj[q].append((a, inverse(path)))
#|    paths = {root_qubit: ()}
#|    queue = deque([root_qubit])
#|    while queue:
#|        a = queue.popleft()
#|        for b, word in adj[a]:
#|            if b not in paths:
#|                paths[b] = reduce_word(paths[a] + word)
#|                queue.append(b)
#|    assert len(paths) == len(adj)
#|    generators = set()
#|    for q, pair in edges:
#|        for index in pair:
#|            a = 48 + x_offset + index
#|            g = labels[x_offset + index, q]
#|            loop = reduce_word(paths[a] + (g,) + inverse(paths[q]))
#|            if loop:
#|                generators.add(min(loop, inverse(loop)))
#|    return sorted(generators, key=lambda w: (len(w), w))
#|
#|
#|class ForcedPaths:
#|    """A partial permutation action. Every inference holds in every possible completion."""
#|
#|    def __init__(self, n):
#|        self.n = n
#|        self.parent = []
#|        self.edges = []
#|        self.updates = 0
#|        self.new()
#|
#|    def new(self):
#|        i = len(self.parent)
#|        self.parent.append(i)
#|        self.edges.append({})
#|        return i
#|
#|    def rep(self, a):
#|        while self.parent[a] != a:
#|            self.parent[a] = self.parent[self.parent[a]]
#|            a = self.parent[a]
#|        return a
#|
#|    def step(self, a, g):
#|        target = self.edges[self.rep(a)].get(g)
#|        return None if target is None else self.rep(target)
#|
#|    def merge(self, x, y):
#|        need = [(x, y)]
#|        while need:
#|            a, b = need.pop()
#|            a, b = sorted((self.rep(a), self.rep(b)))
#|            if a == b:
#|                continue
#|            self.parent[b] = a
#|            self.updates += 1
#|            for g, v in self.edges[b].items():
#|                previous = self.edges[a].get(g)
#|                if previous is None:
#|                    self.edges[a][g] = v
#|                else:
#|                    need.append((previous, v))
#|
#|    def edge(self, a, g, b):
#|        left, right = self.step(a, g), self.step(b, -g)
#|        if left is not None:
#|            self.merge(left, b)
#|        if right is not None:
#|            self.merge(right, a)
#|        a, b = self.rep(a), self.rep(b)
#|        if g not in self.edges[a] or -g not in self.edges[b]:
#|            self.updates += 1
#|        self.edges[a][g] = b
#|        self.edges[b][-g] = a
#|
#|    def impose(self, start, word, introduce_paths=False):
#|        # Consume the known prefix and backwards suffix of a required loop.
#|        i, left = 0, start
#|        while i < len(word):
#|            nxt = self.step(left, word[i])
#|            if nxt is None:
#|                break
#|            i, left = i + 1, nxt
#|        if i == len(word):
#|            self.merge(left, start)
#|            return
#|        j, right = len(word) - 1, start
#|        while j > i:
#|            nxt = self.step(right, -word[j])
#|            if nxt is None:
#|                break
#|            j, right = j - 1, nxt
#|        if i == j:
#|            self.edge(left, word[i], right)
#|        elif introduce_paths:
#|            # These vertices name partial evaluations of a prescribed based loop.
#|            while i < j:
#|                nxt = self.new()
#|                self.edge(left, word[i], nxt)
#|                left, i = nxt, i + 1
#|            self.edge(left, word[i], right)
#|
#|    def prove(self, base_loops, relations):
#|        for loop in base_loops:
#|            self.impose(0, loop, introduce_paths=True)
#|        rels = sorted({v[i:] + v[:i] for w in relations for v in (w, inverse(w))
#|                       for i in range(len(w))}, key=lambda w: (len(w), w))
#|        sweeps = 0
#|        while True:
#|            self.updates = 0
#|            sweeps += 1
#|            for a in range(len(self.parent)):
#|                if a != self.rep(a):
#|                    continue
#|                for word in rels:
#|                    self.impose(a, word)
#|            if self.updates == 0:
#|                break
#|        reps = {self.rep(a) for a in range(len(self.parent))}
#|        fixed = [i for i in range(1, self.n + 1)
#|                 if self.step(0, i) == self.rep(0) and self.step(0, -i) == self.rep(0)]
#|        return {'introduced_path_vertices': len(self.parent), 'identified_classes': len(reps),
#|                'sweeps': sweeps, 'fixed_generator_count': len(fixed)}
#|
#|
#|def summarize():
#|    d = json.loads((HERE / 'coset48.json').read_text())
#|    X, Z = d['X'], d['Z']
#|    n, labels, squares, overlaps = presentation(X, Z)
#|    xx, sx = dependency_graph(X, X_SUPPORT, X_OUTSIDE_SEEDS)
#|    zz, sz = dependency_graph(Z, Z_SUPPORT, Z_OUTSIDE_SEEDS)
#|    A = based_loops(xx, labels, 0)
#|    B = based_loops(zz, labels, len(X))
#|    result = ForcedPaths(n).prove(A + B, squares)
#|    assert n == 193 and overlaps == {0: 372, 2: 192, 4: 12}
#|    assert len(A) == len(B) == 25
#|    assert result['identified_classes'] == 1 and result['fixed_generator_count'] == 193
#|    return {
#|        'root_qubit': 0, 'tree_normalized_generator_count': n,
#|        'opposite_check_overlap_histogram': overlaps,
#|        'enforced_two_overlap_squares': len(squares),
#|        'X_dependency_support': X_SUPPORT, 'Z_dependency_support': Z_SUPPORT,
#|        'X_outside_seeds': X_OUTSIDE_SEEDS, 'Z_outside_seeds': Z_OUTSIDE_SEEDS,
#|        'X_outside_singleton_steps': sx, 'Z_outside_singleton_steps': sz,
#|        'X_connected_graph': {'check_vertices': len(X_SUPPORT), 'qubit_edges': len(xx),
#|                              'fundamental_loops': len(A)},
#|        'Z_connected_graph': {'check_vertices': len(Z_SUPPORT), 'qubit_edges': len(zz),
#|                              'fundamental_loops': len(B)}, 'folding': result,
#|        'rank_gain_lower_bound': 'm-1', 'connected_K_upper_bound': '7m+1'
#|    }
#|
#|
#|if __name__ == '__main__':
#|    parser = argparse.ArgumentParser(description=__doc__)
#|    parser.add_argument('--record', action='store_true')
#|    args = parser.parse_args()
#|    result = json.dumps(summarize(), indent=2) + '\n'
#|    if args.record:
#|        print(result, end='')
#|    else:
#|        assert json.loads(result) == json.loads((HERE / 'redundant_certificate.json').read_text())
#|        print('Passed 192 forced squares, 50 based dependency loops and all 193 normalized edges.')
#|
#|
# END MEMBER
# BEGIN MEMBER  topology/verify_strict.py
#|"""Exclude equality in the connected full-list rank bound for all m > 1."""
#|from collections import Counter
#|from pathlib import Path
#|import json
#|from verify_graph import indices
#|from verify_redundant import presentation, dependency_graph, based_loops, ForcedPaths
#|
#|HERE = Path(__file__).resolve().parent
#|
#|
#|def fixes_root(folder, word):
#|    position = 0
#|    for letter in word:
#|        position = folder.step(position, letter)
#|        if position is None:
#|            return False
#|    return position == folder.rep(0)
#|
#|
#|def run():
#|    data = json.loads((HERE / 'coset48.json').read_text())
#|    x, z = data['X'], data['Z']
#|    cases = json.loads((HERE / 'strict_cases.json').read_text())
#|    generators, labels, relations, _ = presentation(x, z)
#|    counts = Counter()
#|    for level in sorted({case[0] for case in cases}):
#|        additions = set()
#|        for layer, root, tx, tz, sx, sz, words in cases:
#|            if layer != level:
#|                continue
#|            counts[level] += 1
#|            separate = []
#|            together = []
#|            for rows, offset, support, seeds in [(x, 0, tx, sx), (z, len(x), tz, sz)]:
#|                T, S = list(indices(support)), list(indices(seeds))
#|                assert len(T) == 12 and len(S) == 3
#|                edges, _ = dependency_graph(rows, T, S)
#|                loops = based_loops(edges, labels, offset, root)
#|                action = ForcedPaths(generators)
#|                action.prove(loops, relations)
#|                separate.append(action)
#|                together.extend(loops)
#|            test = ForcedPaths(generators).prove(together, relations)
#|            assert test['fixed_generator_count'] == generators
#|            for word in words:
#|                assert word and all(0 < abs(g) <= generators for g in word)
#|                assert all(fixes_root(f, word) for f in separate)
#|                additions.add(tuple(word))
#|        expected = [213, 121][level]
#|        assert len(additions) == expected
#|        # Under equality, every common subgroup word acts trivially on all
#|        # sheets. Its word therefore closes at every vertex in the next layer.
#|        relations.extend(sorted(additions))
#|    conclusion = ForcedPaths(generators).prove([], relations)
#|    assert counts == {0: 21, 1: 1}
#|    assert conclusion['fixed_generator_count'] == generators == 193
#|    print('Passed 22 paired subgroup proofs, 334 conditional relations and all 193 generators.')
#|
#|
#|if __name__ == '__main__':
#|    run()
#|
#|
# END MEMBER
