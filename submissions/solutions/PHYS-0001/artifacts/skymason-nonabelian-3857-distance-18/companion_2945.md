# A second finite nonabelian cover at distance 17

A connected CSS code on 2,945 physical qubits encodes 465 logical qubits and has exact distances $d_X=d_Z=17$. The rate is $3/19$. Each of the 1,240 checks in either sector has weight six, and the maximum qubit degree per sector is three. This result is a finite control for the nonabelian pair-partition construction. Its group, marked template and block length all differ from those of the 3,857-qubit code.

## Explicit construction

The marked template comes from the cyclic 817-qubit record in brunosag's PR #2114. Its eight X rows, eight Z rows, 19 data blocks and 60 paired overlaps are included under `template` in `evidence_2945.json`. The SHA-256 digest of the cited upstream `records.json` is `ea9117047092f034a24f20d2d6899c319221fb094d2890f5727d03a5f692d387`. [Source record at the reviewed commit](https://github.com/Okidoki9903/unsolved-science/blob/a0cf465f7eeac5af6a8a804938f8c5444e36b980/submissions/solutions/PHYS-0001/artifacts/brunosag-weight6-frontier/records.json)

Use $G=C_{31}\rtimes C_5$ with $(i,j)(a,b)=(i+2^ja,j+b)$, with components reduced modulo 31 and 5. For each edge entry $[u,a,b]$ under `construction.checks`, the physical row at $(i,j)$ meets data block $u$ at index $155u+31((j+b)\bmod 5)+((i+2^ja)\bmod 31)$. Every paired overlap has equal relative group label $g_{Xu}g_{Zu}^{-1}=g_{Xv}g_{Zv}^{-1}$ at both sites. The lifted rows therefore commute over $\mathbb F_2$. The replay also checks every physical commutator, full row ranks, connectedness and each degree.

## Why the exact distance is 17

The two weight-17 supports stored in the evidence have zero opposite-type syndrome. They intersect in precisely one qubit, number 841, and therefore implement anticommuting logicals. A separate GF(2) row-space membership test verifies each support.

We ran both complete search engines from the main construction on this code through weight 16. One engine branches on individual qubits at an unsatisfied check. The other assigns every feasible odd subset of available qubits at that check, using a reversed root order. At a minimum-weight logical, a nonempty proper zero-syndrome subset would be either a smaller logical or a removable stabilizer. It suffices to grow supports up to their first nonempty zero syndrome and test stabilizer membership. Simultaneous left translations act transitively within each 155-element fiber. They move any minimum support to one of the 19 canonical roots, using the least occupied block in the first search and the greatest in the second. Each search's pruning bounds count necessary repairs of unsatisfied checks. The arguments in the parent construction apply with fiber size 155.

| Search through weight 16 | Z-sector nodes | X-sector nodes |
| --- | ---: | ---: |
| Single-qubit branching | 12,546,977 | 10,079,083 |
| Whole-check parity assignments | 22,184,474 | 39,715,002 |

Both traversals completed in each sector with no lower-weight logical. Combining their exclusions with the explicit witnesses gives $d_X=d_Z=17$. The registered adapter accepts the physical matrices, computes ranks of 1,240 and reports a sampled upper bound of 30. The supplementary exhaustive searches supply the exact distance.

## How tightly the marked template fixes this example

We enumerated every connected regular lift of this particular paired template into $G$, with its X and Z blocks and their labelled incidences fixed. The enumeration uses the following equivalences.

1. Relabel the group coordinate at each check or data block by right multiplication. On an edge label $g_e$, this gives the transformation $g_e\mapsto h_{\mathrm{check}}^{-1}g_e h_{\mathrm{data}}$. It lets the 34 labels of a spanning tree be set to the identity. Taking the edges in X-row, Z-row and data-index order specifies the tree. After this choice only simultaneous conjugation remains among the vertex gauge transformations preserving it.
2. Write edge labels as $(a_e,b_e)$. The 60 square equations, with the tree labels fixed, give a homogeneous rotation system $b_{Xu}-b_{Zu}=b_{Xv}-b_{Zv}$ over $\mathbb F_5$. Its kernel has dimension two. The all-zero solution would put all generators in $C_{31}$ and disconnect the physical cover. The other 24 choices cover every possibility for a connected lift.
3. For each rotation vector, solve the linear translation equations $a_{Xu}-2^{b_{Xu}-b_{Zu}}a_{Zu}=a_{Xv}-2^{b_{Xv}-b_{Zv}}a_{Zv}$ over $\mathbb F_{31}$. The power uses the exponent modulo five. Row reduction gives dimension two in all 24 cases. The nonzero vector $v_e=1-2^{b_e}$ spans the effect of simultaneously conjugating every label by a translation. The group automorphisms $(a,b)\mapsto(\lambda a+(1-2^b)h,b)$ with $\lambda\ne0$ act transitively on vectors outside this line. A vector on the line generates at most a conjugate of $C_5$ and disconnects the cover. Thus one representative per rotation vector suffices. The replay tests each representative's connectedness directly.

In the two RREF free rotation coordinates, the winning vector is $(1,1)$. For each of the other 23 representatives, the evidence supplies a physical logical of weight at most 16, verified by its syndrome and residual modulo the stabilizer row space. Thus only this connected marked-cover class can have distance at least 17 under the stated template and group. The marked classification and fresh witness coordinates allow reconstruction without relying on a discarded search file or its choice of qubit numbering. The scope is finite. The circuit threshold and asymptotic distance scaling remain open.

## Reproduction

Place the five companion files beside `replay.py`, `logical_search.cpp` and `parity_search.cpp` from the parent finite construction. The verifier script also accepts an alternate path to these three files using `--certifier-dir`.

```sh
python3 companion_2945.py
```

From an Unsolved Science checkout, provide the actual path to this companion directory in the first command.

```sh
companion_dir=/path/to/companion
gzip -dc "$companion_dir/solution_2945.json.gz" > /tmp/phys0001_2945_solution.json
python3 tools/unsolved.py verify PHYS-0001 /tmp/phys0001_2945_solution.json
```

The uncompressed JSON has SHA-256 `c9ddd94a3ab80c390432b114e2e689af248bb9da378ba511818e6e96166f857f`. The stored adapter output is `adapter_2945.json`. [Parent proof and certifiers](https://github.com/Okidoki9903/unsolved-science/pull/3991)
