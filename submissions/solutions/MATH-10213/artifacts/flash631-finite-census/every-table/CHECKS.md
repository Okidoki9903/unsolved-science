# Checks for constructions using every input table

The [proof](EVERY-TABLE.md), [standalone Python program](check.py), and [saved JSON](replay.json) can be copied together. The program uses the Python standard library. Run `python -I -B -O check.py` in this directory. It prints one JSON document and writes no files.

The construction functions take pairs of physical positions in any row order. Each returns vertex-label triples in that same order. Use `construct_mixed(rows, loads)` for the \(86K\) theorem, `construct(rows, loads, single_sided=True)` for the improved one-tip bound, and `broom(rows)` for the full second-layer fan. In `loads`, each pair gives the two leaf counts on one decorated hub triangle. Omit undecorated triangles and use an empty sequence for the plain windmill. `broom(rows, chosen)` takes a subset of the donor row indices reported by `broom(rows)` and returns the blocks together with the available row indices.

## All small input tables

The program enumerated **686** oriented tables of orders one through eight, including all ordinary and hooked cases. At each of **10,422** anchor positions it independently tried every pair of low labels and identified its input row by its three literal edge lengths. The resulting menus agreed with the donor inequalities and the separate interval-count sweep. All **12,291** resulting one-leaf graphs passed the spectrum and topology checks. The hooked-endpoint correction discarded a putative rank donor on 75 tables.

The program also checked the endpoint charge and both deficit inequalities for every pair of late windows on these tables, totaling **12,904** comparisons. It constructed the plain windmill on every table and the maximal second-layer fan on all 685 tables of orders two through eight.

## Larger input tables

Twenty mixed constructions used the first order of each residue at or above \(86K\) for five prescriptions. The cases include one occupied tip, two occupied tips on one triangle, four separate double-tip hosts, and unequal loads spread across one-sided and two-sided hosts. The five further cases at \(n=256,513,1794,4099,8192\) have \(K=1,2,7,16,32\). The largest gave 16,385 distinct vertex labels. Four single-sided cases test the improved fan criterion, including equality at \(n=61\). Four maximal second-layer fans used 126, 255, 511, and 1,024 simultaneous leaves.

For the ordinary input pairing formulas, see Theorem 2 of Skolem's paper, including Bang's construction at order \(4m+1\). The order \(4m-1\) hooked formulas are O'Keefe's. At order \(4m+2\) the formulas are Hilton's as reproduced in Table 14 of Alkasasbeh, Dyer and Howell. The program reorders the rows and checks the entire slot and difference inventory before using each table. [Skolem (1957)](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe (1961)](https://doi.org/10.7146/math.scand.a-10624) · [Hilton (1969)](https://doi.org/10.7146/math.scand.a-10931) · [Alkasasbeh, Dyer and Howell, Table 14](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

## Label-set multiplicity

With fixed hosts and leaf order, an exhaustive enumeration at orders \(24,25,34,35\) found respectively 100, 55, 184, and 1,590 distinct sets of vertex labels. The numbers of ordered placements were 100, 110, 184, and 3,180.

A further check used one two-sided host and one single-sided host at each of orders 258 through 261. At each stage \(i\) it retained exactly \(3(K-i)\) valid continuations. It checked all 162 resulting ordered placements at each order and found 128, 125, 126, and 122 different high-label sets. The theorem guarantees at least 27. For the second-layer fan, enumeration over every three-donor subset at orders 24 through 27 gave 120, 165, 165, and 220 distinct sets, respectively.

## Literal graph checks

Every scored graph has the required \(2n+1\) distinct vertex labels, \(3n\) distinct edges, the complete edge-length set for its residue, and the correct three lengths on each input row. At hooked orders the vertex mark \(3n\) is absent. The two-level checker recovers each unordered pair of loads from the physical incidences. The second-layer checker reconstructs the rooted tree of triangles and vertices and compares it with a separately generated abstract graph. Ten negative controls check invalid tables, an incorrect hook, the order-one input without a lower-half broom stem, invalid prescriptions, swapped rows, an incorrect allocation of tip loads, and a reused low mark from two different donors.

The JSON records finite results on the supplied small and larger inputs. The universal claims use the counting arguments in the proof.
