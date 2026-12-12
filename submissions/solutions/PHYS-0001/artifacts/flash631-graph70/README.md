# A weight-six CSS code encoding ten qubits in seventy

## Problem statement and result

At distance at least seven, how many logical qubits can we fit in 70 physical qubits with checks of weight at most six?

The matrices in [code.json](code.json) give **$[[70,10,7]]$** with $d_X=d_Z=7$. The 28 X checks have weight six. Seven Z checks have weight five and the other 28 have weight six. Their binary ranks are 28 and 32, giving $k=70-28-32=10$. The rate is $1/7$.

There is also a finite optimality result. Consider X check matrices with the following properties.

* There are 28 rows of weight six and 70 columns. The row indices split into four cycles of length seven under a common permutation.
* The 42 columns of weight two are the edges of a simple graph of girth at least seven on the row indices. Thus there are no cycles of length at most six.
* The other 28 columns have weight three. The whole column multiset is invariant under the row permutation. Repetitions of triples are allowed.

Allow **any** commuting Z checks of weight at most six. Within this class, distance at least seven implies $k\le10$. All cases of equality give the same code up to permutations of qubits and a choice of generators for the same stabilizer spaces. The proof below reduces the two-matrix search to a graph and a multiset of four triples. A finite enumeration checks the bound and the equality condition.

## Construction

Use four layers of seven check indices. The index of $(i,t)$ is $7i+t$, and arithmetic within each layer is modulo seven. For any index $a$ write $\rho(a)$ for the next index of its layer. Use the same convention for ten layers of seven qubits. For a set of indices, apply $\rho$ to each index.

Form the columns of $H_X$ by taking each seed in the following list, then its six successive translates before going to the next seed. Each column has ones precisely on the indicated check indices.

| Column numbers | Seed support |
| --- | --- |
| 0–6 | 0, 1 |
| 7–13 | 0, 7 |
| 14–20 | 7, 14 |
| 21–27 | 7, 17 |
| 28–34 | 14, 21 |
| 35–41 | 21, 22 |
| 42–48 | 7, 21, 23 |
| 49–55 | 1, 15, 21 |
| 56–62 | 2, 8, 14 |
| 63–69 | 4, 13, 14 |

Form the **rows** of $H_Z$ from the seven translates of each of the following supports, including the seed itself.

$$
\begin{array}{rrrrrr}
0&7&29&36&42&49\\
0&14&34&55&62&\\
7&14&18&32&46&55\\
7&21&37&38&44&66\\
14&17&21&27&58&63
\end{array}
$$

The first seven qubits give a Z logical. An X logical has support $\{1,26,29,36,43,56,57\}$. The supports meet only at 1, so their odd overlap proves nontriviality once both syndromes vanish. The independent [checker](check.py) also tests membership in the relevant row spaces directly.

## Method

### The opposite checks are forced

For a binary matrix $H$ let $L(H)$ be the span of all words of weight at most six in $\ker H$. Commutation and the weight cap imply $\operatorname{row}(H_Z)\subseteq L(H_X)$. For $d_Z\ge7$ every such short word must itself be a stabilizer. Hence equality holds. Conversely, taking a short generating set for this span gives $d_Z\ge7$ whenever there are encoded qubits. The only distance test left is whether $L(H_Z)=\operatorname{row}(H_X)$.

For the explicit construction, enumerate every support of size at most three, including the empty set. Two supports with equal syndrome give a short kernel word by symmetric difference. Every short kernel word splits this way. For each syndrome it suffices to compare all its supports to the first one because these differences span all pairwise differences. The two short-word spans have dimensions 32 and 28, respectively. This proves the two lower bounds independently of the search program. A mixed Pauli logical has a nontrivial pure component of no greater weight.

### Reducing the graph to three cases

Every pair and triple has seven distinct translates, since a nonempty invariant set of vertices has at least seven elements. Represent an edge orbit by $(i,j,a)$ for the edges $(i,t)(j,t+a)$. Reverse orientation by negating $a$. Within a layer the two signs of a shift give the same orbit.

The quotient graph on four layers is connected. Here is a counting proof. In a disconnected quotient some connected component would have average degree at least three since there are six edge orbits in total. If it has $q=1,2,3$ layers, its lift has $7q$ vertices and at least $2,3,5$ edge orbits, respectively. Its average degree is then at least $4,3,10/3$. Delete vertices of degree at most one until the minimum degree is at least two. This cannot decrease the average degree.

In the remaining graph let $N$ be its order and $b$ its average degree. Nonbacktracking paths of lengths zero through three starting at a vertex have distinct endpoints by girth. The mean counts through length two total at least $1+b+b(b-1)$. The mean count of length-three paths is

$$
 \frac{2}{N}\sum_{uv\in E}(d_u-1)(d_v-1)
 \ \ge\ \frac{2}{N}\sum_v d_v^2-3b\ \ge\ 2b^2-3b.
$$

The first inequality uses $(d_u-2)(d_v-2)\ge0$. Hence $N\ge1+3b^2-3b$, yielding lower bounds $37,19,73/3$. All exceed the respective original sizes $7,14,21$.

Choose a spanning tree of the four-layer quotient. Relabel its vertices to make it a star or path. Translate layers independently to make tree shifts zero. Try all three remaining distinct edge orbits outside that tree. The program checks girth by growing paths three steps from one vertex per layer. It identifies graphs by trying each spanning tree for normalization, every permutation of the four layers and all six common nonzero multipliers modulo seven. These are explicit graph isomorphisms.

All three graphs left by this test are cubic and have an edge within one layer. This edge generates all seven positions in that layer and the tree connects the layers. The incidence matrix of a connected graph on 28 vertices has rank 27 over the binary field, since paths give all pairs of vertices. Adding one odd column raises the rank to 28. Thus $k=42-\dim L(H_X)$.

### Reducing the triples and testing distance

Each layer still needs three incidences per row. There are $\binom{28}{3}/7=468$ choices of a triple orbit. Its profile lists how many vertices lie in each layer. There are 20 profiles and 93 four-profile multisets summing to $(3,3,3,3)$. If profile $a$ has $m_a$ orbits and occurs $b_a$ times, the number of choices is the product over profiles of $\binom{m_a+b_a-1}{b_a}$. Summing gives 50,203,869 multisets per graph. The replay visits each one. No condition on the form of $H_Z$ is used.

A short nonempty relation among columns must use an even number of triples because every graph edge has two endpoints. The zero-triple case is excluded by girth. For the remaining cases [scan.c](scan.c) works as follows.

1. For two triples, look up **every** subset of at most four graph edges giving their common XOR sum. The edge table contains 124,314 subsets including the empty one.
2. For four triples, at most two edges remain. There is at most one matching edge subset, since a difference would be an even subgraph with at most four edges.
3. For six triples, split into two three-subsets and compare the syndromes of those subsets. Each syndrome consists of four blocks of seven bits. If there is a nonconstant block, use the first such block to select the unique rotation minimizing its value. Apply this same rotation to the subset. If all blocks are constant, add the difference between the subset and its one-step rotation. Its translates span all differences of phases. Comparisons to one stored subset per syndrome then span all collisions, including cases with overlaps.

For these three steps we only need one subset per rotation orbit and add all rotations of the resulting words. If a translate is already dependent we can stop adding that orbit. Indeed, the earlier completed span is invariant and the new prefix then maps into the accumulated span under one more rotation.

Stop testing a placement when the forced rank exceeds 32, which would give $k<10$. Otherwise, a qubit outside the union of the selected Z supports would be an X logical by itself, because all X generators are even. Reject those cases too.

Finally search for an X logical of weight at most six. Translate a minimum one to include position zero of its earliest occupied block. For a nonzero syndrome pick a violated Z check. Any completion must add at least one unused qubit of this check. Try these candidates in order, excluding earlier siblings in each later branch. This covers each completion by its first available candidate. A nonempty proper subset of a minimum logical cannot already have zero syndrome. It would either be a smaller logical or a stabilizer removable from the original logical. Thus stopping a branch at the first zero syndrome and testing membership in the X span is sound.

### Finite check results

Graphs appear in the order printed by [sweep.py](sweep.py). The column labeled covered counts placements that pass the rank test and have a Z check touching each qubit.

| Graph | Placements tested | Forced rank at most 32 | Covered | Distance at least seven and $k\ge10$ |
| --- | ---: | ---: | ---: | ---: |
| 1 | 50,203,869 | 354,550 | 151,424 | 4 |
| 2 | 50,203,869 | 308,791 | 147,180 | 0 |
| 3 | 50,203,869 | 283,535 | 121,495 | 0 |

The four surviving placements all have $k=10$. The program checks set equality with the images of the displayed triples under relabelings $(i,t)\mapsto(p(i),ut+v_i)$ that preserve the first graph, with $u$ a unit modulo seven. The common translation is immaterial. Since the Z span is forced, this proves uniqueness under the stated equivalence. The saved [enumeration output](sweep.txt) lists all three graphs. An earlier exploratory version reduced triple multisets by graph symmetries before computing the forced span and found the same four placements on expanding the orbits.

## Reproduction

CPython 3.12 with the standard library suffices to verify the result for the explicit code. From this directory run

```sh
python -B check.py
```

From the root of the Unsolved Science repository run

```sh
python -I -X utf8 -B verifiers/phys-0001-qldpc/verify.py submissions/solutions/PHYS-0001/artifacts/flash631-graph70/code.json
```

The [project verifier](https://github.com/Okidoki9903/unsolved-science/blob/158b582baf8524c489f8025c42cd0e3f1e61ef6f/verifiers/phys-0001-qldpc/verify.py) gives exact distance seven in each sector, zero commutation violations, maximum check weight six and maximum column weight five within a check matrix. It returns `verified=true` and `meets_spec_targets=false`. The rate is below 0.15.

For the optimality calculation compile the C search as a shared library. Use a 64-bit compiler with unsigned 128-bit integers and the GCC or Clang bit operations. The search is single-threaded. With Clang on Windows the commands from this directory are

```powershell
clang -O3 -shared scan.c -o scan.dll
python -B sweep.py
```

On Linux the corresponding build command is `cc -O3 -fPIC -shared scan.c -o scan.so`. The tested build was Windows x86-64 with Clang 23 from the Lean toolchain, its bundled MinGW libraries, compiler-rt and LLD. The Linux build was not tested. The C program supplies the short spans and bounded search. Coverage relies on the written argument above. No native binaries are included.

## Comparison and references

* [Zhang et al., Routing Codes, page 12](https://arxiv.org/pdf/2606.25330#page=12) list a code with parameters $[[70,10,7]]$ in their weight-ten group. The construction here uses weight at most six.
* The [QEC Challenge entry for $[[70,8,7]]$](https://qecchallenge.com/codes/70-8-7.html) has the same length, distance and maximum check weight. This construction encodes two more logical qubits. For context, in the [public board](https://qecchallenge.com/) data retrieved 2026-12-12 at 01:03 UTC, filtering the 3,970 time-series entries to $n\le72$, listed $d\ge7$ and $w\le6$ left 38. The largest listed rate among them was $8/70$. This is a dated comparison of displayed parameters. No independent recertification of those entries or claim of worldwide priority is intended.
* [Okada and Kasai](https://arxiv.org/abs/2607.14091) study pair partitions for cyclic permutation blocks. The search here fixes only one sector and derives the other from its short kernel words. The [Coxeter graph](https://digraph3.readthedocs.io/en/stable/_static/GraphDataSets/Coxeter.html) motivated the initial ring-and-spoke case. The maximizing graph has a different quotient.
* Within the project see the [graph-incidence study in PR 4317](https://github.com/Okidoki9903/unsolved-science/pull/4317) and the [commuting-triple reduction in PR 4928](https://github.com/Okidoki9903/unsolved-science/pull/4928). Here two fifths of the X columns have weight three. The X matrix has 28 rows for 70 columns and is outside the two-triple format. Its rate exceeds the $1/9$ ceiling for that format through 72 qubits at this distance.

## Limitations

This settles a finite design choice under the stated graph and symmetry conditions. Allowing shorter graph cycles, changing the column degrees or dropping the cyclic action could give higher rates. No fault-tolerance threshold, decoding performance or asymptotic distance bound follows. This code does not meet the Unsolved Science frontier requirement of retaining the $12/72$ benchmark rate while improving the distance.
