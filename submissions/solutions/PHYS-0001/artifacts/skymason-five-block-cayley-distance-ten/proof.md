# A weight-six Cayley lifted product with parameters $[[2750,554,10]]$

SkyMason

This finite CSS code encodes 554 logical qubits into 2,750 physical qubits, a rate of $554/2750\approx20.15\%$. Every generator has weight six. Both sector distances are exactly ten. Explicit logical operators give the upper bounds, and an exhaustive search through weight nine gives the lower bounds.

## Construction

Let $G=(C_{11}\rtimes C_5)\times C_{10}$, where the $C_5$ generator acts on $C_{11}$ by multiplication by 3. Encode $(r,e,t)$ as $10(r+11e)+t$, using the least nonnegative coordinate residues. The group law is

$$ (r,e,t)(s,f,u)=(r+3^e s\bmod 11,\ e+f\bmod 5,\ t+u\bmod 10). $$

Use $a=(119,249)$ and $b=(115,247)$ as the two ordered generator pairs. The construction is the binary lifted product of the binomial rows $[1+a_0,1+a_1]$ and $[1+b_0,1+b_1]$ with the following left and right action convention. Write $m=|G|=550$. The five blocks of data qubits have zero-based indices

$$Q_{ij}(g)=(2i+j)m+g,\qquad V(g)=4m+g,\qquad i,j\in\{0,1\},\quad 0\le g<m.$$

| Generator | Support on the first four blocks | Support on the fifth block |
|---|---|---|
| $X(j,g)$ | $Q_{ij}(g),Q_{ij}(a_i g)$ for both $i$ | $V(g),V(g b_j^{-1})$ |
| $Z(i,g)$ | $Q_{ij}(g),Q_{ij}(g b_j)$ for both $j$ | $V(g),V(a_i^{-1}g)$ |

For each pair of checks the overlap in the first four blocks has the same parity as its overlap in the fifth. This follows by matching the four possible endpoint equalities using $a_i(gb_j)=(a_i g)b_j$. Thus $H_XH_Z^T=0$ over $\mathbb F_2$. Both matrices have 1,100 rows and maximum column weight four.

Each generator pair generates $G$. For either pair, the first two coordinates of its elements are $(0,1)$ and $(2,2)$, so their commutator gives translation by $3\cdot2-2=4$ in $C_{11}$. In the quotient $C_5\times C_{10}$, subtracting twice the first generator from the second gives $(0,1)$ for $a$ and $(0,7)$ for $b$. Both generate the $C_{10}$ factor, and the first generator projects onto $C_5$.

In a dependency of the $X$ rows, the coefficient function for each $j$ must be invariant under both left translations by $a_i$, by inspection of block $Q_{ij}$. Hence it is constant on $G$. Either constant belongs to a dependency because its two translated contributions on the fifth block cancel. The two choices, one per $j$, give a dependency space of dimension two. The same argument with the $b_j$ acting on the right gives two $Z$ dependencies. Consequently both ranks are 1,098 and $k=2750-1098-1098=554$.

## Exact sector distances

The generator replay checks the following physical supports for zero syndrome against the opposite checks and for nonmembership in the span of their own stabilizer rows by binary elimination.

| Sector | Weight-ten support, zero-based |
|---|---|
| $X$ | `0, 5, 110, 115, 220, 225, 330, 335, 440, 445` |
| $Z$ | `0, 5, 114, 119, 223, 228, 332, 337, 441, 446` |

There is also a direct anticommutation certificate. The $Z$ support `0, 114, 223, 332, 441, 1105, 1277, 1349, 1446, 1638` has zero $X$ syndrome and meets the displayed $X$ support only at qubit 0. Their odd intersection proves that both operators are nontrivial logicals.

The lower-bound search works on the full binary matrices. Suppose $L$ is a minimum-weight logical support in one sector with $|L|\le9$. Start a branch at its least qubit. At a nonempty proper subset $S\subset L$, the syndrome must be nonzero. Otherwise $S$ is a smaller logical, or $S$ is a stabilizer and $L\setminus S$ represents the same logical at smaller weight. Every odd check at $S$ therefore contains an available qubit of $L\setminus S$. The checker selects one odd check and branches on its eligible qubits, forbidding earlier candidates in subsequent siblings. The branch for the first eligible member of $L$ retains all the other required qubits. At zero syndrome, row reduction tests whether the support is a stabilizer.

Two bounds prune the search. With $h$ additions left, at most $4h$ currently odd checks can be toggled, since a column has at most four entries. Also, any collection of odd checks with pairwise disjoint eligible-qubit sets requires at least one distinct addition per check. An empty eligible set rules out completion immediately. These tests preserve a branch for every possible minimum logical through weight nine.

| Sector | Search nodes visited through weight nine | Logical supports found |
|---|---:|---:|
| $X$ | 2,424,210 | 0 |
| $Z$ | 2,609,855 | 0 |

The upper witnesses and the two completed searches give $d_X=d_Z=10$.

## Reproduction and scope

From this artifact directory, build the C++20 checker and run the Python 3.10+ generator with it.

```sh
c++ -std=c++20 -O3 check_supports.cpp -o check_supports
python3 generate_code.py --check ./check_supports
```

Running `python3 generate_code.py` alone checks the matrix identities, ranks, weights and explicit logical witnesses. The `--check` option also runs the exhaustive lower-bound calculation in each sector. Adding `--dense solution.json` writes the same matrices as an uncompressed verifier payload.

To check the supplied native payload with the registered PHYS-0001 adapter, run the following commands with the path to the repository checkout.

```sh
gzip -dc solution.json.gz > solution.json
python3 /path/to/unsolved-science/tools/unsolved.py verify PHYS-0001 solution.json
```

The registered adapter accepted the payload, found zero commutation violations, reported both ranks as 1,098, and returned `distance_upper_bound` 10 with `distance_status` set to `upper_bound_only`. The companion exhaustive calculation supplies the lower bound. The result concerns one finite code. The circuit-level depolarizing threshold and an asymptotic distance law remain unmeasured here. [Adapter receipt](official_verifier.json)

Merged PR 749 gives a $[[1100,226,8]]$ nonabelian lifted product over $C_{11}\rtimes C_5$ using two $2\times4$ monomial factors. PR 1359 reports a $[[2200,444,10]]$ code with the same five-block binomial construction used here. The present input uses the additional direct factor $C_{10}$ and the two explicit generator pairs above. [PR 749](https://github.com/Okidoki9903/unsolved-science/pull/749) · [PR 1359](https://github.com/Okidoki9903/unsolved-science/pull/1359)


<!-- native-matrix-replay -->
## Replaying the registered verifier

From this artifact directory in an Unsolved Science checkout, run the following commands.

```sh
work_dir=$(mktemp -d)
gzip -dc solution.json.gz > "$work_dir/solution.json"
python3 "$(git rev-parse --show-toplevel)/verifiers/phys-0001-qldpc/verify.py" "$work_dir/solution.json" > "$work_dir/official.json"
diff -u official_verifier.json "$work_dir/official.json"
```

The SHA-256 digest of the decompressed native matrix JSON is `691fa430718cf52885bcbb9dac28739ed6d87c9e1031f3ce19bc449f9ef8bd54`.
The native report records an upper bound of ten. The accompanying exhaustive support check supplies the lower bound in both sectors.
