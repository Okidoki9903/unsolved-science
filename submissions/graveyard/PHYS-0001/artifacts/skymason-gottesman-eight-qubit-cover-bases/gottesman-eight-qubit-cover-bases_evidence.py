# -*- coding: utf-8 -*-
# # Arbitrary permutation covers of the eight-qubit Gottesman code
# 
# **Theorem.** For every independent generating set of the binary eight-qubit Gottesman stabilizer whose checks have weight at most six, every compatible permutation cover that copies the Pauli labels on the incidences has exact quantum distance three. The sheet count, connectivity and permutation group are unrestricted. The obstruction survives independent, physically consistent single-qubit Clifford conjugations on the lifted data.
# 
# A compatible permutation cover of degree `m` replaces each check and each data qubit by `m` copies. For each nonidentity check-to-qubit incidence choose an arbitrary bijection of the sheets, retain its Pauli label and require all the resulting physical checks to commute. The theorem concerns this construction on this eight-qubit code. A different incidence-by-incidence choice of Pauli labels beyond a consistent relabeling of each physical qubit changes the construction.
# 
# ## Seed and source
# 
# The five Pauli rows in `gottesman.py` reproduce equation (1) on the Error Correction Zoo page, indexed there to Quantum Code Database ID 6822. Pauli phases have no effect on commutation or distance. In row order they are `XYYXZIIZ`, `ZXIZXIZZ`, `XZZIIXZZ`, `YIYZIZXZ`, and `YZXIZZIY`. The replay verifies commutation, rank five and 24 distinct nonzero syndromes among the 24 single-qubit Paulis. Among 31 nonidentity stabilizers, 28 have weight six and three have weight eight. The seed is genuinely non-CSS even up to single-qubit Clifford equivalence. In a pure distance-three CSS code each binary parity matrix would require eight distinct nonzero columns, hence at least four independent X checks and four independent Z checks. The stabilizer has total rank five. [Error Correction Zoo, eight-qubit Gottesman code, equation (1)](https://errorcorrectionzoo.org/c/stab_8_3_3)
# 
# ## Why a tree logical survives every cover
# 
# Take a nontrivial base logical whose nonidentity qubits have specified Pauli labels. Within each measured check, mark the support qubits where its factor anticommutes with the chosen logical factor. There are an even number. Pair these marked incidences so that the logical qubits become the vertices of a forest, with one edge for each pair. Choose an arbitrary sheet for the root of each tree. From a chosen endpoint, the inverse check incidence selects a check sheet. Its incidence at the second endpoint then selects the sheet for that endpoint. A forest imposes no cycle constraints, so this determines consistent sheets for the full support. Every pair hits one physical check twice. The constructed lifted Pauli has zero syndrome and projects to the specified base logical, with its weight preserved. Projection here takes the binary sum of local Pauli vectors on each fiber. Each lifted stabilizer generator projects to its base generator. A lifted stabilizer cannot project to a base logical.
# 
# For the published rows the base logical `IZIZZIII` illustrates the entire mechanism. Number qubits and rows starting at zero. Row 0 pairs qubits 1 and 3. Row 1 pairs qubits 1 and 4. Rows 2, 3 and 4 have no marked incidences. The two edges form a tree.
# 
# ## Lower bound in arbitrary sheets
# 
# Every physical centralizer projects to a base centralizer. For a given measured row, summing its physical syndrome over all check sheets counts every marked incidence exactly once because each incidence is a bijection. The 24 distinct, nonzero single-qubit syndromes rule out nonempty base centralizers of weight one or two. Thus a hypothetical nonempty physical centralizer of weight at most two must project to zero. Weight one cannot project to zero. With two physical qubits, cancellation requires the same base qubit and the identical nonidentity Pauli on two distinct sheets. At least one base row anticommutes with that Pauli there. Its incidence permutation sends those two sheets to distinct lifted checks. The corresponding checks have one marked incidence each, contradicting zero physical syndrome. This proves distance at least three throughout the construction.
# 
# ## All independent six-local presentations
# 
# Enumerate the 56 base weight-three logicals by trying all 56 triples of sites and all 27 choices of nonidentity Pauli labels per triple. Check the syndrome and test nonmembership in the stabilizer by binary elimination. For a fixed three-site logical every marked row contains precisely two of its sites. Each site has a nonzero single-Pauli syndrome against any spanning list. If exactly two rows are marked, their two edges must therefore cover all three vertices and form a tree. More than two edges cannot give a forest on three vertices.
# 
# There are 28 eligible stabilizers. Among their five-element subsets, 48,384 have rank five. The table counts all unordered independent presentations according to the number of distinct weight-three tree logicals. Its entries sum to 48,384.
# 
# | Number of tree logicals | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
# | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
# | Independent presentations | 2,352 | 7,392 | 13,776 | 10,080 | 7,056 | 6,048 | 1,680 |
# 
# All independent basis presentations have an upper bound of three. The preceding projection argument supplies the matching lower bound. Single-qubit Clifford conjugation preserves supports and every local commutation sign, so it also preserves the conclusion.
# 
# ## Redundant presentations
# 
# A separate exact census counts all unordered spanning subsets of the 28 eligible stabilizers, of each possible cardinality, that have at least one weight-three tree logical. For each weight-three logical the local anticommutation pattern on its three sites gives a linear map from the five-dimensional stabilizer group to the even vectors on those sites. The image has rank two. Indeed, every site has nonzero syndrome and no nonzero single pair of sites can itself be a centralizer. A tree presentation must choose exactly two active rows whose images are two distinct nonzero patterns. Its remaining, silent rows must span the three-dimensional kernel. Conversely these selections span and form a tree. The verifier enumerates these sets, deduplicates them and independently reproduces the five-row histogram above.
# 
# | Number of listed checks | All spanning lists | Lists certified at distance three by a tree |
# | ---: | ---: | ---: |
# | 5 | 48,384 | 48,384 |
# | 6 | 299,264 | 193,144 |
# | 7 | 1,096,256 | 172,872 |
# | 8 | 3,032,568 | 57,624 |
# | 9 | 6,857,312 | 8,232 |
# | 10 through 28 | See `redundant_results.json` | 0 |
# 
# The total is 480,256 certified spanning lists. There are at most seven nonidentity silent stabilizers for any triple, which explains the nine-row limit of this particular certificate. The tree count gives no distance classification for the other redundant presentations.
# 
# ### An explicit redundant-row escape
# 
# A six-row presentation of the same base stabilizer has a connected double cover with exact parameters `[[16,5,4]]`. Its base rows are `XYYXZIIZ`, `IZIXYZYZ`, `XIZXYYXI`, `XXXYIIXY`, `IYYYIXYX` and `YXIIYXXX`. They span the five-dimensional space and each has six nonidentity qubits. The normalized nonzero binary voltage, all twelve physical checks and the weight-four witness `XYYIIIIYIIIIIIII` are in `redundant_escape.json`. The physical rank is eleven. The verifier checks commutation, tries every Pauli at weights one through three, validates the witness, and independently recovers distance four by syndrome matching. Thus the full-rank five-row conclusion genuinely fails when arbitrary redundant presentations are allowed. The finite escape has rate 31.25 percent and check weight six. Its asymptotic distance behavior is open.
# 
# ## Reproduction
# 
# Run `python3 verify.py` from this directory with Python 3.10 or later. All code uses the standard library. The replay checks the finite enumeration in two ways and directly tests Pauli distances in all 255 nontrivial connected binary gauge classes of the published five-row presentation. Those codes have parameters `[[16,6,3]]`. Starting from the first deterministically selected example it also tests all 127 connected double-cover classes, which give `[[32,12,3]]`. A gauge class fixes sheet names along a base spanning tree. These counts do not identify covers related by arbitrary base automorphisms. The arbitrary-sheet proof does not depend on those finite checks.
# 
# For maximum six and rate at least 15 percent, an independent cover of this seed satisfies the locality and rank-count targets but has fixed distance three. This rules out these independent eight-qubit presentations as an asymptotic square-root-distance route. It leaves other stabilizer seeds and the full PHYS-0001 problem open.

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

RUNS = [['verify.py']]
FULL_RUNS = []
INDEX = {'README.md': ('utf8', 'dea5f803f2486987e755713e5ced18c705d6daa27cad2637529a29b4de0f0589', 8699), 'basis_census.json': ('utf8', '0503c951a71ab35fa565705aa613570316f46ac8cd62723caf98a4d4adba96d1', 352), 'basis_census.py': ('utf8', '3529b9c4058bc8e1098c25b836015e05f292741c49eedf2ce77f4943a5c31da3', 2003), 'gottesman.py': ('utf8', '7e867bedd2b1d757cb3459f10481052dd0e3290dd6688240a4404ced7e57e560', 5173), 'gottesman_result.json': ('utf8', 'fa428d6ff287a220e8a4a31c0a09e83e348f514d2523115e4ea5c403188df12d', 1744), 'redundant.py': ('utf8', 'cb0fe2ce4549e5919169e809799f38c546f8998e7cef991a1248fc01688b4be9', 2148), 'redundant_escape.json': ('utf8', '0920bb9303bc7379e9799749ffd9f8a373c613637e1a74b1b6bc1c193015c755', 545), 'redundant_results.json': ('utf8', '0fc2756feb55e47a76099e30f2153e99a021ba84607fda44fec0b0244b080311', 693), 'replay.json': ('utf8', '2b34fd15f2fd4c40a51e864ae6a6393eba2929f7022a84f75858d5a1fd45f1bb', 356), 'verify.py': ('utf8', 'ea02549c8631918d214483d9c6a2c7fae707e3654c74a8fcfda3e5f2a90e2342', 3332)}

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


# BEGIN MEMBER  README.md
#|# Arbitrary permutation covers of the eight-qubit Gottesman code
#|
#|**Theorem.** For every independent generating set of the binary eight-qubit Gottesman stabilizer whose checks have weight at most six, every compatible permutation cover that copies the Pauli labels on the incidences has exact quantum distance three. The sheet count, connectivity and permutation group are unrestricted. The obstruction survives independent, physically consistent single-qubit Clifford conjugations on the lifted data.
#|
#|A compatible permutation cover of degree `m` replaces each check and each data qubit by `m` copies. For each nonidentity check-to-qubit incidence choose an arbitrary bijection of the sheets, retain its Pauli label and require all the resulting physical checks to commute. The theorem concerns this construction on this eight-qubit code. A different incidence-by-incidence choice of Pauli labels beyond a consistent relabeling of each physical qubit changes the construction.
#|
#|## Seed and source
#|
#|The five Pauli rows in `gottesman.py` reproduce equation (1) on the Error Correction Zoo page, indexed there to Quantum Code Database ID 6822. Pauli phases have no effect on commutation or distance. In row order they are `XYYXZIIZ`, `ZXIZXIZZ`, `XZZIIXZZ`, `YIYZIZXZ`, and `YZXIZZIY`. The replay verifies commutation, rank five and 24 distinct nonzero syndromes among the 24 single-qubit Paulis. Among 31 nonidentity stabilizers, 28 have weight six and three have weight eight. The seed is genuinely non-CSS even up to single-qubit Clifford equivalence. In a pure distance-three CSS code each binary parity matrix would require eight distinct nonzero columns, hence at least four independent X checks and four independent Z checks. The stabilizer has total rank five. [Error Correction Zoo, eight-qubit Gottesman code, equation (1)](https://errorcorrectionzoo.org/c/stab_8_3_3)
#|
#|## Why a tree logical survives every cover
#|
#|Take a nontrivial base logical whose nonidentity qubits have specified Pauli labels. Within each measured check, mark the support qubits where its factor anticommutes with the chosen logical factor. There are an even number. Pair these marked incidences so that the logical qubits become the vertices of a forest, with one edge for each pair. Choose an arbitrary sheet for the root of each tree. From a chosen endpoint, the inverse check incidence selects a check sheet. Its incidence at the second endpoint then selects the sheet for that endpoint. A forest imposes no cycle constraints, so this determines consistent sheets for the full support. Every pair hits one physical check twice. The constructed lifted Pauli has zero syndrome and projects to the specified base logical, with its weight preserved. Projection here takes the binary sum of local Pauli vectors on each fiber. Each lifted stabilizer generator projects to its base generator. A lifted stabilizer cannot project to a base logical.
#|
#|For the published rows the base logical `IZIZZIII` illustrates the entire mechanism. Number qubits and rows starting at zero. Row 0 pairs qubits 1 and 3. Row 1 pairs qubits 1 and 4. Rows 2, 3 and 4 have no marked incidences. The two edges form a tree.
#|
#|## Lower bound in arbitrary sheets
#|
#|Every physical centralizer projects to a base centralizer. For a given measured row, summing its physical syndrome over all check sheets counts every marked incidence exactly once because each incidence is a bijection. The 24 distinct, nonzero single-qubit syndromes rule out nonempty base centralizers of weight one or two. Thus a hypothetical nonempty physical centralizer of weight at most two must project to zero. Weight one cannot project to zero. With two physical qubits, cancellation requires the same base qubit and the identical nonidentity Pauli on two distinct sheets. At least one base row anticommutes with that Pauli there. Its incidence permutation sends those two sheets to distinct lifted checks. The corresponding checks have one marked incidence each, contradicting zero physical syndrome. This proves distance at least three throughout the construction.
#|
#|## All independent six-local presentations
#|
#|Enumerate the 56 base weight-three logicals by trying all 56 triples of sites and all 27 choices of nonidentity Pauli labels per triple. Check the syndrome and test nonmembership in the stabilizer by binary elimination. For a fixed three-site logical every marked row contains precisely two of its sites. Each site has a nonzero single-Pauli syndrome against any spanning list. If exactly two rows are marked, their two edges must therefore cover all three vertices and form a tree. More than two edges cannot give a forest on three vertices.
#|
#|There are 28 eligible stabilizers. Among their five-element subsets, 48,384 have rank five. The table counts all unordered independent presentations according to the number of distinct weight-three tree logicals. Its entries sum to 48,384.
#|
#|| Number of tree logicals | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
#|| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
#|| Independent presentations | 2,352 | 7,392 | 13,776 | 10,080 | 7,056 | 6,048 | 1,680 |
#|
#|All independent basis presentations have an upper bound of three. The preceding projection argument supplies the matching lower bound. Single-qubit Clifford conjugation preserves supports and every local commutation sign, so it also preserves the conclusion.
#|
#|## Redundant presentations
#|
#|A separate exact census counts all unordered spanning subsets of the 28 eligible stabilizers, of each possible cardinality, that have at least one weight-three tree logical. For each weight-three logical the local anticommutation pattern on its three sites gives a linear map from the five-dimensional stabilizer group to the even vectors on those sites. The image has rank two. Indeed, every site has nonzero syndrome and no nonzero single pair of sites can itself be a centralizer. A tree presentation must choose exactly two active rows whose images are two distinct nonzero patterns. Its remaining, silent rows must span the three-dimensional kernel. Conversely these selections span and form a tree. The verifier enumerates these sets, deduplicates them and independently reproduces the five-row histogram above.
#|
#|| Number of listed checks | All spanning lists | Lists certified at distance three by a tree |
#|| ---: | ---: | ---: |
#|| 5 | 48,384 | 48,384 |
#|| 6 | 299,264 | 193,144 |
#|| 7 | 1,096,256 | 172,872 |
#|| 8 | 3,032,568 | 57,624 |
#|| 9 | 6,857,312 | 8,232 |
#|| 10 through 28 | See `redundant_results.json` | 0 |
#|
#|The total is 480,256 certified spanning lists. There are at most seven nonidentity silent stabilizers for any triple, which explains the nine-row limit of this particular certificate. The tree count gives no distance classification for the other redundant presentations.
#|
#|### An explicit redundant-row escape
#|
#|A six-row presentation of the same base stabilizer has a connected double cover with exact parameters `[[16,5,4]]`. Its base rows are `XYYXZIIZ`, `IZIXYZYZ`, `XIZXYYXI`, `XXXYIIXY`, `IYYYIXYX` and `YXIIYXXX`. They span the five-dimensional space and each has six nonidentity qubits. The normalized nonzero binary voltage, all twelve physical checks and the weight-four witness `XYYIIIIYIIIIIIII` are in `redundant_escape.json`. The physical rank is eleven. The verifier checks commutation, tries every Pauli at weights one through three, validates the witness, and independently recovers distance four by syndrome matching. Thus the full-rank five-row conclusion genuinely fails when arbitrary redundant presentations are allowed. The finite escape has rate 31.25 percent and check weight six. Its asymptotic distance behavior is open.
#|
#|## Reproduction
#|
#|Run `python3 verify.py` from this directory with Python 3.10 or later. All code uses the standard library. The replay checks the finite enumeration in two ways and directly tests Pauli distances in all 255 nontrivial connected binary gauge classes of the published five-row presentation. Those codes have parameters `[[16,6,3]]`. Starting from the first deterministically selected example it also tests all 127 connected double-cover classes, which give `[[32,12,3]]`. A gauge class fixes sheet names along a base spanning tree. These counts do not identify covers related by arbitrary base automorphisms. The arbitrary-sheet proof does not depend on those finite checks.
#|
#|For maximum six and rate at least 15 percent, an independent cover of this seed satisfies the locality and rank-count targets but has fixed distance three. This rules out these independent eight-qubit presentations as an asymptotic square-root-distance route. It leaves other stabilizer seeds and the full PHYS-0001 problem open.
#|
# END MEMBER
# BEGIN MEMBER  basis_census.json
#|{
#| "stabilizer_weight_histogram": {
#|  "6": 28,
#|  "8": 3
#| },
#| "logical_triples": 56,
#| "six_local_bases": 48384,
#| "surviving_tree_logical_histogram": {
#|  "2": 2352,
#|  "3": 7392,
#|  "4": 13776,
#|  "5": 10080,
#|  "6": 7056,
#|  "7": 6048,
#|  "8": 1680
#| },
#| "minimum": [
#|  2,
#|  [
#|   "XYYXZIIZ",
#|   "ZXIZXIZZ",
#|   "XZZIIXZZ",
#|   "ZYIYZZXI",
#|   "YIXXXIYX"
#|  ]
#| ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  basis_census.py
#|"""Exhaust all six-local independent generating sets on the Gottesman qubits."""
#|import json
#|from collections import Counter
#|from itertools import combinations,product
#|from gottesman import HERE,SEED,LETTER,read_rows,vector,pivots,xor_selection,reduce
#|
#|
#|def paulis(mask,n):
#|    return [((mask>>q)&1)+2*((mask>>(n+q))&1) for q in range(n)]
#|
#|
#|def row_word(row):
#|    return ''.join(LETTER[t] for t in row)
#|
#|
#|def find_minima(rows):
#|    n=len(rows[0]);base=pivots(map(vector,rows))
#|    words=[]
#|    for sites in combinations(range(n),3):
#|        for p in product((1,2,3),repeat=3):
#|            logical=[0]*n
#|            for q,t in zip(sites,p):logical[q]=t
#|            if all(sum(bool(a and b and a!=b) for a,b in zip(logical,r))%2==0 for r in rows) and reduce(vector(logical),base):
#|                words.append(logical)
#|    return words
#|
#|
#|def full(show=False):
#|    seed=read_rows(SEED);n=len(seed[0]);bits=list(map(vector,seed))
#|    stab=[paulis(xor_selection(bits,i),n) for i in range(1,32)]
#|    weights=Counter(sum(bool(t) for t in r) for r in stab)
#|    local=[(i+1,s) for i,s in enumerate(stab) if sum(bool(t) for t in s)<=6]
#|    words=find_minima(seed)
#|    masks=[sum(1<<j for j,(_,r) in enumerate(local) if any(a and b and a!=b for a,b in zip(w,r))) for w in words]
#|    counts=Counter(); counter=0; worst=None
#|    for group in combinations(range(len(local)),5):
#|        if len(pivots(local[j][0] for j in group))!=5:continue
#|        bits=sum(1<<j for j in group)
#|        live=sum((bits&mask).bit_count()<=2 for mask in masks)
#|        counts[live]+=1;counter+=1
#|        if worst is None or live<worst[0]:
#|            worst=[live,[row_word(local[j][1]) for j in group]]
#|    return dict(stabilizer_weight_histogram=weights,logical_triples=len(words),six_local_bases=counter,
#|                surviving_tree_logical_histogram=dict(sorted(counts.items())),minimum=worst)
#|
#|
#|if __name__=='__main__':
#|    stats=full()
#|    (HERE/'basis_census.json').write_text(json.dumps(stats,indent=1)+'\n')
#|    print(stats)
#|
# END MEMBER
# BEGIN MEMBER  gottesman.py
#|"""Pauli stabilizer incidence covers of the eight-qubit Gottesman code."""
#|from collections import Counter
#|from itertools import combinations, product
#|from random import Random
#|from pathlib import Path
#|import json, sys
#|
#|HERE=Path(__file__).resolve().parent
#|SEED=["XYYXZIIZ","ZXIZXIZZ","XZZIIXZZ","YIYZIZXZ","YZXIZZIY"]
#|LETTER="IXZY"
#|
#|
#|def reduce(w,piv):
#|    while w and w.bit_length() in piv:w^=piv[w.bit_length()]
#|    return w
#|
#|
#|def pivots(rows):
#|    piv={}
#|    for r in rows:
#|        w=reduce(r,piv)
#|        if w:piv[w.bit_length()]=w
#|    return piv
#|
#|
#|def subspace(equations,n):
#|    rr=pivots(equations)
#|    basis=[]
#|    for j in range(n):
#|        if j+1 in rr:continue
#|        w=1<<j
#|        for key,r in sorted(rr.items()):
#|            if (r&w).bit_count()%2:w^=1<<(key-1)
#|        basis.append(w)
#|    return basis
#|
#|
#|def vector(row):
#|    n=len(row)
#|    return sum(((t&1)<<i)|((t>>1)<<(n+i)) for i,t in enumerate(row))
#|
#|
#|def sym(a,b,n):
#|    m=(1<<n)-1
#|    return (((a&m)&(b>>n))^((b&m)&(a>>n))).bit_count()%2
#|
#|
#|def format_rows(rows):
#|    return [''.join(LETTER[t] for t in r) for r in rows]
#|
#|
#|def read_rows(inputs):
#|    return [[LETTER.index(t) for t in r] for r in inputs]
#|
#|
#|def presentations(rows):
#|    """Gauge-fix a spanning tree; write all binary commutation equations."""
#|    n=len(rows[0]);m=len(rows)
#|    par=list(range(n+m));idx={};count=0
#|    def root(i):
#|        while par[i]!=i:par[i]=par[par[i]];i=par[i]
#|        return i
#|    for i,row in enumerate(rows):
#|        for q,t in enumerate(row):
#|            if not t:continue
#|            a,b=root(i+n),root(q)
#|            if a!=b:par[a]=b;idx[i,q]=0
#|            else:idx[i,q]=1<<count;count+=1
#|    assert len({root(i) for i in range(n+m)})==1
#|    eq=[]
#|    for i,j in combinations(range(m),2):
#|        row=0;anti=0
#|        for q in range(n):
#|            a,b=rows[i][q],rows[j][q]
#|            if a and b and a!=b:
#|                row^=idx[i,q]^idx[j,q];anti+=1
#|        assert anti%2==0
#|        eq.append(row)
#|    return idx,count,subspace(eq,count)
#|
#|
#|def doubled(rows,idx,mask):
#|    n=len(rows[0]);ans=[]
#|    for i,row in enumerate(rows):
#|        for t in (0,1):
#|            physical=[0]*(2*n)
#|            for q,a in enumerate(row):
#|                if a:physical[2*q+(t^bool(idx[i,q]&mask))]=a
#|            ans.append(physical)
#|    return ans
#|
#|
#|def xor_selection(rows,sel):
#|    v=0
#|    for j,w in enumerate(rows):
#|        if (sel>>j)&1:v^=w
#|    return v
#|
#|
#|def search_distance(rows,cap=6):
#|    n=len(rows[0]);s=[vector(r) for r in rows];base=pivots(s)
#|    assert all(sym(a,b,n)==0 for a,b in combinations(s,2))
#|    paulis=[]
#|    for q in range(n):
#|        p=[]
#|        for a in (1,2,3):
#|            eps=((a&1)<<q)|((a>>1)<<(n+q));syn=sum(sym(eps,b,n)<<j for j,b in enumerate(s))
#|            p.append((syn,eps))
#|        paulis.append(p)
#|    layers={0:{0:[(0,0)]}}
#|    for d in range(1,cap+1):
#|        r=d//2;l=d-r
#|        if l not in layers:
#|            groups={}
#|            for sites in combinations(range(n),l):
#|                support=sum(1<<q for q in sites)
#|                for selected in product(*(paulis[q] for q in sites)):
#|                    syn=v=0
#|                    for a,b in selected:syn^=a;v^=b
#|                    groups.setdefault(syn,[]).append((support,v))
#|            layers[l]=groups
#|        for syn,items in layers[r].items():
#|            partner=layers[l].get(syn,())
#|            for mask,v in items:
#|                for other,w in partner:
#|                    if not mask&other and reduce(v^w,base):
#|                        logical=v^w
#|                        out=[((logical>>q)&1)+2*((logical>>(n+q))&1) for q in range(n)]
#|                        return d,''.join(LETTER[i] for i in out)
#|    return None,None
#|
#|
#|def all_masks(basis,number=None):
#|    size=1<<len(basis)
#|    choices=(range(1,size) if number is None or number>=size-1 else Random(38129).sample(range(1,size),number))
#|    for bits in choices:yield xor_selection(basis,bits)
#|
#|
#|def census(rows,number=None):
#|    idx,count,basis=presentations(rows);hist=Counter();rankhist=Counter();best=0;show=None
#|    for mask in all_masks(basis,number):
#|        larger=doubled(rows,idx,mask)
#|        d,w=search_distance(larger,5)
#|        hist[str(d)]+=1
#|        n=len(larger[0]);k=n-len(pivots([vector(r) for r in larger]));rankhist[k]+=1
#|        if (d or 6)>best:
#|            best=d or 6;show={"voltage":mask,"n":n,"k":k,"d":d,"logical":w,"rows":format_rows(larger)}
#|    return dict(cotree=count,kernel_dimension=len(basis),checked=sum(hist.values()),distance_histogram=hist,k_histogram=rankhist,best=show)
#|
#|
#|if __name__=='__main__':
#|    rows=read_rows(SEED)
#|    base_d,w=search_distance(rows,3)
#|    assert base_d==3 and len(pivots(map(vector,rows)))==5
#|    report={'seed':SEED,'base_d':base_d,'base_logical':w}
#|    report['double']=census(rows)
#|    print('double result',dict((k,v) for k,v in report['double'].items() if k!='best'),flush=True)
#|    if 'next' in sys.argv:
#|        larger=read_rows(report['double']['best']['rows']);rep=census(larger,128);report['next']=rep
#|        print('next result',dict((k,v) for k,v in rep.items() if k!='best'),flush=True)
#|    (HERE/'gottesman_result.json').write_text(json.dumps(report,indent=1)+'\n')
#|
# END MEMBER
# BEGIN MEMBER  gottesman_result.json
#|{
#| "seed": [
#|  "XYYXZIIZ",
#|  "ZXIZXIZZ",
#|  "XZZIIXZZ",
#|  "YIYZIZXZ",
#|  "YZXIZZIY"
#| ],
#| "base_d": 3,
#| "base_logical": "XZZIIIII",
#| "double": {
#|  "cotree": 18,
#|  "kernel_dimension": 8,
#|  "checked": 255,
#|  "distance_histogram": {
#|   "3": 255
#|  },
#|  "k_histogram": {
#|   "6": 255
#|  },
#|  "best": {
#|   "voltage": 66613,
#|   "n": 16,
#|   "k": 6,
#|   "d": 3,
#|   "logical": "XIIIIIYIXIIIIIII",
#|   "rows": [
#|    "XIYIYIXIZIIIIIZI",
#|    "IXIYIYIXIZIIIIIZ",
#|    "ZIIXIIZIIXIIZIZI",
#|    "IZXIIIIZXIIIIZIZ",
#|    "XIIZIZIIIIXIZIZI",
#|    "IXZIZIIIIIIXIZIZ",
#|    "YIIIYIZIIIIZXIZI",
#|    "IYIIIYIZIIZIIXIZ",
#|    "YIZIXIIIZIIZIIYI",
#|    "IYIZIXIIIZZIIIIY"
#|   ]
#|  }
#| },
#| "next": {
#|  "cotree": 35,
#|  "kernel_dimension": 7,
#|  "checked": 127,
#|  "distance_histogram": {
#|   "3": 127
#|  },
#|  "k_histogram": {
#|   "12": 127
#|  },
#|  "best": {
#|   "voltage": 872416260,
#|   "n": 32,
#|   "k": 12,
#|   "d": 3,
#|   "logical": "XIIIIIIIIIIIYIIIXIIIIIIIIIIIIIII",
#|   "rows": [
#|    "XIIIYIIIYIIIXIIIZIIIIIIIIIIIZIII",
#|    "IXIIIYIIIYIIIXIIIZIIIIIIIIIIIZII",
#|    "IIXIIIYIIIYIIIXIIIZIIIIIIIIIIIZI",
#|    "IIIXIIIYIIIYIIIXIIIZIIIIIIIIIIIZ",
#|    "ZIIIIIXIIIIIZIIIIIXIIIIIZIIIIZII",
#|    "IZIIIIIXIIIIIZIIIIIXIIIIIZIIZIII",
#|    "IIZIXIIIIIIIIIZIXIIIIIIIIIZIIIZI",
#|    "IIIZIXIIIIIIIIIZIXIIIIIIIIIZIIIZ",
#|    "XIIIIIZIIIZIIIIIIIIIXIIIZIIIIZII",
#|    "IXIIIIIZIIIZIIIIIIIIIXIIIZIIZIII",
#|    "IIXIZIIIZIIIIIIIIIIIIIXIIIZIIIZI",
#|    "IIIXIZIIIZIIIIIIIIIIIIIXIIIZIIIZ",
#|    "YIIIIIIIYIIIZIIIIIIIIIZIXIIIZIII",
#|    "IYIIIIIIIYIIIZIIIIIIIIIZIXIIIZII",
#|    "IIYIIIIIIIYIIIZIIIIIZIIIIIXIIIZI",
#|    "IIIYIIIIIIIYIIIZIIIIIZIIIIIXIIIZ",
#|    "YIIIZIIIIXIIIIIIZIIIIIIZIIIIIYII",
#|    "IYIIIZIIXIIIIIIIIZIIIIZIIIIIYIII",
#|    "IIYIIIZIIIXIIIIIIIZIZIIIIIIIIIYI",
#|    "IIIYIIIZIIIXIIIIIIIZIZIIIIIIIIIY"
#|   ]
#|  }
#| }
#|}
#|
# END MEMBER
# BEGIN MEMBER  redundant.py
#|"""Count all distinct six-local spanning row lists and all lists with a tree certificate."""
#|from math import comb
#|from itertools import combinations
#|from collections import Counter
#|from gottesman import *
#|from basis_census import paulis,find_minima
#|
#|
#|def extend(U,a):
#|    return frozenset(U | {u^a for u in U})
#|
#|
#|def all_spanning(local):
#|    subs={frozenset((0,))}
#|    for a in range(1,32):
#|        subs.update(extend(s,a) for s in tuple(subs) if a not in s)
#|    out=Counter()
#|    for U in subs:
#|        codim=5-(len(U).bit_length()-1)
#|        mobius=(-1)**codim*2**(codim*(codim-1)//2)
#|        length=sum(a in U for a,_ in local)
#|        for r in range(5,length+1):out[r]+=mobius*comb(length,r)
#|    return out
#|
#|
#|def run():
#|    seed=read_rows(SEED);n=len(seed[0]);vals=list(map(vector,seed))
#|    stabs=[(i,paulis(xor_selection(vals,i),n)) for i in range(1,32)]
#|    cands=[(i,v) for i,v in stabs if sum(bool(t) for t in v)<=6]
#|    witnesses=find_minima(seed);alltree=Counter()
#|    for w in witnesses:
#|        site=[q for q,t in enumerate(w) if t]
#|        signatures=[sum(int(bool(v[q] and v[q]!=w[q]))<<j for j,q in enumerate(site)) for _,v in cands]
#|        silent=[i for i,s in enumerate(signatures) if not s];active=[i for i,s in enumerate(signatures) if s]
#|        for length in range(3,len(silent)+1):
#|            for rows in combinations(silent,length):
#|                if len(pivots(cands[q][0] for q in rows))!=3:continue
#|                mask=sum(1<<q for q in rows)
#|                for a,b in combinations(active,2):
#|                    if signatures[a]!=signatures[b]:
#|                        alltree[mask|(1<<a)|(1<<b)]+=1
#|    stat=Counter(q.bit_count() for q in alltree);spanning=all_spanning(cands)
#|    return {'spanning_by_size':dict(sorted(spanning.items())), 'tree_proved_by_size':dict(sorted(stat.items())),
#|            'total_spanning':sum(spanning.values()),'total_tree_proved':len(alltree),
#|            'basis_histogram':dict(sorted(Counter(v for mask,v in alltree.items() if mask.bit_count()==5).items()))}
#|
#|
#|if __name__=='__main__':
#|    s=run();(HERE/'redundant_results.json').write_text(json.dumps(s,indent=1)+'\n');print(s)
#|
# END MEMBER
# BEGIN MEMBER  redundant_escape.json
#|{
#| "attempts": 2404,
#| "six_row_candidates": 655,
#| "count_checked_binary": 334361,
#| "base_rows": [
#|  "XYYXZIIZ",
#|  "IZIXYZYZ",
#|  "XIZXYYXI",
#|  "XXXYIIXY",
#|  "IYYYIXYX",
#|  "YXIIYXXX"
#| ],
#| "voltage": 2319661,
#| "n": 16,
#| "k": 5,
#| "d": 4,
#| "logical": "XYYIIIIYIIIIIIII",
#| "rows": [
#|  "XIYIYIXIZIIIIIZI",
#|  "IXIYIYIXIZIIIIIZ",
#|  "IIZIIIIXYIZIYIIZ",
#|  "IIIZIIXIIYIZIYZI",
#|  "XIIIIZXIIYYIXIII",
#|  "IXIIZIIXYIIYIXII",
#|  "XIIXXIIYIIIIXIYI",
#|  "IXXIIXYIIIIIIXIY",
#|  "IIYIIYIYIIXIIYIX",
#|  "IIIYYIYIIIIXYIXI",
#|  "YIXIIIIIYIXIIXXI",
#|  "IYIXIIIIIYIXXIIX"
#| ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  redundant_results.json
#|{
#| "spanning_by_size": {
#|  "5": 48384,
#|  "6": 299264,
#|  "7": 1096256,
#|  "8": 3032568,
#|  "9": 6857312,
#|  "10": 13098624,
#|  "11": 21465360,
#|  "12": 30419564,
#|  "13": 37441824,
#|  "14": 40116576,
#|  "15": 37442160,
#|  "16": 30421755,
#|  "17": 21474180,
#|  "18": 13123110,
#|  "19": 6906900,
#|  "20": 3108105,
#|  "21": 1184040,
#|  "22": 376740,
#|  "23": 98280,
#|  "24": 20475,
#|  "25": 3276,
#|  "26": 378,
#|  "27": 28,
#|  "28": 1
#| },
#| "tree_proved_by_size": {
#|  "5": 48384,
#|  "6": 193144,
#|  "7": 172872,
#|  "8": 57624,
#|  "9": 8232
#| },
#| "total_spanning": 268035160,
#| "total_tree_proved": 480256,
#| "basis_histogram": {
#|  "2": 2352,
#|  "3": 7392,
#|  "4": 13776,
#|  "5": 10080,
#|  "6": 7056,
#|  "7": 6048,
#|  "8": 1680
#| }
#|}
#|
# END MEMBER
# BEGIN MEMBER  replay.json
#|{
#|  "redundant_escape": {
#|    "n": 16,
#|    "k": 5,
#|    "d": 4
#|  },
#|  "base_nonzero_distinct_single_Pauli_syndromes": 24,
#|  "all_six_local_bases": 48384,
#|  "minimum_tree_witnesses_per_basis": 2,
#|  "all_tree_certified_spanning_lists": 480256,
#|  "first_connected_binary_gauge_classes": 255,
#|  "second_connected_binary_gauge_classes_for_selected_first": 127
#|}
#|
# END MEMBER
# BEGIN MEMBER  verify.py
#|"""Portable replay of the all-presentations obstruction and the finite double-cover tests."""
#|from itertools import combinations, product
#|from pathlib import Path
#|import json
#|from gottesman import HERE,SEED,read_rows,vector,sym,pivots,search_distance,census,presentations,doubled,format_rows,reduce
#|from basis_census import full
#|from redundant import run
#|
#|
#|def normalized(value):
#|    return json.loads(json.dumps(value))
#|
#|
#|def main():
#|    physical=read_rows(SEED)
#|    vectors=list(map(vector,physical))
#|    assert all(sym(a,b,8)==0 for a,b in combinations(vectors,2))
#|    assert len(pivots(vectors))==5
#|    syndromes=[]
#|    for q in range(8):
#|        for a in (1,2,3):
#|            w=((a&1)<<q)|((a>>1)<<(8+q))
#|            syndromes.append(sum(sym(w,g,8)<<j for j,g in enumerate(vectors)))
#|    assert 0 not in syndromes and len(set(syndromes))==24
#|    base=full()
#|    assert normalized(base)==json.loads((HERE/'basis_census.json').read_text())
#|    assert base['six_local_bases']==48384 and min(base['surviving_tree_logical_histogram'])==2
#|    extra=run()
#|    assert normalized(extra)==json.loads((HERE/'redundant_results.json').read_text())
#|    assert extra['basis_histogram']==base['surviving_tree_logical_histogram']
#|    assert extra['total_tree_proved']==480256
#|    rep=json.loads((HERE/'gottesman_result.json').read_text())
#|    assert tuple(rep[k] for k in ('base_d','base_logical'))==search_distance(physical,3)
#|    a=census(physical)
#|    assert normalized(a)==rep['double']
#|    b=census(read_rows(a['best']['rows']),128)
#|    assert normalized(b)==rep['next']
#|    red=json.loads((HERE/'redundant_escape.json').read_text())
#|    extra_rows=read_rows(red['base_rows'])
#|    assert len(extra_rows)==6 and all(reduce(vector(r),pivots(vectors))==0 for r in extra_rows)
#|    assert len(pivots(map(vector,extra_rows)))==5
#|    assert all(sum(map(bool,r))==6 for r in extra_rows)
#|    idx,_,directions=presentations(extra_rows)
#|    voltage=red['voltage']
#|    assert voltage and reduce(voltage,pivots(directions))==0
#|    lift=doubled(extra_rows,idx,voltage)
#|    assert format_rows(lift)==red['rows']
#|    mat=list(map(vector,lift));basis=pivots(mat)
#|    assert all(sym(a,b,16)==0 for a,b in combinations(mat,2)) and len(basis)==11
#|    for weight in (1,2,3):
#|        for sites in combinations(range(16),weight):
#|            for letters in product((1,2,3),repeat=weight):
#|                error=sum(((t&1)<<q)|((t>>1)<<(16+q)) for q,t in zip(sites,letters))
#|                if all(sym(error,g,16)==0 for g in mat):assert reduce(error,basis)==0
#|    candidate=read_rows([red['logical']])[0];v=vector(candidate)
#|    assert sum(map(bool,candidate))==4 and all(sym(v,g,16)==0 for g in mat) and reduce(v,basis)
#|    assert search_distance(lift,4)==(4,red['logical'])
#|    print(json.dumps({'redundant_escape':{'n':16,'k':5,'d':4},'base_nonzero_distinct_single_Pauli_syndromes':24,
#|                      'all_six_local_bases':base['six_local_bases'],
#|                      'minimum_tree_witnesses_per_basis':min(base['surviving_tree_logical_histogram']),
#|                      'all_tree_certified_spanning_lists':extra['total_tree_proved'],
#|                      'first_connected_binary_gauge_classes':a['checked'],
#|                      'second_connected_binary_gauge_classes_for_selected_first':b['checked']},indent=2))
#|
#|
#|if __name__=='__main__':main()
#|
# END MEMBER
