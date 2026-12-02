# -*- coding: utf-8 -*-
# # PHYS-0001 bicycle cover census
# 
# Two explicitly reconstructed codes meet the finite 15 percent rate and weight-six checks. Each qubit participates in exactly three checks of each type. Each seed has exact distances $d_X=d_Z=6$.
# 
# | Seed | X / Z ranks | Connected doubles | Largest double rate | Connected triples | Largest triple rate |
# |---|---:|---:|---:|---:|---:|
# | Bravyi et al. `[[72,12,6]]` | 30 / 30 | 511 | 18/144 = 12.5% | 4,684 | 24/216 = 11.11% |
# | Liang et al. `[[62,10,6]]` | 26 / 26 | 15 | 10/124 = 8.06% | 46 | 14/186 = 7.53% |
# 
# The counts identify covers related by relabeling sheets over the same labeled base. They can count physically isomorphic codes more than once if a base automorphism relates them. All results about covers concern the displayed full check presentations.
# 
# ## Reproduce
# 
# Python 3.10 or newer suffices. The quick check reconstructs both sparse matrices, verifies commutation, degrees and ranks, proves both distances, and enumerates all stabilizers of weight at most six. The full check also constructs and row-reduces the ordinary binary check matrices for every connected double and triple cover.
# 
# ```sh
# python3 verify_covers.py
# python3 verify_covers.py --census
# ```
# 
# `seeds.json` contains the sparse matrices and physical logical witnesses. `expected.json` contains the exact distributions. `verification.txt` records the full run. The verifier searches every support of weight at most five as a union of up to two and up to three sites using equal syndromes. It checks each weight-six witness against both the opposite checks and its own stabilizer span. To enumerate stabilizers of weight at most six it joins all pairs of up to three sites having equal residual modulo the stabilizer space. In each sector the only nonzero results are the original weight-six checks. A mixed stabilizer of weight at most six would require identical supports for its pure X and Z parts. None coincide. Thus row recombination, including mixed checks, creates no additional check of allowed weight on either fixed code.
# 
# ## Complete covers through three sheets
# 
# Each opposite-check intersection in these presentations has zero or two data. Give each check-data incidence a sheet permutation. Independent relabeling of sheets at each node can set all labels on a spanning tree of the incidence graph to the identity. Remaining labels live on chords. Suppose opposite rows $i,j$ share $u,v$. Their lifts commute precisely when the two routes from row $i$ to row $j$ give the same permutation. Each lifted row then shares either zero or two sites with each opposite lifted row.
# 
# For doubles all labels are translations over $\mathbb F_2$. Square conditions give a binary kernel, of dimension 9 or 4 for the respective seeds. Every nonzero chord assignment is transitive. For triples, a transitive subgroup of $S_3$ is $C_3$ or $S_3$. Label sheets by $\mathbb F_3$. The affine maps $s\mapsto(-1)^e s+a$ represent all permutations. With all signs zero, the translation equations form an ordinary ternary kernel. Negating a nonzero vector gives the same cover by sheet relabeling.
# 
# For nonzero sign vector $e$, the square with checks $i,j$ and data $u,v$ imposes the binary sign equation and the ternary linear equation
# 
# $$
# (-1)^{e_{ju}}(a_{iu}-a_{ju})=(-1)^{e_{jv}}(a_{iv}-a_{jv}).
# $$
# 
# Global translation sets the offset of one chosen negative chord to zero. The zero offset assignment then generates only a single reflection and is intransitive. Every nonzero solution generates $S_3$, since the chosen reflection fixes zero and another generator moves it. Global inversion identifies each vector with its negative. This exhausts and uniquely parametrizes the sheet-relabeling classes over each fixed sign vector.
# 
# | Seed and monodromy | Logical dimensions with multiplicities |
# |---|---|
# | 72, cyclic double | 12 (408), 14 (36), 16 (58), 18 (9) |
# | 72, cyclic triple | 12 (2,800), 16 (360), 20 (108), 24 (12) |
# | 72, nonregular triple | 12 (504), 14 (240), 16 (420), 20 (240) |
# | 62, cyclic double | 10 (15) |
# | 62, cyclic triple | 10 (38), 14 (2) |
# | 62, nonregular triple | 10 (6) |
# 
# For the 72-qubit seed the ternary dimensions after anchoring a reflection are 0, 3 and 6 for 484, 24 and 3 sign vectors, giving $24(3^3-1)/2+3(3^6-1)/2=1,404$ nonregular triples. The 62-qubit seed has nine sign vectors of dimension zero and six of dimension one.
# 
# ## Every connected 2-group cover
# 
# For a two-sheet lift of a binary matrix $H$, write the matrix in sheet order as
# 
# $$
# \begin{pmatrix}H+E&E\\ E&H+E\end{pmatrix}.
# $$
# 
# Invertible row and column changes give the block form $\left(\begin{smallmatrix}H&E\\0&H\end{smallmatrix}\right)$, with rank at least $2\operatorname{rank}H$. If $L$ has rows forming a basis of the left kernel of $H$, and $R$ has columns forming a basis of its right kernel, elimination gives the exact surplus rank $\operatorname{rank}(LER)$. Applying the inequality independently to both CSS sectors proves $k'/n'\le k/n$ at each double step.
# 
# A connected finite graph cover with transitive 2-group monodromy has a point stabilizer $J$ in a finite 2-group $G$. A chain from $J$ to $G$ with successive index two factors the cover into connected doubles. Such a chain exists by the normalizer condition for finite $p$-groups. Square conditions descend to all intermediate sheet actions. Thus the first double bounds every nontrivial connected 2-group cover of the full 72-qubit presentation by rate $1/8$. The corresponding bound for the 62-qubit presentation is $5/62$. The same rank argument applies to a tower of doubles after any triple in the table.
# 
# ## Every connected elementary abelian 3-group cover
# 
# Let the deck group be $V=(C_3)^r$, of order $s=3^r>1$. An abelian transitive action is regular after passing to its faithful quotient. Over $\mathbb F_4$, the ordinary binary check matrices split into character blocks for the $s$ distinct characters. The trivial block contributes the parent dimension $k$. For a nontrivial character, the inverse character is its Frobenius conjugate and contributes the same dimension $k_\chi$. Together with the trivial block they are exactly the three blocks of the corresponding connected cyclic triple quotient. Their adjoint pairs the character in one side with its inverse on the other, whose rank agrees by Frobenius.
# 
# For the 72-qubit case $12+2k_\chi\le24$, hence $k_\chi\le6$. Summing over characters yields
# 
# $$
# K\le 12+6(s-1),\qquad \frac{K}{72s}\le \frac{1+1/s}{12}\le 1/9 .
# $$
# 
# For the 62-qubit case $10+2k_\chi\le14$, hence $K\le10+2(s-1)$ and $K/(62s)\le(2+8/s)/62\le7/93$. These results cover every rank of elementary abelian 3-group admitting a connected action here. Higher-exponent and nonabelian 3-groups require additional arguments.
# 
# ## Source constructions
# 
# Bravyi et al., *High-threshold and low-overhead fault-tolerant quantum memory*, Table 2, specify $x^3+y+y^2,\ y^3+x+x^2$ on $C_6\times C_6$. Rates here count data qubits. [Published paper](https://doi.org/10.1038/s41586-024-07107-7) and [author manuscript](https://arxiv.org/html/2308.07915v2).
# 
# Liang et al., *Generalized toric codes on twisted tori for quantum error correction*, give $1+y^3+y^8,\ 1+y+y^{12}$ at cyclic order 31 in their table of generalized bicycle codes. Swapping the polynomial blocks recovers the package convention. Both finite seeds have prior published constructions. [Author manuscript](https://arxiv.org/html/2503.03827v3).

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

RUNS = [['verify_covers.py']]
FULL_RUNS = [['verify_covers.py', '--census']]
INDEX = {'expected.json': ('utf8', '5b634be200857f892494632ac988fd25d3ca93f5778743fbb37bd451a3736354', 765), 'seeds.json': ('utf8', '31d901a6ad767a00fff1b235d41cf2bb16a48e357f29dee5589bd4a25ee81a84', 8303), 'verify_covers.py': ('utf8', '36e6549b7b098f4ea46111da7fe26fbdbe428e8b031810935edd9c9592c1e218', 9106)}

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


# BEGIN MEMBER  expected.json
#|{
#|  "Bravyi72": {
#|    "chords": 289,
#|    "squares": 324,
#|    "sign_dim": 9,
#|    "rotation_dim": 8,
#|    "double": {
#|      "12": 408,
#|      "14": 36,
#|      "16": 58,
#|      "18": 9
#|    },
#|    "cyclic_triple": {
#|      "12": 2800,
#|      "20": 108,
#|      "16": 360,
#|      "24": 12
#|    },
#|    "S3_triple": {
#|      "12": 504,
#|      "14": 240,
#|      "16": 420,
#|      "20": 240
#|    },
#|    "S3_residual_dimension": {
#|      "0": 484,
#|      "3": 24,
#|      "6": 3
#|    }
#|  },
#|  "Liang62": {
#|    "chords": 249,
#|    "squares": 279,
#|    "sign_dim": 4,
#|    "rotation_dim": 4,
#|    "double": {
#|      "10": 15
#|    },
#|    "cyclic_triple": {
#|      "10": 38,
#|      "14": 2
#|    },
#|    "S3_triple": {
#|      "10": 6
#|    },
#|    "S3_residual_dimension": {
#|      "0": 9,
#|      "1": 6
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  seeds.json
#|{
#| "Bravyi72": {
#|  "n": 72,
#|  "k": 12,
#|  "ranks": [
#|   30,
#|   30
#|  ],
#|  "group": [
#|   6,
#|   6
#|  ],
#|  "A": [
#|   18,
#|   1,
#|   2
#|  ],
#|  "B": [
#|   3,
#|   6,
#|   12
#|  ],
#|  "X_checks": [
#|   [
#|    4,
#|    5,
#|    18,
#|    39,
#|    60,
#|    66
#|   ],
#|   [
#|    0,
#|    5,
#|    19,
#|    40,
#|    61,
#|    67
#|   ],
#|   [
#|    0,
#|    1,
#|    20,
#|    41,
#|    62,
#|    68
#|   ],
#|   [
#|    1,
#|    2,
#|    21,
#|    36,
#|    63,
#|    69
#|   ],
#|   [
#|    2,
#|    3,
#|    22,
#|    37,
#|    64,
#|    70
#|   ],
#|   [
#|    3,
#|    4,
#|    23,
#|    38,
#|    65,
#|    71
#|   ],
#|   [
#|    10,
#|    11,
#|    24,
#|    36,
#|    45,
#|    66
#|   ],
#|   [
#|    6,
#|    11,
#|    25,
#|    37,
#|    46,
#|    67
#|   ],
#|   [
#|    6,
#|    7,
#|    26,
#|    38,
#|    47,
#|    68
#|   ],
#|   [
#|    7,
#|    8,
#|    27,
#|    39,
#|    42,
#|    69
#|   ],
#|   [
#|    8,
#|    9,
#|    28,
#|    40,
#|    43,
#|    70
#|   ],
#|   [
#|    9,
#|    10,
#|    29,
#|    41,
#|    44,
#|    71
#|   ],
#|   [
#|    16,
#|    17,
#|    30,
#|    36,
#|    42,
#|    51
#|   ],
#|   [
#|    12,
#|    17,
#|    31,
#|    37,
#|    43,
#|    52
#|   ],
#|   [
#|    12,
#|    13,
#|    32,
#|    38,
#|    44,
#|    53
#|   ],
#|   [
#|    13,
#|    14,
#|    33,
#|    39,
#|    45,
#|    48
#|   ],
#|   [
#|    14,
#|    15,
#|    34,
#|    40,
#|    46,
#|    49
#|   ],
#|   [
#|    15,
#|    16,
#|    35,
#|    41,
#|    47,
#|    50
#|   ],
#|   [
#|    0,
#|    22,
#|    23,
#|    42,
#|    48,
#|    57
#|   ],
#|   [
#|    1,
#|    18,
#|    23,
#|    43,
#|    49,
#|    58
#|   ],
#|   [
#|    2,
#|    18,
#|    19,
#|    44,
#|    50,
#|    59
#|   ],
#|   [
#|    3,
#|    19,
#|    20,
#|    45,
#|    51,
#|    54
#|   ],
#|   [
#|    4,
#|    20,
#|    21,
#|    46,
#|    52,
#|    55
#|   ],
#|   [
#|    5,
#|    21,
#|    22,
#|    47,
#|    53,
#|    56
#|   ],
#|   [
#|    6,
#|    28,
#|    29,
#|    48,
#|    54,
#|    63
#|   ],
#|   [
#|    7,
#|    24,
#|    29,
#|    49,
#|    55,
#|    64
#|   ],
#|   [
#|    8,
#|    24,
#|    25,
#|    50,
#|    56,
#|    65
#|   ],
#|   [
#|    9,
#|    25,
#|    26,
#|    51,
#|    57,
#|    60
#|   ],
#|   [
#|    10,
#|    26,
#|    27,
#|    52,
#|    58,
#|    61
#|   ],
#|   [
#|    11,
#|    27,
#|    28,
#|    53,
#|    59,
#|    62
#|   ],
#|   [
#|    12,
#|    34,
#|    35,
#|    54,
#|    60,
#|    69
#|   ],
#|   [
#|    13,
#|    30,
#|    35,
#|    55,
#|    61,
#|    70
#|   ],
#|   [
#|    14,
#|    30,
#|    31,
#|    56,
#|    62,
#|    71
#|   ],
#|   [
#|    15,
#|    31,
#|    32,
#|    57,
#|    63,
#|    66
#|   ],
#|   [
#|    16,
#|    32,
#|    33,
#|    58,
#|    64,
#|    67
#|   ],
#|   [
#|    17,
#|    33,
#|    34,
#|    59,
#|    65,
#|    68
#|   ]
#|  ],
#|  "Z_checks": [
#|   [
#|    3,
#|    6,
#|    12,
#|    37,
#|    38,
#|    54
#|   ],
#|   [
#|    4,
#|    7,
#|    13,
#|    38,
#|    39,
#|    55
#|   ],
#|   [
#|    5,
#|    8,
#|    14,
#|    39,
#|    40,
#|    56
#|   ],
#|   [
#|    0,
#|    9,
#|    15,
#|    40,
#|    41,
#|    57
#|   ],
#|   [
#|    1,
#|    10,
#|    16,
#|    36,
#|    41,
#|    58
#|   ],
#|   [
#|    2,
#|    11,
#|    17,
#|    36,
#|    37,
#|    59
#|   ],
#|   [
#|    9,
#|    12,
#|    18,
#|    43,
#|    44,
#|    60
#|   ],
#|   [
#|    10,
#|    13,
#|    19,
#|    44,
#|    45,
#|    61
#|   ],
#|   [
#|    11,
#|    14,
#|    20,
#|    45,
#|    46,
#|    62
#|   ],
#|   [
#|    6,
#|    15,
#|    21,
#|    46,
#|    47,
#|    63
#|   ],
#|   [
#|    7,
#|    16,
#|    22,
#|    42,
#|    47,
#|    64
#|   ],
#|   [
#|    8,
#|    17,
#|    23,
#|    42,
#|    43,
#|    65
#|   ],
#|   [
#|    15,
#|    18,
#|    24,
#|    49,
#|    50,
#|    66
#|   ],
#|   [
#|    16,
#|    19,
#|    25,
#|    50,
#|    51,
#|    67
#|   ],
#|   [
#|    17,
#|    20,
#|    26,
#|    51,
#|    52,
#|    68
#|   ],
#|   [
#|    12,
#|    21,
#|    27,
#|    52,
#|    53,
#|    69
#|   ],
#|   [
#|    13,
#|    22,
#|    28,
#|    48,
#|    53,
#|    70
#|   ],
#|   [
#|    14,
#|    23,
#|    29,
#|    48,
#|    49,
#|    71
#|   ],
#|   [
#|    21,
#|    24,
#|    30,
#|    36,
#|    55,
#|    56
#|   ],
#|   [
#|    22,
#|    25,
#|    31,
#|    37,
#|    56,
#|    57
#|   ],
#|   [
#|    23,
#|    26,
#|    32,
#|    38,
#|    57,
#|    58
#|   ],
#|   [
#|    18,
#|    27,
#|    33,
#|    39,
#|    58,
#|    59
#|   ],
#|   [
#|    19,
#|    28,
#|    34,
#|    40,
#|    54,
#|    59
#|   ],
#|   [
#|    20,
#|    29,
#|    35,
#|    41,
#|    54,
#|    55
#|   ],
#|   [
#|    0,
#|    27,
#|    30,
#|    42,
#|    61,
#|    62
#|   ],
#|   [
#|    1,
#|    28,
#|    31,
#|    43,
#|    62,
#|    63
#|   ],
#|   [
#|    2,
#|    29,
#|    32,
#|    44,
#|    63,
#|    64
#|   ],
#|   [
#|    3,
#|    24,
#|    33,
#|    45,
#|    64,
#|    65
#|   ],
#|   [
#|    4,
#|    25,
#|    34,
#|    46,
#|    60,
#|    65
#|   ],
#|   [
#|    5,
#|    26,
#|    35,
#|    47,
#|    60,
#|    61
#|   ],
#|   [
#|    0,
#|    6,
#|    33,
#|    48,
#|    67,
#|    68
#|   ],
#|   [
#|    1,
#|    7,
#|    34,
#|    49,
#|    68,
#|    69
#|   ],
#|   [
#|    2,
#|    8,
#|    35,
#|    50,
#|    69,
#|    70
#|   ],
#|   [
#|    3,
#|    9,
#|    30,
#|    51,
#|    70,
#|    71
#|   ],
#|   [
#|    4,
#|    10,
#|    31,
#|    52,
#|    66,
#|    71
#|   ],
#|   [
#|    5,
#|    11,
#|    32,
#|    53,
#|    66,
#|    67
#|   ]
#|  ],
#|  "X_logical": [
#|   0,
#|   3,
#|   9,
#|   12,
#|   27,
#|   33
#|  ],
#|  "Z_logical": [
#|   0,
#|   1,
#|   4,
#|   5,
#|   21,
#|   23
#|  ]
#| },
#| "Liang62": {
#|  "n": 62,
#|  "k": 10,
#|  "ranks": [
#|   26,
#|   26
#|  ],
#|  "group": [
#|   31,
#|   1
#|  ],
#|  "A": [
#|   0,
#|   1,
#|   12
#|  ],
#|  "B": [
#|   0,
#|   3,
#|   8
#|  ],
#|  "X_checks": [
#|   [
#|    0,
#|    19,
#|    30,
#|    31,
#|    54,
#|    59
#|   ],
#|   [
#|    0,
#|    1,
#|    20,
#|    32,
#|    55,
#|    60
#|   ],
#|   [
#|    1,
#|    2,
#|    21,
#|    33,
#|    56,
#|    61
#|   ],
#|   [
#|    2,
#|    3,
#|    22,
#|    31,
#|    34,
#|    57
#|   ],
#|   [
#|    3,
#|    4,
#|    23,
#|    32,
#|    35,
#|    58
#|   ],
#|   [
#|    4,
#|    5,
#|    24,
#|    33,
#|    36,
#|    59
#|   ],
#|   [
#|    5,
#|    6,
#|    25,
#|    34,
#|    37,
#|    60
#|   ],
#|   [
#|    6,
#|    7,
#|    26,
#|    35,
#|    38,
#|    61
#|   ],
#|   [
#|    7,
#|    8,
#|    27,
#|    31,
#|    36,
#|    39
#|   ],
#|   [
#|    8,
#|    9,
#|    28,
#|    32,
#|    37,
#|    40
#|   ],
#|   [
#|    9,
#|    10,
#|    29,
#|    33,
#|    38,
#|    41
#|   ],
#|   [
#|    10,
#|    11,
#|    30,
#|    34,
#|    39,
#|    42
#|   ],
#|   [
#|    0,
#|    11,
#|    12,
#|    35,
#|    40,
#|    43
#|   ],
#|   [
#|    1,
#|    12,
#|    13,
#|    36,
#|    41,
#|    44
#|   ],
#|   [
#|    2,
#|    13,
#|    14,
#|    37,
#|    42,
#|    45
#|   ],
#|   [
#|    3,
#|    14,
#|    15,
#|    38,
#|    43,
#|    46
#|   ],
#|   [
#|    4,
#|    15,
#|    16,
#|    39,
#|    44,
#|    47
#|   ],
#|   [
#|    5,
#|    16,
#|    17,
#|    40,
#|    45,
#|    48
#|   ],
#|   [
#|    6,
#|    17,
#|    18,
#|    41,
#|    46,
#|    49
#|   ],
#|   [
#|    7,
#|    18,
#|    19,
#|    42,
#|    47,
#|    50
#|   ],
#|   [
#|    8,
#|    19,
#|    20,
#|    43,
#|    48,
#|    51
#|   ],
#|   [
#|    9,
#|    20,
#|    21,
#|    44,
#|    49,
#|    52
#|   ],
#|   [
#|    10,
#|    21,
#|    22,
#|    45,
#|    50,
#|    53
#|   ],
#|   [
#|    11,
#|    22,
#|    23,
#|    46,
#|    51,
#|    54
#|   ],
#|   [
#|    12,
#|    23,
#|    24,
#|    47,
#|    52,
#|    55
#|   ],
#|   [
#|    13,
#|    24,
#|    25,
#|    48,
#|    53,
#|    56
#|   ],
#|   [
#|    14,
#|    25,
#|    26,
#|    49,
#|    54,
#|    57
#|   ],
#|   [
#|    15,
#|    26,
#|    27,
#|    50,
#|    55,
#|    58
#|   ],
#|   [
#|    16,
#|    27,
#|    28,
#|    51,
#|    56,
#|    59
#|   ],
#|   [
#|    17,
#|    28,
#|    29,
#|    52,
#|    57,
#|    60
#|   ],
#|   [
#|    18,
#|    29,
#|    30,
#|    53,
#|    58,
#|    61
#|   ]
#|  ],
#|  "Z_checks": [
#|   [
#|    0,
#|    3,
#|    8,
#|    31,
#|    32,
#|    43
#|   ],
#|   [
#|    1,
#|    4,
#|    9,
#|    32,
#|    33,
#|    44
#|   ],
#|   [
#|    2,
#|    5,
#|    10,
#|    33,
#|    34,
#|    45
#|   ],
#|   [
#|    3,
#|    6,
#|    11,
#|    34,
#|    35,
#|    46
#|   ],
#|   [
#|    4,
#|    7,
#|    12,
#|    35,
#|    36,
#|    47
#|   ],
#|   [
#|    5,
#|    8,
#|    13,
#|    36,
#|    37,
#|    48
#|   ],
#|   [
#|    6,
#|    9,
#|    14,
#|    37,
#|    38,
#|    49
#|   ],
#|   [
#|    7,
#|    10,
#|    15,
#|    38,
#|    39,
#|    50
#|   ],
#|   [
#|    8,
#|    11,
#|    16,
#|    39,
#|    40,
#|    51
#|   ],
#|   [
#|    9,
#|    12,
#|    17,
#|    40,
#|    41,
#|    52
#|   ],
#|   [
#|    10,
#|    13,
#|    18,
#|    41,
#|    42,
#|    53
#|   ],
#|   [
#|    11,
#|    14,
#|    19,
#|    42,
#|    43,
#|    54
#|   ],
#|   [
#|    12,
#|    15,
#|    20,
#|    43,
#|    44,
#|    55
#|   ],
#|   [
#|    13,
#|    16,
#|    21,
#|    44,
#|    45,
#|    56
#|   ],
#|   [
#|    14,
#|    17,
#|    22,
#|    45,
#|    46,
#|    57
#|   ],
#|   [
#|    15,
#|    18,
#|    23,
#|    46,
#|    47,
#|    58
#|   ],
#|   [
#|    16,
#|    19,
#|    24,
#|    47,
#|    48,
#|    59
#|   ],
#|   [
#|    17,
#|    20,
#|    25,
#|    48,
#|    49,
#|    60
#|   ],
#|   [
#|    18,
#|    21,
#|    26,
#|    49,
#|    50,
#|    61
#|   ],
#|   [
#|    19,
#|    22,
#|    27,
#|    31,
#|    50,
#|    51
#|   ],
#|   [
#|    20,
#|    23,
#|    28,
#|    32,
#|    51,
#|    52
#|   ],
#|   [
#|    21,
#|    24,
#|    29,
#|    33,
#|    52,
#|    53
#|   ],
#|   [
#|    22,
#|    25,
#|    30,
#|    34,
#|    53,
#|    54
#|   ],
#|   [
#|    0,
#|    23,
#|    26,
#|    35,
#|    54,
#|    55
#|   ],
#|   [
#|    1,
#|    24,
#|    27,
#|    36,
#|    55,
#|    56
#|   ],
#|   [
#|    2,
#|    25,
#|    28,
#|    37,
#|    56,
#|    57
#|   ],
#|   [
#|    3,
#|    26,
#|    29,
#|    38,
#|    57,
#|    58
#|   ],
#|   [
#|    4,
#|    27,
#|    30,
#|    39,
#|    58,
#|    59
#|   ],
#|   [
#|    0,
#|    5,
#|    28,
#|    40,
#|    59,
#|    60
#|   ],
#|   [
#|    1,
#|    6,
#|    29,
#|    41,
#|    60,
#|    61
#|   ],
#|   [
#|    2,
#|    7,
#|    30,
#|    31,
#|    42,
#|    61
#|   ]
#|  ],
#|  "X_logical": [
#|   0,
#|   3,
#|   6,
#|   26,
#|   49,
#|   60
#|  ],
#|  "Z_logical": [
#|   0,
#|   12,
#|   19,
#|   20,
#|   44,
#|   47
#|  ]
#| }
#|}
#|
# END MEMBER
# BEGIN MEMBER  verify_covers.py
#|"""Reconstruct every degree-2 and degree-3 cover. Python 3.10+, standard library.
#|
#|Default checks the 72- and 62-qubit seeds and their stored distance witnesses.
#|--census performs the complete census on each full presentation.
#|"""
#|import argparse
#|from collections import Counter, defaultdict
#|from itertools import combinations, product
#|import json
#|from pathlib import Path
#|
#|ROOT = Path(__file__).resolve().parent
#|
#|def binary_pivots(rows):
#|    pivots = {}
#|    for row in rows:
#|        while row:
#|            top = row.bit_length() - 1
#|            if top not in pivots:
#|                pivots[top] = row
#|                break
#|            row ^= pivots[top]
#|    return pivots
#|
#|def outside(word, pivots):
#|    while word:
#|        top = word.bit_length() - 1
#|        if top not in pivots:
#|            return True
#|        word ^= pivots[top]
#|    return False
#|
#|def mask(support):
#|    return sum(1 << q for q in support)
#|
#|def matrix_from_polynomials(order, a, b):
#|    h, w = order
#|    size = h*w
#|    def shift(i,j,sign):
#|        return w*((i//w + sign*(j//w))%h) + (i%w + sign*(j%w))%w
#|    def rows(ls,rs,s):
#|        return [sorted([shift(i,j,s) for j in ls]+[size+shift(i,j,s) for j in rs]) for i in range(size)]
#|    return rows(a,b,-1), rows(b,a,1)
#|
#|def distance_certificate(rows, stabilizers, n, witness):
#|    columns = [0]*n
#|    for i, row in enumerate(rows):
#|        for q in row:
#|            columns[q] |= 1 << i
#|    pivots = binary_pivots(map(mask, stabilizers))
#|    def syndrome(support):
#|        result = 0
#|        for q in support:
#|            result ^= columns[q]
#|        return result
#|    # All sets of at most five sites split into at most two and at most three sites.
#|    short = defaultdict(list)
#|    for size in range(3):
#|        for support in combinations(range(n),size):
#|            short[syndrome(support)].append(mask(support))
#|    for size in range(4):
#|        for support in combinations(range(n),size):
#|            word = mask(support)
#|            for other in short.get(syndrome(support),()):
#|                assert not outside(word^other,pivots), "logical operator of weight at most five"
#|    assert len(witness)==6 and len(set(witness))==6 and syndrome(witness)==0
#|    assert outside(mask(witness),pivots), "witness lies in stabilizer span"
#|
#|def all_small_stabilizers(rows,n):
#|    # Membership syndrome is reduction modulo the row span. Pair all sets of up to
#|    # three sites with the same residual, hence list all stabilizers of weight <=6.
#|    pivots = binary_pivots(map(mask,rows))
#|    residuals = []
#|    for q in range(n):
#|        v = 1<<q
#|        for pivot in sorted(pivots,reverse=True):
#|            if (v>>pivot)&1:
#|                v ^= pivots[pivot]
#|        residuals.append(v)
#|    seen = defaultdict(list)
#|    found = set()
#|    for size in range(4):
#|        for support in combinations(range(n),size):
#|            s = 0
#|            for q in support:
#|                s ^= residuals[q]
#|            word = mask(support)
#|            for prior in seen[s]:
#|                found.add(word^prior)
#|            seen[s].append(word)
#|    return found
#|
#|def field_kernel(equations, n, p):
#|    """Sparse echelon elimination over F2 or F3, then solve for each free coordinate."""
#|    pivots = {}
#|    for equation in equations:
#|        row = {i:v%p for i,v in equation.items() if v%p}
#|        while row:
#|            top = max(row)
#|            coefficient = row[top]
#|            if top not in pivots:
#|                inverse = pow(coefficient,-1,p)
#|                pivots[top] = {i:(v*inverse)%p for i,v in row.items()}
#|                break
#|            for i,v in pivots[top].items():
#|                value = (row.get(i,0)-coefficient*v)%p
#|                if value:
#|                    row[i] = value
#|                else:
#|                    row.pop(i,None)
#|    ordered = sorted(pivots.items())
#|    basis = []
#|    for i in range(n):
#|        if i in pivots:
#|            continue
#|        word = [0]*n
#|        word[i] = 1
#|        for top,row in ordered:
#|            word[top] = -sum(v*word[j] for j,v in row.items() if j!=top)%p
#|        basis.append(word)
#|    return basis
#|
#|class CoverModel:
#|    def __init__(self, x, z, n):
#|        self.n = n
#|        parent = list(range(n+len(x)+len(z)))
#|        def root(i):
#|            while parent[i]!=i:
#|                parent[i] = parent[parent[i]]
#|                i = parent[i]
#|            return i
#|        self.chords = 0
#|        self.rows = []
#|        look = {}
#|        for i,row in enumerate(x+z):
#|            entries = []
#|            for q in row:
#|                a,b = root(i+n),root(q)
#|                j = -1
#|                if a==b:
#|                    j = self.chords
#|                    self.chords += 1
#|                else:
#|                    parent[a] = b
#|                entries.append((q,j))
#|                look[i,q] = j
#|            self.rows.append(entries)
#|        self.nx = len(x)
#|        assert len({root(i) for i in range(len(parent))})==1
#|        self.squares = []
#|        for i,a in enumerate(x):
#|            for j,b in enumerate(z):
#|                sites = sorted(set(a)&set(b))
#|                if sites:
#|                    assert len(sites)==2
#|                    u,v = sites
#|                    self.squares.append((look[i,u],look[j+len(x),u],look[i,v],look[j+len(x),v]))
#|
#|    def solutions(self, p, signs=None, anchor=None):
#|        equations = []
#|        for iu,zu,iv,zv in self.squares:
#|            sign_u = -1 if signs and zu>=0 and signs[zu] else 1
#|            sign_v = -1 if signs and zv>=0 and signs[zv] else 1
#|            terms = ((iu,sign_u),(zu,-sign_u),(iv,-sign_v),(zv,sign_v))
#|            equation = {}
#|            for j,c in terms:
#|                if j>=0:
#|                    equation[j] = equation.get(j,0)+c
#|            equations.append(equation)
#|        if anchor is not None:
#|            equations.append({anchor:1})
#|        return field_kernel(equations,self.chords,p)
#|
#|    def dimension(self, p, twists, signs=None):
#|        """Directly build ordinary binary rows, one row per check and sheet."""
#|        blocks = [[],[]]
#|        for i,row in enumerate(self.rows):
#|            for s in range(p):
#|                word = 0
#|                for q,j in row:
#|                    a = twists[j] if j>=0 else 0
#|                    source = -s if signs and j>=0 and signs[j] else s
#|                    word |= 1 << (p*q+(source+a)%p)
#|                blocks[i>=self.nx].append(word)
#|        return p*self.n-sum(len(binary_pivots(rows)) for rows in blocks)
#|
#|def projective_words(basis,p):
#|    if not basis:
#|        return
#|    columns = tuple(zip(*basis))
#|    for coefficients in product(range(p),repeat=len(basis)):
#|        if next((x for x in coefficients if x),0)!=1:
#|            continue
#|        yield [sum(x*y for x,y in zip(coefficients,col))%p for col in columns]
#|
#|def census(x,z,n):
#|    model = CoverModel(x,z,n)
#|    signs = model.solutions(2)
#|    rotations = model.solutions(3)
#|    hist2,cyclic,nonregular,residual = Counter(),Counter(),Counter(),Counter()
#|    for shift in projective_words(rotations,3):
#|        cyclic[model.dimension(3,shift)] += 1
#|    for sign in projective_words(signs,2):
#|        hist2[model.dimension(2,sign)] += 1
#|        anchor = sign.index(1)
#|        affine = model.solutions(3,sign,anchor)
#|        residual[len(affine)] += 1
#|        for shift in projective_words(affine,3):
#|            nonregular[model.dimension(3,shift,sign)] += 1
#|    def stringify(c):
#|        return {str(k):v for k,v in sorted(c.items())}
#|    return dict(chords=model.chords,squares=len(model.squares),sign_dim=len(signs),rotation_dim=len(rotations),
#|                double=stringify(hist2),cyclic_triple=stringify(cyclic),S3_triple=stringify(nonregular),
#|                S3_residual_dimension=stringify(residual))
#|
#|def run():
#|    args=argparse.ArgumentParser()
#|    args.add_argument('--census',action='store_true')
#|    full=args.parse_args().census
#|    instances=json.loads((ROOT/'seeds.json').read_text())
#|    expected=json.loads((ROOT/'expected.json').read_text())
#|    for name,seed in instances.items():
#|        n=seed['n']
#|        x,z=matrix_from_polynomials(seed['group'],seed['A'],seed['B'])
#|        assert (x,z)==(seed['X_checks'],seed['Z_checks'])
#|        assert max(map(len,x+z))==6
#|        assert all(sum(i in v for v in x)==sum(i in v for v in z)==3 for i in range(n))
#|        assert all((mask(a)&mask(b)).bit_count()%2==0 for a in x for b in z)
#|        rank_x,rank_z = [len(binary_pivots(map(mask,rows))) for rows in (x,z)]
#|        assert [rank_x,rank_z]==seed['ranks'] and n-rank_x-rank_z==seed['k']
#|        distance_certificate(x,z,n,seed['Z_logical'])
#|        distance_certificate(z,x,n,seed['X_logical'])
#|        assert all_small_stabilizers(x,n)==set(map(mask,x))
#|        assert all_small_stabilizers(z,n)==set(map(mask,z))
#|        assert set(map(mask,x)).isdisjoint(map(mask,z))
#|        print(f"{name}  [[{n},{seed['k']},6]], dX=dZ=6, ranks {rank_x}/{rank_z}",flush=True)
#|        if full:
#|            counts=census(x,z,n)
#|            assert counts==expected[name], (name,counts,expected[name])
#|            print(json.dumps(counts,sort_keys=True),flush=True)
#|
#|if __name__=='__main__':
#|    run()
#|
# END MEMBER
