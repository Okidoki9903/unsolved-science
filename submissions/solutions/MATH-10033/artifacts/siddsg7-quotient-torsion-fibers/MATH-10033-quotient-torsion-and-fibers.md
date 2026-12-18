# Perfect-cuboid quotient torsion and 1,562 additional excluded fibers

The two elliptic quotients used in Peschmann's perfect-cuboid exclusion have fixed rational torsion for every admissible parameter pair. One has ((\mathbb Z/2)^2\) and the other has (mathbb Z/8\). Rank zero on either quotient therefore excludes the whole fiber. A direct descent and a pass over neighboring 2-isogenous curves certified **1,562 parameter pairs absent from the published 1,072-fiber list**. An independent reconstruction of the curve and rank calculation replayed every one of the 1,562 certificates. [Perfect-cuboid fiber reduction](https://arxiv.org/abs/2604.28072) · [Pinned published list](https://github.com/renpe/euler-brick-obstructions/blob/358593717e23b3d867f9aea1e774831dca2deff7/paper3/data/proven_fibers.csv)

## Uniform torsion and rank

Write (u=m^2-n^2\), (v=2mn\), (w=m^2+n^2\), with (m>n>0\) coprime and of opposite parity. Thus (w^2=u^2+v^2\), (u\) is odd, and (4\mid v\). Write (E(A,B)\) for the elliptic curve (Y^2=X(X^2+AX+B)\). The following models come from Peschmann's quotients.

| Quotient | (A\) | (B\) | Uniform result |
| --- | --- | --- | --- |
| (E_3\) | (-2(v^2+w^2)\) | (u^4\) | Torsion ((\mathbb Z/2)^2\) |
| (E_{uV}\) | (-2(u^4-2v^4)\) | (u^8\) | Torsion (\mathbb Z/8\) |
| (E_{PQ}\) | (2(u^2-2v^2)\) | (u^4\) | Rank at least one |

To obtain the models, an even quartic (y^2=a x^4+b x^2+1\) is birational to (E(-2b,b^2-4a)\). On the chart where (x\ne0\), take (z=(y+1)/x^2\), (X=2z+b\), and (Y=2x(z^2-a)\). Rescaling and, for (E_{uV}\), inverting the quartic coordinate gives this form. For (E_{PQ}\), first substitute (s=(1+t)/(1-t)\) in (P(s)Q(s)\). The two transformed factors are proportional to (u^2+(v^2-u^2)t^2\) and (u^2+v^2t^2\). The archive checks these identities symbolically and checks 135 resulting minimal Weierstrass models against PARI's quartic conversion. [Original quotient formulas](https://arxiv.org/html/2604.28072v1#S3.SS2)

**Torsion on (E_3\).** Its roots are (0,(w-v)^2,(w+v)^2\). A rational half of a point of order two requires the corresponding root minus each other root to be a rational square, as follows by evaluating the doubling tangent identity at the other roots. The largest root is the only candidate, and the difference to the middle root is (4vw\). Since (v,w\) are coprime, a square (vw\) would make both individually square. Then (w^2-v^2=u^2\) would be a square difference of positive fourth powers, contradicting Fermat's right-triangle theorem. To exclude rational 3-torsion, quotient by ((0,0)\). The 2-isogenous model (Y^2=X(X+4v^2)(X+4w^2)\) has full rational 2-torsion and the point ((4vw,8vw(v+w))\) of order four. Mazur's classification rules out a point of order three on that curve. The isogeny has kernel of order two and is injective on rational 3-torsion, so Mazur's classification leaves (E_3\) with exactly its four 2-torsion points. [Fermat's right-triangle theorem](https://cs.uwaterloo.ca/~cbruni/CO480Resources/references/CO480MayAug2017/arithmetica.pdf#page=305) · [Mazur's classification](https://pmihes.centre-mersenne.org/articles/10.1007/BF02684339/)

**Torsion and lifts on (E_{uV}\).** Put (X=u^2(w+v)^2\) and (Y=2vwX\). Doubling gives (x(2P)=u^4\), and doubling again gives (4P=(0,0)\). The two nonzero 2-torsion roots would require (v^4-u^4\) to be a square, which is 15 modulo 16. Mazur's classification therefore gives exactly eight torsion points. In rank zero, the original quartic's eight rational points consist of the four above quotient coordinate (\pm2\), its two points at infinity, and the two points with ordinate zero at quotient coordinate (\pm2v/w\). The latter have absolute quotient coordinate below two and cannot equal (t+t^{-1}\) for rational (t\). The other six quotient points lift only to the eight known degenerate points of the genus-three fiber. This supplies the lift count directly for every rank-zero fiber. [Published lift criterion](https://arxiv.org/html/2604.28072v1#S4.SS5) · [Mazur's classification](https://pmihes.centre-mersenne.org/articles/10.1007/BF02684339/)

**Positive rank on (E_{PQ}\).** The point (((w+v)^2,2u(w+v)^2)\) has double with abscissa (v^2w^2/u^2\). This is nonintegral because (u>1\) and (u,v,w\) are pairwise coprime. The Nagell–Lutz integrality theorem for the integral cubic therefore makes the point nontorsion. This third quotient can never provide a rank-zero exclusion. [Nagell–Lutz for integral cubics](https://kconrad.math.uconn.edu/ross2007/4squarearithprog.pdf#page=7)

## Exact descent census

| Larger parameter (m\) | Admissible pairs | Direct certificates | Additional certificates by 2-isogeny | Total certified here | Absent from the published list |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2–100 | 2,040 | 629 | 528 | 1,157 | 172 |
| 101–150 | 2,542 | 715 | 675 | 1,390 | 1,390 |
| **Total** | **4,582** | **1,344** | **1,203** | **2,547** | **1,562** |

The base pass accepts only an exact rank upper bound of zero from PARI's 2-descent. For ambiguous cases with lower bound zero, the follow-up tries the rational kernels of order two on each quotient. Mordell–Weil rank is invariant under isogeny. For a kernel generated by ((r,0)\), shift (X\) by (r\) to place the kernel at ((0,0)\), then take (E(A',B')\mapsto E(-2A',A'^2-4B')\). The verifier independently rebuilds the successful curves with `ellfromeqn` or native `ellisogeny`, compares their minimal models, and recomputes the rank bounds for all 1,562 additional fibers. The two passes produce 985 certificates on published pairs. The earlier paper's other certificates used methods outside this scan. [PARI/GP documentation](https://pari.math.u-bordeaux.fr/doc.html)

These are exclusions for specified parameter pairs, with no bound on the rank or rational points of the remaining fibers. They give no unrestricted resolution of the perfect-cuboid problem.

## Reproduction

Use PARI/GP 2.17.4 and Python 3.12. The symbolic checker uses `sympy==1.14.0`. The bundle includes both rank passes, the independently replayed certificate table. The following commands rerun the primary and verification steps from the extracted archive.

```sh
python torsion_identity.py
python fiber_scan.py /path/to/gp 2 100 --timeout 4 > scan-2-100.jsonl
python fiber_scan.py /path/to/gp 101 150 --timeout 4 > scan-101-150.jsonl
python isogeny_pass.py /path/to/gp scan-2-100.jsonl > isogenies-2-100.jsonl
python isogeny_pass.py /path/to/gp scan-101-150.jsonl > isogenies-101-150.jsonl
python check_models.py /path/to/gp scan-101-150.jsonl > model-replay.json
python replay_certificates.py /path/to/gp . > certificate-replay.csv
cmp new-certificates.csv certificate-replay.csv
```

The public archive is replayed with [published-fibers.csv](https://raw.githubusercontent.com/renpe/euler-brick-obstructions/358593717e23b3d867f9aea1e774831dca2deff7/paper3/data/proven_fibers.csv) in the extraction directory.
