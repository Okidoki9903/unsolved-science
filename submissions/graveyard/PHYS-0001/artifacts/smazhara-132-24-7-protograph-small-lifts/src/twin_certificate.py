#!/usr/bin/env python3
"""Twin-pair obstruction for Z2 lifts of the [[132,24,7]] protograph. Pure Python, no dependencies.

Reads proto.txt (10 rows: 5 X checks then 5 Z checks, each a list of 6 qubit orbits) and checks:

 (A) twin pairs: pairs of qubit orbits with the same check neighbourhood in one sector;
 (B) base lemma: for every twin pair (a,b), e_a + e_b is NOT in the row space of the base matrix
     of the opposite sector (so a weight-2 kernel word above a twin pair is never a stabiliser,
     in any lift; see README, "Twin lemma");
 (C) Z2 voltages: unknown v_e in GF(2) for each of the 60 protograph edges. Commutation of X check i
     and Z check j is the linear equation  sum over common orbits q of (v_{X i,q} + v_{Z j,q}) = 0.
     A degree-2 twin pair (a,b) with checks i, i' is "separated" iff
         t = v_{i,a} + v_{i,b} + v_{i',a} + v_{i',b} = 1.
     The script shows that the system {commutation, t = 1 for all degree-2 twins} is inconsistent
     and prints a certificate: a set T of twin pairs of odd size and a set C of commutation
     equations such that  sum_{T} t  =  sum_{C} (left-hand sides)  as linear forms.
     Then sum_{T} t = 0 on every commuting assignment, so not all t in T can be 1;
 (D) counts: dimension of the solution space, gauge dimension, number of gauge classes.
"""
import sys, itertools

path = sys.argv[1] if len(sys.argv) > 1 else "proto.txt"
nums = list(map(int, open(path).read().split()))
assert len(nums) == 60
rows = [nums[6 * r:6 * r + 6] for r in range(10)]
PX, PZ = rows[:5], rows[5:]
sec = [PX, PZ]
edge = {}  # (sector, check, orbit) -> variable index
for s in range(2):
    for i in range(5):
        for q in sec[s][i]:
            edge[(s, i, q)] = len(edge)
assert len(edge) == 60


def rank_basis(vs):
    b = {}
    for v in vs:
        while v:
            l = v.bit_length() - 1
            if l in b:
                v ^= b[l]
            else:
                b[l] = v
                break
    return b


def in_span(b, v):
    while v:
        l = v.bit_length() - 1
        if l not in b:
            return False
        v ^= b[l]
    return True


# (A) twins
twins = []
for s in range(2):
    nb = {q: frozenset(i for i in range(5) if q in sec[s][i]) for q in range(12)}
    for a, b in itertools.combinations(range(12), 2):
        if nb[a] == nb[b]:
            twins.append((s, a, b, sorted(nb[a])))
print("twin pairs (sector, orbit a, orbit b, shared checks):")
for s, a, b, cs in twins:
    print("  %s-side  (%d,%d)  degree %d  checks %s" % ("XZ"[s], a, b, len(cs), cs))
deg2 = [t for t in twins if len(t[3]) == 2]
print("degree-2 twin pairs:", len(deg2), " degree-3 twin pairs:", len(twins) - len(deg2))

# (B) base lemma
base = [[sum(1 << q for q in r) for r in sec[s]] for s in range(2)]
print("base code: n = 12, rank H_X = %d, rank H_Z = %d, k = %d" % (
    len(rank_basis(base[0])), len(rank_basis(base[1])), 12 - len(rank_basis(base[0])) - len(rank_basis(base[1]))))
ok = True
for s, a, b, cs in twins:
    v = (1 << a) | (1 << b)
    assert all(bin(v & r).count("1") % 2 == 0 for r in base[s])  # in the kernel of its own sector
    inside = in_span(rank_basis(base[1 - s]), v)
    ok &= not inside
    print("  e_%d + e_%d in row space of base H_%s: %s" % (a, b, "ZX"[s], inside))
print("base lemma holds for every twin pair:", ok)
assert ok

# (C) Z2 system
cons = []
for i in range(5):
    for j in range(5):
        common = sorted(set(PX[i]) & set(PZ[j]))
        assert len(common) % 2 == 0
        if common:
            f = 0
            for q in common:
                f ^= (1 << edge[(0, i, q)]) ^ (1 << edge[(1, j, q)])
            cons.append(((i, j), f))
tw_forms = []
for s, a, b, cs in deg2:
    f = 0
    for i in cs:
        f ^= (1 << edge[(s, i, a)]) ^ (1 << edge[(s, i, b)])
    tw_forms.append(f)
rk = len(rank_basis([f for _, f in cons]))
print("commutation equations:", len(cons), "rank", rk, "solution dimension", 60 - rk)

# Gaussian elimination with combination tracking: find odd T with sum_T t in span(cons)
nc, nt = len(cons), len(tw_forms)
basis = {}  # leading bit -> (form, tag) ; tag bits: 0..nc-1 commutation eqs


def reduce(form, tag):
    while form:
        l = form.bit_length() - 1
        if l not in basis:
            return form, tag
        bf, bt = basis[l]
        form ^= bf
        tag ^= bt
    return 0, tag


for k, (_, f) in enumerate(cons):
    form, tag = reduce(f, 1 << k)
    if form:
        basis[form.bit_length() - 1] = (form, tag)
found = None
for mask in range(1, 1 << nt):
    if bin(mask).count("1") % 2 == 0:
        continue
    f = 0
    for k in range(nt):
        if mask >> k & 1:
            f ^= tw_forms[k]
    form, tag = reduce(f, 0)
    if form == 0:
        if found is None or bin(mask).count("1") < bin(found[0]).count("1"):
            found = (mask, tag)
if found is None:
    print("NO certificate: some commuting Z2 assignment separates all degree-2 twins")
    sys.exit(1)
mask, tag = found
T = [deg2[k] for k in range(nt) if mask >> k & 1]
C = [cons[k][0] for k in range(nc) if tag >> k & 1]
# re-check the identity from scratch
lhs = 0
for k in range(nt):
    if mask >> k & 1:
        lhs ^= tw_forms[k]
rhs = 0
for k in range(nc):
    if tag >> k & 1:
        rhs ^= cons[k][1]
assert lhs == rhs and len(T) % 2 == 1
print("CERTIFICATE (smallest odd T found):")
print("  T = twin pairs", [("XZ"[s], a, b) for s, a, b, _ in T], " |T| =", len(T))
print("  C = commutation equations (X check i, Z check j):", C)
print("  identity  sum_T t = sum_C (commutation forms)  re-checked: True")
print("  => on every commuting Z2 assignment sum_T t = 0, and |T| is odd, so some pair in T has t = 0.")

# (D) gauge count: vertices = 5 X checks, 5 Z checks, 12 orbits; gauge moves flip all edges at a vertex
gauge = []
for s in range(2):
    for i in range(5):
        gauge.append(sum(1 << e for (ss, ii, q), e in edge.items() if (ss, ii) == (s, i)))
for q in range(12):
    gauge.append(sum(1 << e for (ss, ii, qq), e in edge.items() if qq == q))
gd = len(rank_basis(gauge))
print("gauge dimension", gd, " gauge classes of commuting Z2 assignments: 2^%d = %d" % (60 - rk - gd, 1 << (60 - rk - gd)))
