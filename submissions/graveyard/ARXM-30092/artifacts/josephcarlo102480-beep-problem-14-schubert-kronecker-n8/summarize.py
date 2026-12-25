"""Summarise kron result files: rows, violations, equality cases, dominance of equality cases,
and the smallest ratio Upsilon_{w(x)1_k} / Upsilon_w^(k^2) over non-dominant w."""
import sys, glob, re, hashlib
from fractions import Fraction
def dominant(w):  # 132-avoiding
    n=len(w)
    return not any(w[i]<w[k]<w[j] for i in range(n) for j in range(i+1,n) for k in range(j+1,n))
def parse(ws): return [int(x) for x in ws.strip(',').split(',')] if ',' in ws else [int(c) for c in ws]
print("| k | n | w checked (up to inverse) | violations | equality cases | all equality cases dominant | min ratio over non-dominant w | attained at | sha256 (first 16) |")
print("|---|---|---|---|---|---|---|---|---|")
for f in sorted([g for g in glob.glob('k*_n*.txt') if g not in sys.argv[1:]], key=lambda s: tuple(map(int, re.findall(r'\d+', s)))):
    k, n = map(int, re.findall(r'\d+', f))
    rows=[l.split() for l in open(f) if len(l.split())>=4]
    viol=sum(1 for r in rows if 'VIOLATION' in r)
    eq=[r for r in rows if r[2]==r[3]]
    alldom=all(dominant(parse(r[0])) for r in eq)
    nd=[(Fraction(int(r[2]),int(r[3])),r[0]) for r in rows if r[1]!='1']
    m=min(nd) if nd else None
    h=hashlib.sha256(open(f,'rb').read()).hexdigest()[:16]
    print(f"| {k} | {n} | {len(rows)} | {viol} | {len(eq)} | {alldom} | {('%s = %.4f' % (m[0], float(m[0]))) if m else '-'} | {m[1] if m else '-'} | {h} |")
