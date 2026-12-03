"""Exact search for a closed window invariant of width w for the block-count game of G_4 (CEGIS: SAT + all-lengths checker).
Unknown: y[v] = "window v is in W" for every window v (blocks <= 3, or triples <= CAP if CAP < 9).
Constraints valid for EVERY closed down-closed W containing the fresh windows:
  monotone (bigger in W -> smaller in W), fresh in W, and for each line + Player 1 move found by the checker:
  some window of the line is not in W, or some legal fusion has all its windows in W.
SAT model -> candidate W -> closure_r.  CLOSED = Player 2 wins G_4 (proof candidate).  UNSAT = no such W of this width exists.
usage: satinv.py w CAP maxiters [ncex] ;  env SYM=1 only mirror-symmetric W;  env PHASE=0/1 solver default value;  env SAVE=prefix"""
import sys, os, json, time, subprocess, glob, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from winlib import *
w = int(sys.argv[1]); CAP = int(sys.argv[2]); maxit = int(sys.argv[3]); NC = int(sys.argv[4]) if len(sys.argv) > 4 else 500
SYM = os.environ.get("SYM", "0") == "1"; PHASE = os.environ.get("PHASE", "1"); SAVE = os.environ.get("SAVE", f"sat_w{w}_c{CAP}_s{int(SYM)}_p{PHASE}")
CAD = sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/*/bin/cadical")))[-1]
WL = 2 * w + 1; random.seed(1)
wins = [v for v in all_windows(w) if max(triples(v)) <= CAP]
REQ = {(1,) * WL} if "REQ" not in os.environ else set(map(tuple, json.load(open(os.environ["REQ"]))))   # windows that must be in W (test variants only)
REQ = {u for v in REQ for u in down_closure(v)}
def rep(v): return min(v, v[::-1]) if SYM else v
var = {}; clauses = []; nv = 0
for v in wins:
    r = rep(v)
    if r not in var: nv += 1; var[r] = nv
def Y(v):
    """variable, or True (sub-fresh), or None (never in W)."""
    if v in REQ or (SYM and v[::-1] in REQ): return True
    return var.get(rep(v))
for v in wins:
    a = Y(v)
    if a is True: continue
    for i, x in enumerate(v):
        if x:
            b = Y(v[:i] + (x - 1,) + v[i + 1:])
            if b is not True and b != a: clauses.append((-a, b))
for v, a in var.items():
    if v in REQ or (SYM and v[::-1] in REQ): clauses.append((a,))
clauses = list(set(clauses)); base = len(clauses); aux = {}; seen = set()
def leq(u, v): return all(a <= b for a, b in zip(u, v))
def add(full):
    global nv
    pre = [p for p, r in full]; post = [p - r for p, r in full]
    assert sum(r for p, r in full) == 4 and all(0 <= r <= p <= (3 if i % 2 == 0 else 1) for i, (p, r) in enumerate(full))
    cl = set()
    for v in windows_of(pre, w):
        a = Y(v)
        if a is None: return 0
        if a is not True: cl.add(-a)
    idx = [i for i, (p, r) in enumerate(full) if r > 0]; sat = False
    for i in range(idx[0], idx[-1] + 1):
        if i % 2 == 0: continue
        N = post[i - 1] + post[i] + post[i + 1]
        if N > 3: continue
        new = post[:i - 1] + [N] + post[i + 2:]; c = i - 1; ys = set(); bad = False
        for s in range(0, len(new) - WL + 1, 2):
            if s <= c <= s + WL - 1:
                a = Y(tuple(new[s:s + WL]))
                if a is None: bad = True; break
                if a is not True: ys.add(a)
        if bad: continue
        if not ys: return 0                       # always a good reply
        ys = frozenset(ys)
        if len(ys) == 1: cl.add(next(iter(ys))); continue
        if ys not in aux:
            nv += 1; aux[ys] = nv
            for a in ys: clauses.append((-nv, a))
        cl.add(aux[ys])
    cl = tuple(sorted(cl))
    if cl in seen: return 0
    seen.add(cl); clauses.append(cl); return 1
def solve():
    path = os.path.join(tempfile.gettempdir(), f"sat_{os.getpid()}.cnf")
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n"); f.write("\n".join(" ".join(map(str, c)) + " 0" for c in clauses) + "\n")
    out = subprocess.run([CAD, "-q", "--phase=" + PHASE, path], capture_output=True, text=True).stdout
    if "s UNSATISFIABLE" in out: return None
    if "s SATISFIABLE" not in out: raise RuntimeError(out[:300])
    return {int(t) for l in out.split("\n") if l.startswith("v") for t in l.split()[1:] if int(t) > 0}
t0 = time.time(); ts = tc = 0
for it in range(1, maxit + 1):
    t = time.time(); m = solve(); ts += time.time() - t
    if m is None:
        path = os.path.join(tempfile.gettempdir(), f"sat_{os.getpid()}.cnf"); cads = sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/*/bin/cadical")))
        print("second cadical build:", subprocess.run([cads[0], "-q", "--phase=0", "--seed=7", path], capture_output=True, text=True).stdout.strip(), flush=True)
        print(f"iter {it}: UNSAT with {len(seen)} counterexample clauses  t={time.time()-t0:.0f}s -> no closed W of width {w}, cap {CAP}, sym={SYM}", flush=True); break
    W = {v for v in wins if Y(v) is True or Y(v) in m}
    t = time.time(); r = check_multi(w, W, 150, 100000); tc += time.time() - t
    if r[0] == "CLOSED":
        print(f"iter {it}: CLOSED |W|={len(W)} states={r[1]} fresh in W: {(1,)*WL in W}", flush=True); json.dump(sorted(W), open(f"closed_{SAVE}.json", "w")); break
    if r[0] != "CEX": print("checker:", str(r[1])[:200]); break
    seqs = r[1]; seqs.sort(key=len); pick = seqs[:NC // 2] + random.sample(seqs, min(len(seqs), NC - NC // 2))
    n = sum(add(expand(s, w)) for s in pick)
    if n == 0: n = sum(add(expand(s, w)) for s in seqs)
    if n == 0: print("no new clause: bug"); break
    if it <= 5 or it % 10 == 0: print(f"iter {it}: |W|={len(W)} st={r[2]} cex={len(seqs)} +{n} clauses={len(seen)} t={time.time()-t0:.0f}s (sat {ts:.0f} chk {tc:.0f})", flush=True)
