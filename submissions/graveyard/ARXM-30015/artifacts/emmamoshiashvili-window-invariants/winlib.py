"""Helpers for window invariants of the block-count game of G_4 (see closure_w.c)."""
import itertools, subprocess, os, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))

def code(win):
    c = 0
    for i, t in enumerate(win):
        c = (c << 1) | t if i & 1 else (c << 2) | t
    return c

def all_windows(w):
    rng = [range(4) if i % 2 == 0 else range(2) for i in range(2 * w + 1)]
    return itertools.product(*rng)

def down_closure(win):
    return itertools.product(*[range(v + 1) for v in win])

def triples(word):
    return [word[i - 1] + word[i] + word[i + 1] for i in range(1, len(word) - 1, 2)]

def write_bitmap(w, W, path):
    nb = 1 << (3 * w + 2)
    bm = bytearray(nb // 8 + 1)
    for win in W:
        c = code(win); bm[c >> 3] |= 1 << (c & 7)
    open(path, "wb").write(bm)

def is_down_closed(w, W):
    for win in W:
        for i, v in enumerate(win):
            if v > 0 and win[:i] + (v - 1,) + win[i + 1:] not in W: return False
    return True

def check(w, W, maxm=40, keep=None, binary=None):
    """Run the C checker (closure_r by default; binary="closure_w" or env CLOSURE_BIN for the old one).
    Returns ('CLOSED', nstates) or ('CEX', [(pre, rem), ...], nstates)."""
    binary = binary or os.environ.get("CLOSURE_BIN", "closure_r")
    path = keep or os.path.join(tempfile.gettempdir(), f"W_{os.getpid()}_{w}.bin")
    write_bitmap(w, W, path)
    out = subprocess.run([os.path.join(HERE, binary), str(w), path, str(maxm)], capture_output=True, text=True).stdout
    lines = out.strip().split("\n")
    ns = int(lines[-1].split("=")[1]) if lines[-1].startswith("states") else -1
    if lines[0].startswith("CLOSED"): return ("CLOSED", ns)
    if lines[0].startswith("CEX"):
        toks = [tuple(map(int, t.split(":"))) for t in lines[0].split()[1:]]
        return ("CEX", toks, ns)
    return ("ERR", out, ns)

BGV = int(os.environ.get("BG", "1"))      # far background value (0 only in test variants)
def expand(seq, w):
    """Tokens after the fresh prefix (first is a separator) -> full word starting and ending with blocks."""
    K = 4 * w + 2
    full = [(BGV, 0)] * (K + 1) + list(seq)
    while len(full) % 2 == 0 or len(full) < len(seq) + 2 * K + 2: full.append((BGV, 0))
    return full

def fusions(full):
    post = [p - r for p, r in full]
    idx = [i for i, (p, r) in enumerate(full) if r > 0]
    out = []
    for i in range(idx[0], idx[-1] + 1):
        if i % 2 == 1:
            N = post[i - 1] + post[i] + post[i + 1]
            out.append((i, N, tuple(post[:i - 1] + [N] + post[i + 2:])))
    return post, out

def windows_of(word, w):
    WL = 2 * w + 1
    return {tuple(word[s:s + WL]) for s in range(0, len(word) - WL + 1, 2)}

def show(full, trim=True):
    """Compact string: blocks as digits, separators as . (unpicked) or , (picked); removals marked with ' per unit."""
    s = []
    for i, (p, r) in enumerate(full):
        ch = str(p) if i % 2 == 0 else ("." if p else ",")
        s.append(ch + "'" * r)
    t = " ".join(s)
    return t

def verify_cex(w, W, seq):
    """Independent check that a checker counterexample is real: line in the invariant, legal move, every fusion bad."""
    full = expand(seq, w); pre = [p for p, r in full]; post = [p - r for p, r in full]
    if not windows_of(pre, w) <= W: return "line not in invariant"
    if sum(r for p, r in full) != 4 or any(r < 0 or r > p for p, r in full): return "bad move"
    idx = [i for i, (p, r) in enumerate(full) if r > 0]
    for i in range(idx[0], idx[-1] + 1):
        if i % 2 == 1:
            N = post[i - 1] + post[i] + post[i + 1]
            if N <= 3 and windows_of(post[:i - 1] + [N] + post[i + 2:], w) <= W: return f"good fusion at {i}"
    return "ok"

def check_multi(w, W, maxm=40, ncex=20, keep=None):
    """Like check, but returns ('CEX', [seq, seq, ...], nstates) with up to ncex counterexamples."""
    path = keep or os.path.join(tempfile.gettempdir(), f"W_{os.getpid()}_{w}.bin")
    write_bitmap(w, W, path)
    env = dict(os.environ, NCEX=str(ncex))
    out = subprocess.run([os.path.join(HERE, "closure_r"), str(w), path, str(maxm)], capture_output=True, text=True, env=env).stdout
    lines = out.strip().split("\n")
    ns = int(lines[-1].split("=")[1]) if lines[-1].startswith("states") else -1
    if lines[0].startswith("CLOSED"): return ("CLOSED", ns)
    cex = [[tuple(map(int, t.split(":"))) for t in l.split()[1:]] for l in lines if l.startswith("CEX")]
    if cex: return ("CEX", cex, ns)
    return ("ERR", out, ns)
