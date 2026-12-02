"""Source-checked molecular tree sampling and iterative, label-aware Newick traversal."""

from collections import Counter
import csv
from hashlib import sha256
import re
from zipfile import ZipFile

from shapes import IDS, MAX_SIZE, SHAPE

ARCHIVES = {
    "bird_hackett": "bird-hackett.zip",
    "bird_ericson": "bird-ericson.zip",
    "mammal_fbd": "mammal-fbd.zip",
    "mammal_nd": "mammal-nd.zip",
    "plant_mb": "plant-v0.1.zip",
    "plant_otb": "plant-v0.1.zip",
}

TOKEN = re.compile(r"\[[^\]]*\]|'(?:[^']|'')*'|[(),;]|[^(),;\[\]']+")


def newicks(folder, panel):
    """Select reproducible archive member indices and return one complete tree at a time."""
    with ZipFile(folder / ARCHIVES[panel]) as z:
        if panel.startswith("bird"):
            names = [n for n in z.namelist() if n.lower().endswith(".tre")]
            if len(names) != 1:
                raise ValueError("Unexpected combined tree archive")
            sample = set(range(5, 1001, 10))
            total = 0
            with z.open(names[0]) as stream:
                for line in stream:
                    if not line.strip():
                        continue
                    total += 1
                    if total in sample:
                        yield total, line.decode()
            if total != 1000:
                raise ValueError(f"Unexpected bird block size {total}")
        elif panel.startswith("mammal"):
            num = {
                int(m[1]): s
                for s in z.namelist()
                if (m := re.search(r"_tree(\d+)\.tre$", s))
            }
            if set(num) != set(range(10000)):
                raise ValueError("Mammal tree index incomplete")
            for i in range(50, 10000, 100):
                yield i, z.read(num[i]).decode()
        else:
            name = "GBMB" if panel == "plant_mb" else "GBOTB"
            yield 1, z.read("v0.1/" + name + ".tre").decode()


def sampled_mammals(folder):
    with (folder / "mammal-taxonomy.csv").open(encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    sampled = {
        r["Species_Name"].replace(" ", "_") for r in rows if r["samp"] == "sampled"
    }
    if len(sampled) != 4098:
        raise ValueError("Unexpected molecular roster")
    return sampled


def count_tree(text, allowed=None):
    stack = []
    root = None
    want = True
    terminated = False
    names = set()
    kept = set()
    margins = Counter()
    possible_extra = Counter()
    degree = Counter()
    unresolved = Counter()
    counts = Counter()
    removed = Counter()

    def attach(node):
        nonlocal root
        if stack:
            stack[-1].append(node)
        elif root is None:
            root = node
        else:
            raise ValueError("Two roots")

    for match in TOKEN.finditer(text):
        tok = match[0].strip()
        if not tok or tok.startswith("["):
            continue
        if terminated:
            raise ValueError("Unexpected content after tree terminator")
        if tok == "(":
            if not want:
                raise ValueError("Missing child separator")
            stack.append([])
        elif tok == ",":
            if want or not stack:
                raise ValueError("Empty child")
            want = True
        elif tok == ")":
            if want or not stack:
                raise ValueError("Empty or unmatched node")
            children = [a for a in stack.pop() if a is not None]
            if len(children) < 2:
                attach(children[0] if children else None)
            else:
                size = sum(a[0] for a in children)
                arity = len(children)
                degree[arity] += 1
                sid = 0
                if arity == 2 and size <= MAX_SIZE and all(a[1] for a in children):
                    sid = SHAPE[tuple(sorted((children[0][1], children[1][1])))]
                    counts[sid] += 1
                if size <= MAX_SIZE:
                    margins[size] += 1
                    if not sid:
                        unresolved[size] += 1
                if arity > 2:
                    for m in range(2, min(MAX_SIZE, size - 1) + 1):
                        possible_extra[m] += min(
                            arity - 2, sum(a[0] for a in children if a[0] < m) // m
                        )
                attach((size, sid))
            want = False
        elif tok == ";":
            if stack or root is None or want:
                raise ValueError("Incomplete tree")
            terminated = True
        elif want:
            label = (
                tok[1:-1].replace("''", "'")
                if tok.startswith("'")
                else tok.split(":", 1)[0].strip()
            )
            if not label or label in names:
                raise ValueError("Empty or duplicate leaf label " + label)
            names.add(label)
            if allowed is None or label in allowed:
                kept.add(label)
                attach((1, 1))
            else:
                removed[
                    "fossil_prefix"
                    if label.startswith("X_")
                    else "other_outside_roster"
                ] += 1
                attach(None)
            want = False
    if not terminated or root[0] != len(kept):
        raise ValueError("Annotated tip count mismatch")
    if allowed is not None and kept != allowed:
        raise ValueError("Sampled mammal cohort mismatch")
    return {
        "tips": len(kept),
        "raw_tips": len(names),
        "name_hash": sha256("\n".join(sorted(kept)).encode()).hexdigest(),
        "degrees": dict(sorted(degree.items())),
        "excluded": dict(removed),
        "counts": [counts[k] for k in IDS],
        "extra_bounds": {
            m: unresolved[m] + possible_extra[m] for m in range(2, MAX_SIZE + 1)
        },
    }
