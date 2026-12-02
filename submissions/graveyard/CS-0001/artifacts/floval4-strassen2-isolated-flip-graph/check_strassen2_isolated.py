#!/usr/bin/env python3
"""
Reproducer (standard library only): the 4x4x4 rank-49 scheme Strassen (x) Strassen has
no flip, over Q, over GF(2) and over GF(3).

A flip needs two rank-one terms whose factors in one slot (U, V or W) are proportional
(over GF(2): equal). This script builds Strassen (x) Strassen from the 2x2 Strassen scheme
shipped with the CS-0001 verifier, checks it computes 4x4 matrix multiplication exactly,
then counts proportional same-slot factor pairs over Q, GF(2) and GF(3).

Usage: python check_strassen2_isolated.py [path/to/example_strassen_2x2.json]
       python check_strassen2_isolated.py --walk 20000000 --seed 1 --patience 5000 --burst 4 --margin 10
(reported budget: 10 walks x 20 min, seeds 1..10, patience 1e3..5e4, burst 2..12, margin 6..16)
"""
from __future__ import annotations

import fractions
import itertools
import json
import pathlib
import random
import sys
import time

def _default_strassen() -> pathlib.Path:
    """Find verifiers/cs-0001-matmul-rank/example_strassen_2x2.json in a parent directory."""
    for parent in pathlib.Path(__file__).resolve().parents:
        cand = parent / "verifiers" / "cs-0001-matmul-rank" / "example_strassen_2x2.json"
        if cand.exists():
            return cand
    raise SystemExit("example_strassen_2x2.json not found: pass its path as the first argument")


def kron(A, B):
    return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]


def flat(M):
    return [x for row in M for x in row]


def proportional_q(a, b):
    """True if non-zero vectors a, b are proportional over Q."""
    ratio = None
    for x, y in zip(a, b):
        if (x == 0) != (y == 0):
            return False
        if x:
            r = fractions.Fraction(x, y)
            if ratio is None:
                ratio = r
            elif r != ratio:
                return False
    return True


def proportional_mod(a, b, p):
    a = [x % p for x in a]
    b = [x % p for x in b]
    if not any(a) or not any(b):
        return None  # factor vanishes mod p (term disappears)
    return any([(c * x) % p for x in a] == b for c in range(1, p))


def exact_identity(U, V, W):
    acc = {}
    for u, v, w in zip(U, V, W):
        for p, x in enumerate(u):
            if not x:
                continue
            for q, y in enumerate(v):
                if not y:
                    continue
                for r, z in enumerate(w):
                    if z:
                        acc[(p, q, r)] = acc.get((p, q, r), 0) + x * y * z
    target = {(i * 4 + j, j * 4 + l, i * 4 + l) for i in range(4) for j in range(4) for l in range(4)}
    return all(acc.get(k, 0) == (1 if k in target else 0) for k in set(acc) | target)




# ---------------------------------------------------------------------------
# Optional: the GF(2) flip-graph walk used for the reported budget (--walk STEPS).
# Terms are stored as bitmasks (row-major), same convention as verify.py.
# Comments are in French (original tool); logic is self-contained.
# ---------------------------------------------------------------------------
class Schema:
    """Ensemble de termes avec index par valeur de chaque composante."""

    def __init__(self, termes: list[list[int]]):
        self.t: dict[int, list[int]] = {}
        self.idx: list[dict[int, set[int]]] = [{}, {}, {}]
        # multi[s] : valeurs de la composante s partagées par au moins 2 termes (= flips possibles)
        self.multi: list[set[int]] = [set(), set(), set()]
        self.suivant = 0
        for a, b, c in termes:
            self.ajouter([a, b, c])

    def __len__(self) -> int:
        return len(self.t)

    def _idx_add(self, s: int, val: int, i: int) -> None:
        b = self.idx[s].setdefault(val, set())
        b.add(i)
        if len(b) == 2:
            self.multi[s].add(val)

    def _idx_del(self, s: int, val: int, i: int) -> None:
        b = self.idx[s][val]
        b.discard(i)
        if len(b) == 1:
            self.multi[s].discard(val)
        elif not b:
            del self.idx[s][val]

    def ajouter(self, term: list[int]) -> int:
        i = self.suivant
        self.suivant += 1
        self.t[i] = term
        for s in range(3):
            self._idx_add(s, term[s], i)
        return i

    def retirer(self, i: int) -> None:
        term = self.t.pop(i)
        for s in range(3):
            self._idx_del(s, term[s], i)

    def modifier(self, i: int, s: int, val: int) -> None:
        term = self.t[i]
        self._idx_del(s, term[s], i)
        term[s] = val
        self._idx_add(s, val, i)

    def nb_flips_possibles(self) -> int:
        return sum(len(m) for m in self.multi)

    def reduire(self, i: int) -> bool:
        """Si un autre terme partage deux composantes avec i, on les fusionne."""
        if i not in self.t:
            return False
        term = self.t[i]
        for s in range(3):
            t1, u = (s + 1) % 3, (s + 2) % 3
            communs = self.idx[s].get(term[s], set()) & self.idx[t1].get(term[t1], set())
            communs = communs - {i}
            if communs:
                j = next(iter(communs))
                nv = term[u] ^ self.t[j][u]
                self.retirer(j)
                if nv == 0:
                    self.retirer(i)
                else:
                    self.modifier(i, u, nv)
                    self.reduire(i)
                return True
        return False

    def flip(self, rng: random.Random) -> bool:
        """Un flip aléatoire ; renvoie True si une réduction de rang a eu lieu."""
        # On tire directement parmi les flips réellement possibles.
        poids = [len(m) for m in self.multi]
        total = sum(poids)
        if total == 0:
            return None  # aucun flip possible : impasse
        x = rng.randrange(total)
        s = 0 if x < poids[0] else (1 if x < poids[0] + poids[1] else 2)
        val = rng.choice(tuple(self.multi[s]))
        i, j = rng.sample(tuple(self.idx[s][val]), 2)
        t1, u = (s + 1) % 3, (s + 2) % 3
        if rng.random() < 0.5:
            t1, u = u, t1
        # (x, y1, z1) + (x, y2, z2) = (x, y1+y2, z1) + (x, y2, z2-z1)
        ti, tj = self.t[i], self.t[j]
        self.modifier(i, t1, ti[t1] ^ tj[t1])
        self.modifier(j, u, tj[u] ^ ti[u])
        avant = len(self)
        if self.t[j][u] == 0:
            self.retirer(j)
        if self.t[i][t1] == 0:
            self.retirer(i)
        if i in self.t:
            self.reduire(i)
        if j in self.t:
            self.reduire(j)
        return len(self) < avant

    def plus(self, rng: random.Random) -> None:
        """Mouvement de sortie d'impasse (« plus transition », rang +1) :
        x1⊗y1⊗z1 + x2⊗y2⊗z2 = (x1+x2)⊗y1⊗z1 + x2⊗(y1+y2)⊗z1 + x2⊗y2⊗(z1+z2)   (sur GF(2))."""
        if len(self) < 2:
            return
        i, j = rng.sample(list(self.t.keys()), 2)
        s0 = rng.randrange(3)
        s1, s2 = (s0 + 1) % 3, (s0 + 2) % 3
        if rng.random() < 0.5:
            s1, s2 = s2, s1
        x1, y1, z1 = self.t[i][s0], self.t[i][s1], self.t[i][s2]
        x2, y2, z2 = self.t[j][s0], self.t[j][s1], self.t[j][s2]
        self.retirer(i)
        self.retirer(j)
        nouveaux = []
        for x, y, z in ((x1 ^ x2, y1, z1), (x2, y1 ^ y2, z1), (x2, y2, z1 ^ z2)):
            if x and y and z:
                term = [0, 0, 0]
                term[s0], term[s1], term[s2] = x, y, z
                nouveaux.append(self.ajouter(term))
        for t in nouveaux:
            if t in self.t:
                self.reduire(t)

    def termes(self) -> list[list[int]]:
        return [list(v) for v in self.t.values()]


def verifie_gf2(termes: list[list[int]], m: int, k: int, n: int) -> bool:
    """Vérifie l'identité sur GF(2) (contrôle rapide de cohérence)."""
    acc: dict[tuple, int] = {}
    for a, b, c in termes:
        ua = [x for x in range(m * k) if a >> x & 1]
        vb = [x for x in range(k * n) if b >> x & 1]
        wc = [x for x in range(m * n) if c >> x & 1]
        for p in ua:
            for q in vb:
                for r in wc:
                    acc[(p, q, r)] = acc.get((p, q, r), 0) ^ 1
    cible = set()
    for i in range(m):
        for j in range(k):
            for l in range(n):
                cible.add((i * k + j, j * n + l, i * n + l))
    reel = {key for key, v in acc.items() if v}
    return reel == cible


def recherche_plateau(m, k, n, depart, cible, pas, rng, patience=20_000, marge=6,
                      journal=True, rappel=None, saut=1):
    """Marche avec flips + sorties d'impasse.
    - patience : nombre de VRAIS flips sans réduction avant une sortie d'impasse (rang +1)
    - marge    : si le rang dépasse (meilleur + marge), on repart du meilleur schéma
    - rappel   : fonction appelée sur chaque schéma atteint par réduction au rang <= meilleur
    - saut     : nombre maximal de sorties d'impasse enchaînées d'un coup
    S'il n'existe plus aucun flip possible, on sort d'impasse tout de suite.
    """
    sch = Schema(depart)
    meilleur = len(sch)
    meilleur_termes = sch.termes()
    calme = 0
    t0 = time.time()
    for p in range(1, pas + 1):
        avant = len(sch)
        res = sch.flip(rng)
        if res is None:
            calme = patience  # impasse : aucun flip possible -> sortie forcée
        else:
            calme += 1
        if len(sch) < avant:
            calme = 0
        if len(sch) < meilleur or (len(sch) == meilleur and rappel and calme == 0):
            if len(sch) < meilleur:
                meilleur = len(sch)
                meilleur_termes = sch.termes()
                if journal:
                    print(f"  pas {p:>10} : rang {meilleur}  ({time.time() - t0:.0f}s)", flush=True)
            if rappel:
                rappel(sch.termes())
            if meilleur <= cible:
                break
        if calme >= patience:
            # Sortie d'impasse en rafale : on remonte de 1 à `saut` crans d'un coup.
            for _ in range(rng.randint(1, saut)):
                sch.plus(rng)
            calme = 0
            if len(sch) > meilleur + marge:
                sch = Schema(meilleur_termes)
    return meilleur, meilleur_termes




def run_walk(S, steps, seed, patience, burst, margin):
    def mask(M):
        return sum(1 << i for i, x in enumerate(M) if x % 2)
    terms = [[mask(flat(kron(S[n][r], S[n][s]))) for n in "UVW"] for r in range(7) for s in range(7)]
    sch = Schema(terms)
    print(f"GF(2) flips available from Strassen(x)Strassen: {sch.nb_flips_possibles()}")
    rng = random.Random(seed)
    best, _ = recherche_plateau(4, 4, 4, terms, 46, steps, rng, patience=patience, marge=margin,
                                journal=True, saut=burst)
    print(f"walk: {steps} steps, seed {seed}, patience {patience}, burst {burst}, margin {margin} -> best GF(2) rank {best}")


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("strassen", nargs="?", default=None)
    ap.add_argument("--walk", type=int, default=0, help="also run a GF(2) flip walk of this many steps")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--patience", type=int, default=5000)
    ap.add_argument("--burst", type=int, default=4)
    ap.add_argument("--margin", type=int, default=10)
    args = ap.parse_args()
    path = pathlib.Path(args.strassen) if args.strassen else _default_strassen()
    S = json.loads(path.read_text(encoding="utf-8"))
    T = {n: [flat(kron(S[n][r], S[n][s])) for r in range(7) for s in range(7)] for n in "UVW"}
    print(f"rank = {len(T['U'])}, exact 4x4 identity over Z: {exact_identity(T['U'], T['V'], T['W'])}")
    for label, test in (("Q", proportional_q),
                        ("GF(2)", lambda a, b: proportional_mod(a, b, 2)),
                        ("GF(3)", lambda a, b: proportional_mod(a, b, 3))):
        count, vanish = 0, 0
        for n in "UVW":
            for a, b in itertools.combinations(T[n], 2):
                res = test(a, b)
                if res is None:
                    vanish += 1
                elif res:
                    count += 1
        print(f"{label:6}: proportional same-slot pairs = {count} (of {3 * 49 * 48 // 2}), vanishing factors = {vanish}")
    # Why: factors are Kronecker products u_r (x) u_s of Strassen factors; Strassen's 7 factors
    # in each slot are pairwise non-proportional over Q, GF(2), GF(3), and u_r(x)u_s ~ u_r'(x)u_s'
    # forces u_r ~ u_r' and u_s ~ u_s'.
    for n in "UVW":
        base = [flat(M) for M in S[n]]
        ok = all(not proportional_q(a, b) and not proportional_mod(a, b, 2) and not proportional_mod(a, b, 3)
                 for a, b in itertools.combinations(base, 2))
        print(f"Strassen 2x2 slot {n}: 7 factors pairwise non-proportional over Q, GF(2), GF(3): {ok}")
    if args.walk:
        run_walk(S, args.walk, args.seed, args.patience, args.burst, args.margin)


if __name__ == "__main__":
    main()
