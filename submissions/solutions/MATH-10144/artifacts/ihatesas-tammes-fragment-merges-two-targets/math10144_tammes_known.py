#!/usr/bin/env python3
"""MATH-10144: what the entry should state, computed.

Tammes: d(N) = max over N-point subsets of the unit sphere of the minimum
chordal distance. Solved for N = 3..14 and N = 24. Angular optima below are
the published ones (Fejes Toth; Schutte-van der Waerden; Danzer; Robinson;
Musin-Tarasov). Chordal = 2 sin(theta/2), and the icosahedron value for N = 12
is checked in closed form: sqrt(2 - 2/sqrt(5)).
"""
import math

# degrees, published optima where proved; N = 15..17 are best known / conjectured
known = {12: 63.4349488, 13: 57.1367031, 14: 55.6705700, 15: 53.6578501,
         16: 52.2443957, 17: 51.0903285}

print(f"{'N':>3} {'theta (deg)':>12} {'chordal':>9}  status")
for n, deg in known.items():
    chord = 2 * math.sin(math.radians(deg) / 2)
    status = "proved" if n <= 14 else "best known, not proved"
    print(f"{n:>3} {deg:>12.7f} {chord:>9.6f}  {status}")

ico = math.sqrt(2 - 2 / math.sqrt(5))
print(f"\nicosahedron check N=12: sqrt(2 - 2/sqrt(5)) = {ico:.6f}")
print("matches the chordal value above:",
      abs(ico - 2 * math.sin(math.radians(known[12]) / 2)) < 1e-6)

print("\nsolved exactly: N = 3..14 (Fejes Toth 1943; Schutte-van der Waerden 1951;")
print("Danzer 1963; Musin-Tarasov 2012, 2015) and N = 24 (Robinson 1961).")
print("open: N = 15..23 (exact, finite) and N >= 25 (no exact optimum known;")
print("the meaningful question there is asymptotic optimality).")
print("The entry states none of this, gives no objective and no normalization.")
