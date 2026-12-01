# Ternary-coefficient flip graphs over Z stall far above the records (CS-0001 dead end)

Everything here is reproducible on one desktop CPU (runs below used a 32-thread machine).

## Tools

| File | What it does |
|---|---|
| `src/main.rs` | Kauers–Moosbauer flip graph over Z, every coefficient restricted to {-1,0,1} (factor = two bitmasks). Flips with λ = ±1, reductions (zero factor, two factors equal up to sign), plus transitions, shared pool of best-rank schemes. Each new best is checked exactly over Z before it is saved. |
| `src/bin/symflip.rs` | The same, restricted to C3-symmetric schemes: rot(U,V,W) = (V, Wᵀ, Uᵀ) in the CS-0001 storage convention. Orbit representatives plus fixed terms (x, x, xᵀ); flips, reductions and plus transitions applied orbit-wise. |
| `kron.py` | Kronecker product of two square schemes. |
| `count_flips.py` | Exact Z check plus a count of flip opportunities (same-slot proportional factor pairs). Standard library only. |
| `check_exact.py` | Independent exact check (fractions) of a CS-0001 JSON payload. |
| `tojson.py` | Z-format scheme → CS-0001 JSON. |
| `lift.py` | Support-preserving ±1 sign lift of a GF(2) scheme (mod-4 Hensel step restricted to the support, then exact check over Z). |
| `schemes/` | Best schemes found, Z format (`Z m k n R`, then `Up Un Vp Vn Wp Wn` hex masks, row-major). All pass `check_exact.py`. |

Build: `cargo build --release`. Example: `symflip 5 --threads 14 --seconds 10800 --plateau 1000000 --slack 15 --target 92`.

## Results

| Run | Setup | Steps / time | Best rank |
|---|---|---|---|
| 3×3 plain Z | standard start | 0.2 s | 23 (= Laderman) |
| 4×4 plain Z | plateau 1e5, slack 3, 30 threads | 60 s | 49 |
| 4×4 plain Z | 3 other plateau/slack settings | 60 s each | 52–54 |
| 5×5 plain Z | plateau 1e5, slack 3, 20 threads | 2.1e10 / 9 min | 108 |
| 3×3 C3-symmetric | standard start (8 orbits + 3 fixed) | 60 s | 24 |
| 4×4 C3-symmetric | 9 plateau/slack settings, 30 threads | 45–60 s each | 52 |
| 5×5 C3-symmetric | plateau 1e6, slack 15, 14 threads | 3.5e11 / 3 h | 104 (reached at 49 s, no progress after) |
| 6×6 C3-symmetric | plateau 1e6, slack 15, 14 threads | 1.8e11 / 3 h | 186 |
| 6×6 plain Z from Strassen⊗(3×3 rank 23) = 161 | plateau 1e6, slack 4, 4 threads | 5.9e10 / 3 h | 161 (no reduction at all) |

Observations:

1. **The Kronecker seed is almost flip-free.** `count_flips.py schemes/kron_666_r161.txt` finds 35 proportional same-slot pairs out of 38,640 (term pair, slot) combinations: 28 in U, 0 in V, 7 in W. The walk never left rank 161 in 5.9e10 steps.
2. **Frozen fixed terms constrain C3-symmetric walks.** If the fixed terms (x, x, xᵀ) are never modified, rank ≡ #fixed (mod 3) for the whole walk. From the standard start (n fixed terms), 3×3 rank 23 is unreachable; the walk stops at 24. For 5×5 and 6×6 the record-beating ranks 92 (= 3·29 + 5) and 150 (= 3·48 + 6) are still in the right class, but the walk stalled at 104 and 186.
3. **GF(2) flip-graph schemes resisted the simple ±1 lift.** An earlier GF(2) version of the search (since replaced by the Z version) reached 4×4 rank 49 within about 20 s. None of 300 distinct rank-49 pool members admitted a support-preserving ±1 lift: for every one, the mod-4 sign system restricted to the support was inconsistent. Low-rank 3×3 GF(2) schemes (rank 24, 23) also failed; ranks 26 and 25 lifted. A general Hensel lift with off-support corrections was **not** tried.

## Takeaway

Restricting the flip graph to {-1,0,1} over Z, with or without C3 symmetry, gives a walk that is too constrained to approach 93 (5×5) or 153 (6×6) at desktop scale. Product seeds such as Strassen⊗Laderman are near-isolated vertices. Plausible next steps are a wider coefficient range (e.g. {-2,…,2}), moves that change the C3 fixed terms, or GF(2)/GF(3) search with full Hensel lifting.
