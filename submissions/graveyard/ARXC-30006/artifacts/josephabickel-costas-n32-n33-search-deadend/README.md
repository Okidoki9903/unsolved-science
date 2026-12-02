# ARXC-30006 dead-end artifacts — Costas n=32 / n=33 search

Exact (zero-approximation) constructive/search attempt for Drakakis (arXiv:1102.5727) Problem 1 at the smallest open orders.

## Reproduce

```bash
python3 costas_n32_search.py --out /tmp/costas_out.json
# smoke:
python3 costas_n32_search.py --quick --out /tmp/costas_quick.json
```

Stdlib only. Seed default `20261130`.

## Files

| File | Role |
|------|------|
| `costas_n32_search.py` | Harness: OEIS-validated backtracking, prime-field Welch/Lempel–Golomb coverage, collision-guided SA, Welch near-miss repair |
| `certificate.json` | Compact machine certificate (verdict + controls + best arrays) |
| `results_full.json` | Full run dump from the recorded attempt (~699 s wall) |

## Anti-loophole

Only `deficiency == 0` (exact Costas property on a permutation of `{1..n}`) counts as a witness. Re-deriving Welch/Golomb arrays or enumerating `n ≤ 29` is a non-pass.
