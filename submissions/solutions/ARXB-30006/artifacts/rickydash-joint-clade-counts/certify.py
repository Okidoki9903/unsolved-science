"""Certified finite covariance sums and a rigorous bound for their infinite tails."""

from argparse import ArgumentParser
import json
from pathlib import Path
from flint import arb, arb_poly, ctx


def frequencies(n, size, harmonic, inverse):
    """Return E[N_j(size)] / j using the harmonic descent equation for all j."""
    out = [arb(0) for _ in range(n + 1)]
    incoming = [arb(0) for _ in range(n + 1)]

    def fill(lo, hi):
        if hi - lo <= 18:
            for j in range(lo, hi):
                if j > size:
                    out[j] = incoming[j] / harmonic[j - 1]
                elif j == size:
                    out[j] = inverse[size]
                for r in range(1, hi - j):
                    incoming[j + r] += out[j] * inverse[r]
            return
        mid = (lo + hi) // 2
        fill(lo, mid)
        prod = arb_poly(out[lo:mid]) * arb_poly(inverse[: hi - lo])
        for j in range(mid, hi):
            incoming[j] += prod[j - lo]
        fill(mid, hi)

    fill(1, n + 1)
    return out


def interval_strings(value):
    return value.str(22)


def main(n, outdir):
    if n < 48:
        raise ValueError("The analytic tail requires n >= 48.")
    ctx.prec = 128
    inverse = [arb(0)] + [arb(1) / i for i in range(1, n + 1)]
    h = [arb(0)]
    for v in inverse[1:]:
        h.append(h[-1] + v)
    zeta = arb(2).zeta()
    sizes = (2, 3)
    values = {k: frequencies(n, k, h, inverse) for k in sizes}
    root_weights = [arb(0), arb(0)] + [
        h[j - 1] / (j * (j - 1) * zeta) for j in range(2, n + 1)
    ]
    # C_i(k)≤1 for i<2k. At i≥16k, BCM Theorem 1.1(ii) gives
    # 0≤mu_i−i c_k≤(2/log 2)*16/15 < 3.1. Verify all intermediate states.
    mean_bound = arb(31) / 10
    for k in sizes:
        c = h[k - 1] / (k * (k - 1) * zeta)
        for i in range(1, min(16 * k, n + 1)):
            delta = i * (values[k][i] - c)
            assert delta > -1 and delta < mean_bound
        assert 2 * arb(16) / (15 * arb(2).log()) < mean_bound
    # For j>n≥16, at most one child is below k, where its error exceeds −1.
    # Each child error is at most 3.1. Popoviciu bounds each local variance.
    unit_tail = (
        h[n] * inverse[n] + zeta - sum((v * v for v in inverse[1:]), arb(0))
    ) / zeta
    tail = (1 + 2 * mean_bound) ** 2 * unit_tail / 4
    output = {}
    limits = {}
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        left, right = values[a], values[b]
        inner = arb_poly([j * left[j] * right[j] for j in range(n + 1)]) * arb_poly(
            inverse
        )
        cross = arb_poly(left) * arb_poly(right)
        partial = arb(0)
        for j in range(2, n + 1):
            child_a = j * left[j] - int(j == a)
            child_b = j * right[j] - int(j == b)
            innovation = j * (inner[j] + cross[j]) / h[j - 1] - child_a * child_b
            partial += root_weights[j] * innovation
        lower = partial if a == b else partial - tail
        upper = partial + tail
        limits[a, b] = (lower, upper)
        output[f"{a},{b}"] = {
            "partial_sum": interval_strings(partial),
            "lower_bound": interval_strings(lower),
            "upper_bound": interval_strings(upper),
        }
        if (a, b) == (2, 3) and n >= 32768:
            assert upper < 0
    correlation_lower = limits[2, 3][0] / (limits[2, 2][0] * limits[3, 3][0]).sqrt()
    correlation_upper = (
        limits[2, 3][1] / (limits[2, 2][1] * limits[3, 3][1]).sqrt()
        if limits[2, 3][1] < 0
        else limits[2, 3][1] / (limits[2, 2][0] * limits[3, 3][0]).sqrt()
    )
    record = {
        "limiting_correlation_lower": interval_strings(correlation_lower),
        "limiting_correlation_upper": interval_strings(correlation_upper),
        "cutoff": n,
        "precision_bits": ctx.prec,
        "limiting_weight_beyond_cutoff": interval_strings(unit_tail),
        "uniform_remainder_upper": interval_strings(tail),
        "entries": output,
    }
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "certified-covariances.json").write_text(
        json.dumps(record, indent=2) + "\n"
    )
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("output", type=Path)
    cli.add_argument("--cutoff", type=int, default=65536)
    args = cli.parse_args()
    main(args.cutoff, args.output)
