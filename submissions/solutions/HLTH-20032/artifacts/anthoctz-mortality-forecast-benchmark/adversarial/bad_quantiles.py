"""ADVERSARIAL: non-monotone quantiles (must be rejected as malformed)."""
def forecast(series, origin, horizons, quantiles):
    return {s["id"]: {h: [s["asr"][-1] * f for f in (1.2, 1.1, 1.0, 1.0, 0.9, 0.8, 0.7)] for h in horizons} for s in series}
