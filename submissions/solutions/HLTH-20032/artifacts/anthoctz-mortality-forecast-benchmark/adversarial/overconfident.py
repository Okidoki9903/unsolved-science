"""ADVERSARIAL: the frozen model with intervals shrunk 4x (sharp but miscalibrated; must not pass)."""
import importlib.util, pathlib
p = pathlib.Path(__file__).resolve().parent.parent / "model_pooled_damped.py"
spec = importlib.util.spec_from_file_location("m", p); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
def forecast(series, origin, horizons, quantiles):
    out = m.forecast(series, origin, horizons, quantiles)
    for sid, d in out.items():
        for h, q in d.items():
            med = q[3]
            d[h] = [med + (v - med) / 4 for v in q]
    return out
