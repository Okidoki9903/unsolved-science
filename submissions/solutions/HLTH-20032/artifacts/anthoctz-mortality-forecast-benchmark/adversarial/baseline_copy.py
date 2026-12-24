"""ADVERSARIAL: resubmits the log-linear trend baseline unchanged (must not pass)."""
import importlib.util, pathlib
p = pathlib.Path(__file__).resolve().parent.parent / "verify_benchmark.py"
spec = importlib.util.spec_from_file_location("vb", p); vb = importlib.util.module_from_spec(spec); spec.loader.exec_module(vb)
forecast = vb.baseline_trend
