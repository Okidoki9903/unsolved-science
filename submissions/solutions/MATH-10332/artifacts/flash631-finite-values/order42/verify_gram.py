"""Replay the order-42 certificate using the independent characteristic-polynomial verifier."""
from pathlib import Path
import runpy

directory = Path(__file__).resolve().parent
shared = runpy.run_path(str(directory.parent / "verify_gram.py"))
shared["check_directory"](directory, 42, 16)
