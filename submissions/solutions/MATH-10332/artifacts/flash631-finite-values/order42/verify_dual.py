"""Replay the order-42 certificate using the common finite matrix verifier."""
from pathlib import Path
import runpy

directory = Path(__file__).resolve().parent
shared = runpy.run_path(str(directory.parent / "verify_dual.py"))
shared["check_directory"](directory, 42, 16)
