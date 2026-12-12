"""Re-check every certificate for t = 1..13. Run from any folder: python verify_all.py"""
import pathlib
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
for t in range(1, 14):
    subprocess.run([sys.executable, "-B", str(here / "check.py"), str(t),
                    str(here / "data" / f"cactus_{t}.txt"), str(here / "data" / f"labels_{t}.txt")], check=True)
print("ALL VERIFIED: t = 1..13")
