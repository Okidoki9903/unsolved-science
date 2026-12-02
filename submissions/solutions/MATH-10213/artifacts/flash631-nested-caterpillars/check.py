"""Run the exact standard-library replays of the pure and decorated constructions."""

from pathlib import Path
import json
import subprocess
import sys


DIRECTORY = Path(__file__).resolve().parent


def main():
    results = {}
    checkers = (
        "pure/check.py", "all-cut-paths-two/direct.py", "check_zero_three.py", "check_one.py", "near2.py",
        "prescribed/prescribed_one.py", "prescribed/prescribed_small.py",
        "joints/one_pendant.py", "joints/near2.py", "joints/near3.py",
        "private/ordinary.py", "private/odd-verify.py", "private/hooked-verify.py", "private/repeated/finite.py",
        "branching/check_bulk.py", "branching/check_two_sites.py",
        "density/path_density.py", "density/ookeefe_density.py", "density/words2.py",
        "density/okee2.py", "density/density2.py", "density/offset_control.py", "density/density_one_two.py",
        "density/density_one_three.py", "density/turned_middle_zero.py", "density/ordinary_critical_repair.py",
        "density/prescribed-degrees/check.py", "density/check_relocated_two.py", "density/ordinary_individual.py", "density/relocated_zero.py", "density/degree-six/graft.py",
        "joints/two_joint_zero.py", "joints/three_joint_zero.py",
        "joints/two_joint.py", "joints/four_joint.py",
        "joints/two-near-three/construct.py", "joints/three-near-three/small.py",
        "alternating/alternating_zero.py", "alternating/alternating_joints.py", "alternating/alternating_hooked.py",
        "alternating/parity3.py",
    )
    for checker in checkers:
        result = subprocess.check_output([sys.executable, "-I", "-B", checker],
                                         cwd=DIRECTORY, encoding="utf-8").strip()
        results[checker] = json.loads(result) if result.startswith("{") else result
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
