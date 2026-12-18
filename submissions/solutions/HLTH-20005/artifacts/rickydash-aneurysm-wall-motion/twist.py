"""An area-preserving disk deformation and a finite, submillimetre example."""

import json
import math
from pathlib import Path
import sys
import numpy as np


def run(folder):
    radius = 5.0
    angle_scale = 0.25
    # For alpha=a(1-t)^3, t=(r/R)^2, the shear size is 6*a*t*(1-t)^2.
    k = 8 * angle_scale / 9
    stretch = (math.sqrt(4 + k * k) + k) / 2
    displacement_bound = angle_scale * radius / math.sqrt(7) * (6 / 7) ** 3
    r = np.linspace(0, radius, 100001)
    t = (r / radius) ** 2
    alpha = angle_scale * (1 - t) ** 3
    move = 2 * r * abs(np.sin(alpha / 2))
    shear = -6 * angle_scale * t * (1 - t) ** 2
    numeric_max = float(np.max((np.sqrt(4 + shear**2) + abs(shear)) / 2))
    assert numeric_max <= stretch + 1e-12 and stretch - numeric_max < 1e-9
    assert move.max() <= displacement_bound
    analytic = (math.sqrt(82) + 1) / 9
    assert abs(stretch - analytic) < 1e-14
    out = {
        "disk_radius_mm": radius,
        "central_rotation_radians": angle_scale,
        "pointwise_area_ratio": 1,
        "maximum_displacement_upper_bound_mm": displacement_bound,
        "sampled_maximum_displacement_mm": float(move.max()),
        "maximum_principal_stretch": stretch,
        "analytic_peak_shear": k,
        "radius_at_maximum_shear_mm": radius / math.sqrt(3),
        "maximum_engineering_strain_percent": 100 * (stretch - 1),
    }
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "twist.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1])), indent=2))
