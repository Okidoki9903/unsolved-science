"""Read chemistry from the primary data workbook, preserving specimen and tissue identifiers."""

from dataclasses import dataclass
from fractions import Fraction
import re
import numpy as np
from openpyxl import load_workbook


@dataclass(frozen=True)
class Region:
    row: int
    specimen: str
    tissue: str
    taxon: str
    mean: tuple
    sigma: tuple


def read_data(path):
    wb = load_workbook(path, data_only=True, read_only=True)
    q = list(wb["xrf concentration data"].values)
    means = q[0][2:10:2]
    assert [name.split()[0] for name in means] == ["Fe", "Ti", "Cu", "Zn"]
    regions = []
    for row, record in enumerate(q[1:], 2):
        if not record[0]:
            continue
        name = record[0].strip()
        code = re.search(r"\(([^)]+)\)", name)
        specimen = code[1] if code else name
        v = tuple(Fraction(str(x)) for x in record[2:10:2])
        s = tuple(Fraction(str(x)) for x in record[3:10:2])
        assert min(v) > 0 and min(s) >= 0
        regions.append(Region(row, specimen, record[1], name.split()[0], v, s))
    r = list(wb["Normalized XANES "].values)
    shifts = {k[0]: float(k[4]) for k in r[2:10]}
    shifts["Cu foil standard"] = shifts.pop("Cu foil")
    data = np.array(
        [row[:9] for row in r if isinstance(row[0], (float, int))], dtype=float
    )
    assert (len(regions), data.shape) == (48, (220, 9)) and np.all(
        np.diff(data[:, 0]) > 0
    )
    signals = {name: data[:, i] for i, name in enumerate(r[11][:9]) if i}
    assert set(signals) == set(shifts)
    wb.close()
    return regions, data[:, 0], signals, shifts
