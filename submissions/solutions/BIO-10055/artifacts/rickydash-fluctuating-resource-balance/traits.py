"""Read and authenticate the 2022 Gallego and Narwani Dryad measurements."""

import csv
import hashlib
import io
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from moments import Curve

SOURCE_SHA = "3409a7f41dfaa531c56628036efdf1dcf321fd819d62d232894c8e58e7c25460"
FILES = {
    "nitrogen": ("n", "nitrogen", "umol_N"),
    "phosphorus": ("p", "phosphorous", "umol_P"),
    "light": ("l", "light", "light"),
}
LOSS = Fraction("0.013")


def read_source(path):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise ValueError("The DATA.zip checksum differs from Dryad version 193517")
    with ZipFile(io.BytesIO(data)) as archive:

        def rows(name):
            return list(
                csv.DictReader(io.StringIO(archive.read(name).decode("utf-8-sig")))
            )

        fits = rows("DATA/rstar_parameters.csv")
        raw = {}
        for resource, (_, filename, _) in FILES.items():
            raw[resource] = rows(f"DATA/growth_curves/growth_curves_{filename}.csv")
    return fits, raw


def read_traits(fits, resource):
    code = FILES[resource][0]
    return [
        Curve(r["Species"], Fraction(r["ks_" + code]), Fraction(r["umax_" + code]))
        for r in fits
    ]


def levels(raw, resource):
    column = FILES[resource][2]
    return sorted({Fraction(row[column]) for row in raw[resource]})
