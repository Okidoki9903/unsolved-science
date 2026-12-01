"""Compute real-map harmonics through l=3 from the archived FITS products."""

import argparse
import hashlib
import json
from pathlib import Path

import healpy as hp
import numpy as np
from astropy.io import fits

MAPS = {
    'wmap': ('WMAP9 ILC', 'wmap_ilc_9yr_v5.fits', 1000),
    'commrul2013': ('Planck 2013 Commander-Ruler', 'COM_CompMap_CMB-commrul_0256_R1.00.fits', 1),
    'smica2015': ('Planck 2015 SMICA', 'COM_CMB_IQU-smica_1024_R2.02_full.fits', 1000000),
}


def harmonics(native, nside, units):
    assert native.size == hp.nside2npix(nside)
    assert np.isfinite(native).all() and np.max(np.abs(native)) * units < 1e7
    coefficients = {}
    for resolution in (64, 128, 256):
        group_size = (nside // resolution)**2
        # The children of each lower-resolution pixel are contiguous in NESTED.
        reduced = native.reshape(-1, group_size).mean(axis=1, dtype=np.float64)
        ring = hp.reorder(reduced, n2r=True) * units
        alm = hp.map2alm(ring, lmax=3, iter=3)
        coefficients[str(resolution)] = {
            str(l): [[float(alm[hp.Alm.getidx(3, l, m)].real), float(alm[hp.Alm.getidx(3, l, m)].imag)]
                     for m in range(l+1)]
            for l in (2, 3)
        }
    return coefficients


def read(path, name):
    label, filename, units = MAPS[name]
    with path.open('rb') as source:
        digest = hashlib.file_digest(source, 'sha256').hexdigest()
    archive = {'archive_filename': filename, 'sha256': digest}
    entries = []
    with fits.open(path, memmap=True) as hdus:
        indices = (1, 2) if name == 'commrul2013' else (1,)
        for index in indices:
            hdu = hdus[index]
            nside = int(hdu.header['NSIDE'])
            assert hdu.header['ORDERING'] == 'NESTED'
            assert hdu.header.get('COORDSYS', 'GALACTIC') in ('G', 'GALACTIC')
            fields = hdu.columns.names if index == 2 else hdu.columns.names[:1]
            for field in fields:
                field_label = f'{label} {field}' if index == 2 else label
                native = hdu.data.field(field).reshape(-1)
                entries.append({**archive, 'map': field_label, 'fits_extension': index,
                                'fits_field': field, 'native_nside': nside,
                                'input_tunit': hdu.header.get('TUNIT1'),
                                'alms_microkelvin': harmonics(native, nside, units)})
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('names', nargs='+', choices=MAPS)
    args = parser.parse_args()
    print(json.dumps([entry for name in args.names for entry in read(args.directory / f'{name}.fits', name)], indent=2))


if __name__ == '__main__':
    main()
