"""Read the authors' two landmark formats and reconstruct the documented alignment."""

import io
import warnings
from zipfile import ZipFile
import numpy as np
import openpyxl


def table(content):
    with warnings.catch_warnings():
        warnings.filterwarnings(
            "ignore", message="Unknown extension is not supported.*"
        )
        book = openpyxl.load_workbook(
            io.BytesIO(content), read_only=True, data_only=True
        )
        return list(book.active.values)


def read_data(path, year):
    with ZipFile(path) as archive:
        members = [m for m in archive.namelist() if not m.startswith("__MACOSX")]
        one = lambda tag: archive.read(next(m for m in members if tag in m))
        ecology = {
            ("Oxybel" if r[2] == "Oxibel" else r[2]): {
                "species": r[1],
                "ecology": {"Semiquatic": "Semiaquatic", "?": "Unknown"}.get(
                    r[3], r[3]
                ),
            }
            for r in table(one("S4 - Table S2"))
            if isinstance(r[0], (float, int))
        }
        if year == 2017:
            lines = [
                l.strip() for l in one("S2.nts").decode().splitlines() if l.strip()
            ]
            ids = lines[2].split()
            data = np.fromstring(" ".join(lines[3:]), sep=" ").reshape(len(ids), 48, 3)
            scores = {
                r[0]: r[1:11]
                for r in table(one("S6 - Table S3"))
                if isinstance(r[1], float)
            }
        else:
            lines = [
                l.strip() for l in one("S3.tps").decode().splitlines() if l.strip()
            ]
            ids = [l[3:] for l in lines if l.startswith("ID=")]
            data = np.array(
                [[float(n) for n in l.split()] for l in lines if "=" not in l]
            ).reshape(len(ids), 48, 3)
            scores = {}
        trees = [
            l.strip().rstrip(";") + ";"
            for l in one("S5.txt").decode().splitlines()
            if l.startswith("(")
        ]
    assert len(ids) == len(ecology) == len(set(ids)) and set(ids) == set(ecology)
    return ids, data, ecology, scores, trees


def centered_unit(x):
    c = x - x.mean(axis=-2, keepdims=True)
    return c / np.sqrt(np.sum(c * c, axis=(-2, -1), keepdims=True))


def rotate(shapes, reference):
    cross = reference.T @ shapes
    u, s, vt = np.linalg.svd(cross)
    u[:, :, -1] *= np.sign(np.linalg.det(cross))[:, None]
    return shapes @ (np.transpose(vt, (0, 2, 1)) @ np.transpose(u, (0, 2, 1)))


SLIDING = np.r_[1:15, 16:29, 31:44]


def slide(shapes, reference):
    y = shapes.copy()
    tangents = y[:, SLIDING + 1] - y[:, SLIDING - 1]
    residual = y[:, SLIDING] - reference[SLIDING]
    shift = (residual * tangents).sum(axis=2) / (tangents * tangents).sum(axis=2)
    y[:, SLIDING] -= tangents * shift[:, :, None]
    return y


def aligned(shapes, extra=None, return_steps=False):
    # geomorph 3.0.3 defaults: four slide iterations after initial rotation,
    # Procrustes-distance sliding, proper rotations and tangent projection.
    shapes = centered_unit(shapes)
    training_n = len(shapes)
    first = shapes[0]
    if extra is not None:
        shapes = np.concatenate((shapes, centered_unit(extra)), axis=0)
    y = rotate(shapes, first)
    ref = y[:training_n].mean(axis=0)
    ss0 = np.sum(y[:training_n].sum(axis=0) ** 2) / training_n
    steps = 1
    while True:
        z = slide(y, ref)
        ss = np.sum(z[:training_n].sum(axis=0) ** 2) / training_n
        y = rotate(z, ref)
        avg = y[:training_n].mean(axis=0)
        ref = avg / np.linalg.norm(avg - avg.mean(axis=0))
        steps += 1
        if steps >= 5 or abs(ss - ss0) <= 0.0001:
            break
        ss0 = ss
    unit = centered_unit(y[:training_n].mean(axis=0)).ravel()
    mat = y.reshape(len(y), -1)
    projected = mat + (1 - mat @ unit)[:, None] * unit
    if return_steps:
        return projected, steps
    return projected
