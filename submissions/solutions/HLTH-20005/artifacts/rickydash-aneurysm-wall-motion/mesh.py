"""Exterior quadratic faces and node coordinates from the authors' Abaqus model."""

from itertools import chain
import re
import numpy as np
from zipfile import ZipFile

from fetch import SHA, digest

# Abaqus face corners, followed by midpoints of successive edges, one-based.
FACES = {"S4": (2, 6, 7, 3, 18, 14, 19, 10), "S6": (4, 8, 5, 1, 20, 16, 17, 12)}
CORNERS = ((-1, -1), (1, -1), (1, 1), (-1, 1))
LOCAL_NODES = [*CORNERS, (0, -1), (1, 0), (0, 1), (-1, 0)]


def sections(text):
    section = None
    for line in text.splitlines():
        if line.startswith("**") or not line.strip():
            continue
        if line.startswith("*"):
            section = line.strip()
            yield section, None
        else:
            yield section, [v.strip() for v in line.split(",") if v.strip()]


def read_deck(text):
    nodes, elements, sets, surface = {}, {}, {}, []
    pending = []
    for label, row in sections(text):
        if row is None:
            if pending:
                raise ValueError("Incomplete C3D20H connectivity")
            continue
        if label == "*Node":
            nodes[int(row[0])] = [float(a) for a in row[1:]]
        elif label.startswith("*Element,"):
            if "type=C3D20H" not in label:
                raise ValueError(label)
            pending.extend(map(int, row))
            if len(pending) == 21:
                elements[pending[0]] = pending[1:]
                pending = []
            elif len(pending) > 21:
                raise ValueError("Oversized element record")
        elif label.startswith(("*Elset,", "*Nset,")):
            name = re.search(r"(?:nset|elset)=([^,]+)", label).group(1)
            data = sets.setdefault(name, [])
            if "generate" in label:
                first, last, step = map(int, row)
                data.extend(range(first, last + 1, step))
            else:
                data.extend(map(int, row))
        elif label.startswith("*Surface,") and "name=ExteriorS" in label:
            surface.append(tuple(row))
    if sorted(nodes) != list(range(1, len(nodes) + 1)):
        raise ValueError("Unexpected node labels")
    xyz = np.array([nodes[k] for k in range(1, len(nodes) + 1)])
    faces = []
    seen = set()
    for name, side in surface:
        for elem in sets[name]:
            if (elem, side) in seen:
                raise ValueError("Duplicate face")
            seen.add((elem, side))
            faces.append([elements[elem][k - 1] - 1 for k in FACES[side]])
    caps = np.array(sorted(set(chain(sets["Upper_cap"], sets["Lower_cap"])))) - 1
    if len(faces) == 0 or set(side for _, side in surface) != set(FACES):
        raise ValueError(surface)
    return xyz, np.array(faces), caps, len(elements)


def read_mesh(path):
    if digest(path) != SHA:
        raise ValueError("Unexpected archive")
    with ZipFile(path) as z:
        decks = [
            read_deck(z.read("Ground Truth/FE_mesh_" + phase + ".inp").decode("ascii"))
            for phase in ("undeformed", "deformed")
        ]
    ref, faces, caps, elements = decks[0]
    target, other_faces, other_caps, other_elements = decks[1]
    if not (
        np.array_equal(faces, other_faces)
        and np.array_equal(caps, other_caps)
        and elements == other_elements
    ):
        raise ValueError("Surface topology differs between phases")
    return ref, target, faces, caps, elements


def shape(x, y):
    values = []
    dx = []
    dy = []
    for a, b in CORNERS:
        t = 1 + a * x
        u = 1 + b * y
        v = a * x + b * y - 1
        values.append(t * u * v / 4)
        dx.append(a * u * (v + t) / 4)
        dy.append(b * t * (v + u) / 4)
    values.extend(
        (
            (1 - x * x) * (1 - y) / 2,
            (1 + x) * (1 - y * y) / 2,
            (1 - x * x) * (1 + y) / 2,
            (1 - x) * (1 - y * y) / 2,
        )
    )
    dx.extend((-x * (1 - y), (1 - y * y) / 2, -x * (1 + y), -(1 - y * y) / 2))
    dy.extend((-(1 - x * x) / 2, -(1 + x) * y, (1 - x * x) / 2, -(1 - x) * y))
    return np.array([values, dx, dy])


def evaluate(block, x, y):
    return np.einsum("ka,fac->kfc", shape(x, y), block, optimize=True)
