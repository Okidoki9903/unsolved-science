"""Read only selected paths in this pinned MATLAB-v5 file using the standard library.

This deliberately small independent audit reader is not a general MAT library.
It supports the numeric, character, cell and structure nodes used by the
selected source paths. Unselected arrays are skipped by their declared byte
lengths. It does not execute MATLAB, scanner metadata, or source scripts.
"""

import math, struct, zlib
from pathlib import Path


def element(buf, pos):
    tag = struct.unpack_from("<I", buf, pos)[0]
    if tag >> 16:
        kind, n = tag & 0xFFFF, tag >> 16
        assert n <= 4
        return kind, buf[pos + 4 : pos + 4 + n], pos + 8
    kind, n = struct.unpack_from("<II", buf, pos)
    assert pos + 8 + n <= len(buf), (kind, n, len(buf), pos)
    return kind, buf[pos + 8 : pos + 8 + n], pos + 8 + ((n + 7) // 8) * 8


class Matrix:
    def __init__(self, payload):
        self.buf = payload
        kind, flags, pos = element(payload, 0)
        assert kind == 6
        self.class_id = struct.unpack_from("<I", flags)[0] & 255
        kind, dim, pos = element(payload, pos)
        assert kind == 5
        self.shape = struct.unpack("<" + "i" * (len(dim) // 4), dim)
        self.count = math.prod(self.shape)
        kind, name, pos = element(payload, pos)
        self.name = bytes(name).decode("utf-8")
        self.pos = pos
        if self.class_id == 2:
            kind, namesize, pos = element(payload, pos)
            assert kind == 5
            width = struct.unpack_from("<i", namesize)[0]
            kind, names, pos = element(payload, pos)
            assert kind == 1
            self.fields = [
                bytes(names[i : i + width]).split(b"\0", 1)[0].decode()
                for i in range(0, len(names), width)
            ]
            self.pos = pos

    def _child(self, index):
        pos = self.pos
        for j in range(index + 1):
            kind, payload, pos = element(self.buf, pos)
        assert kind == 14, (kind, index)
        return Matrix(payload)

    def field(self, name, index=0):
        assert self.class_id == 2 and 0 <= index < self.count
        return self._child(index * len(self.fields) + self.fields.index(name))

    def cell(self, index):
        assert self.class_id == 1 and 0 <= index < self.count
        return self._child(index)

    def numeric(self):
        assert self.class_id in (6, 7, 8, 9, 10, 11, 12, 13, 14, 15)
        kind, payload, pos = element(self.buf, self.pos)
        code = {
            1: "b",
            2: "B",
            3: "h",
            4: "H",
            5: "i",
            6: "I",
            7: "f",
            9: "d",
            12: "q",
            13: "Q",
        }[kind]
        size = struct.calcsize(code)
        assert len(payload) == self.count * size
        return list(struct.unpack("<" + code * self.count, payload))

    def text(self):
        assert self.class_id == 4
        kind, payload, pos = element(self.buf, self.pos)
        return bytes(payload).decode(
            {
                1: "utf-8",
                2: "utf-8",
                4: "utf-16-le",
                16: "utf-8",
                17: "utf-16-le",
                18: "utf-32-le",
            }[kind]
        )


def read_all_data(path):
    raw = Path(path).read_bytes()
    assert raw[:6] == b"MATLAB" and raw[126:128] == b"IM", (
        "Only this little-endian MATLAB-v5 source is supported"
    )
    buf = memoryview(raw)
    kind, payload, pos = element(buf, 128)
    if kind == 15:
        expanded = memoryview(zlib.decompress(payload))
        kind, payload, pos = element(expanded, 0)
    assert kind == 14
    root = Matrix(payload)
    assert root.name == "all_data" and root.count == 20
    return root
