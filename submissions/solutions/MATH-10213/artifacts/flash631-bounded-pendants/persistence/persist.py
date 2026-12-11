"""Extend supplied literal labels by pendant triangles at selected vertices."""


def extremal(s):
    length = 2 * s + 1
    return [(i + 1, length + 1 + (2 * i) % length) for i in range(length)]


def correction(q):
    length = 2 * q + 1
    pairs = [(i + 1, length + 1 + (2 * i + 1) % length) for i in range(length)]
    pairs[q] = (q + 1, length)
    pairs[-1] = (length + 1, 2 * length + 1)
    return pairs


def groups(sites):
    """At a boundary consecutive targets must differ by at least three."""
    parts = []
    for site in sorted(sites):
        if site <= 0:
            raise ValueError("off-root sites must be positive")
        for part in parts:
            if part[-1] + 3 <= site:
                part.append(site)
                break
        else:
            parts.append([site])
    return parts


def extend(seed, sites, padding=(), padding_hook=False, boundaries=None):
    """padding, when supplied, is a Langford pairing on one-based local slots."""
    q = 3 * len(seed)
    old = {v for tri in seed for v in tri}
    sites = tuple(sites)
    if not set(sites) <= old:
        raise ValueError("supply existing positive sites")
    near = q + 1 in old
    c = 2 * q + 1 if near else 0
    parts = groups(sites)
    if boundaries is not None:
        if boundaries < len(parts):
            raise ValueError("too few pairing boundaries")
        parts.extend([] for _ in range(boundaries-len(parts)))
    s = q + c
    pairs = []
    donors = {}
    flips = set()
    for j in range(len(parts) + 1):
        start = len(pairs)
        length = 2 * s + 1
        pairs.extend((2 * start + a, 2 * start + b) for a, b in extremal(s))
        if j:
            for i, site in enumerate(parts[j - 1]):
                flips.add(start + site - 2 * i - 1)
        if j < len(parts):
            for i, site in enumerate(parts[j]):
                donors[start + s - i] = site
        s += length
    regular = len(pairs)
    baseline = q + regular + c + len(padding)
    if padding or padding_hook:
        r = len(padding)
        required = set(range(1, 2 * r)) | {2 * r + int(padding_hook)}
        slots = [v for pair in padding for v in pair]
        gaps = sorted(b - a for a, b in padding)
        if (len(slots) != len(set(slots)) or set(slots) != required or
                gaps != list(range(q + regular + c + 1, baseline + 1))):
            raise ValueError("invalid padding")
    pairs.extend((2 * regular + a, 2 * regular + b) for a, b in padding)
    if near:
        shift = 2 * (regular + len(padding))
        for a, b in correction(q):
            if padding_hook:
                a, b = 2 * c + 2 - b, 2 * c + 2 - a
                pairs.append((shift - 1 + a, shift - 1 + b))
            else:
                pairs.append((shift + a, shift + b))
    out = list(seed)
    for idx, (a, b) in enumerate(pairs):
        low, high = baseline + a, baseline + b
        if idx in donors:
            site = donors[idx]
            out.append((site, site + b - a, site + high))
        elif idx in flips:
            out.append((0, b - a, high))
        else:
            out.append((0, low, high))
    return out
