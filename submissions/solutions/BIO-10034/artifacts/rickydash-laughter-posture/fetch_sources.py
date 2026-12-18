"""Reconstruct two original numeric tables from the published archives."""

from hashlib import sha256
import json
from pathlib import Path
import struct
from urllib.error import URLError
from urllib.request import Request, urlopen
import zipfile
import zlib


HERE = Path(__file__).resolve().parent


def checked(data, digest):
    if sha256(data).hexdigest() != digest:
        raise ValueError("Source SHA-256 differs")
    return data


def read_range(meta, block):
    lo = block["start"]
    hi = lo + block["length"] - 1
    endpoint = meta["url"]
    urls = [
        f"{endpoint}?action=download&segment={lo}-{hi}",
        f"{endpoint}?action=download",
        meta["archive_url"],
    ]
    expected = f"bytes {lo}-{hi}/{meta['bytes']}"
    for url in urls:
        try:
            req = Request(
                url,
                headers={
                    "Range": f"bytes={lo}-{hi}",
                    "User-Agent": "Mozilla/5.0 (scientific data archive index)",
                },
            )
            with urlopen(req, timeout=45) as f:
                if f.status != 206 or f.headers.get("Content-Range") != expected:
                    continue
                data = f.read(block["length"] + 1)
            if len(data) != block["length"]:
                continue
            return checked(data, block["sha256"])
        except (URLError, TimeoutError):
            continue
    raise OSError(f"Public archive did not return pinned range {lo}-{hi}")


def prepare(cache):
    cache.mkdir(parents=True, exist_ok=True)
    sources = json.loads((HERE / "sources.json").read_text())
    app = sources["publisher_app"]
    zip_path = cache / "publisher-shiny.zip"
    if not zip_path.exists():
        with urlopen(app["url"], timeout=90) as f:
            raw = f.read(app["bytes"] + 1)
        zip_path.write_bytes(checked(raw, app["sha256"]))
    else:
        checked(zip_path.read_bytes(), app["sha256"])
    with zipfile.ZipFile(zip_path) as z:
        table = checked(z.read(app["member"]), app["member_sha256"])
    (cache / "Shiny_laugh_dat_v3.RData").write_bytes(table)
    meta = sources["osf_archive"]
    parts = []
    for block in meta["ranges"]:
        path = cache / f"range-{block['start']}.bin"
        if not path.exists():
            path.write_bytes(read_range(meta, block))
        parts.append(checked(path.read_bytes(), block["sha256"]))
    prefix = checked(b"".join(parts), meta["verified_prefix_sha256"])

    def header_at(offset):
        header = struct.unpack_from("<4s5H3L2H", prefix, offset)
        if header[0] != b"PK\x03\x04" or header[3] != 8:
            raise ValueError("ZIP member changed")
        name_len, extra_len = header[-2:]
        name = prefix[offset + 30 : offset + 30 + name_len].decode("utf8")
        return name, offset + 30 + name_len + extra_len, header[7]

    name, start, size = header_at(0)
    if not name.endswith("/Open_code.R"):
        raise ValueError("Source member order changed")
    script = checked(
        zlib.decompress(prefix[start : start + size], -15), meta["source_script_sha256"]
    )
    # Confirm all three reference distances are stored as sums of absolute differences.
    if (
        sum(
            r"sum(abs(this_dist2" + tag + "))" in script.decode()
            for tag in ["Real", "Fake", "Vowel"]
        )
        != 3
    ):
        raise ValueError("Source distance calculations changed")
    name, offset, _ = header_at(start + size)
    if not name.endswith("/Open_data.Rdata"):
        raise ValueError("Source table member changed")
    compressed_xdr = zlib.decompressobj(-15).decompress(prefix[offset:])
    raw_xdr = zlib.decompressobj(31).decompress(compressed_xdr, 4 * 1024 * 1024)
    cut = meta["first_object_end"]
    if (
        len(raw_xdr) < cut
        or raw_xdr[64 - 20 : 64]
        .decode("ascii", errors="ignore")
        .find("distance_scores_melt")
        < 0
    ):
        raise ValueError("First archived object is not the expected distance table")
    # End the top-level R pairlist after its first complete original table.
    # No source values or attributes are changed.
    single = checked(
        raw_xdr[:cut] + struct.pack(">i", 254),
        meta["reconstructed_distance_table_sha256"],
    )
    (cache / "published-distances.rda").write_bytes(single)
    return {
        "publisher_zip_verified_bytes": len(zip_path.read_bytes()),
        "publisher_table_verified": True,
        "original_workspace_archive_total_bytes": meta["bytes"],
        "original_archive_verified_prefix_bytes": len(prefix),
        "original_analysis_script_verified": True,
        "first_distance_table_verified": True,
    }
