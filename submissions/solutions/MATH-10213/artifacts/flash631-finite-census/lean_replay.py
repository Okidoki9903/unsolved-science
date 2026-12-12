"""Stream gzip certificates to the native Lean checker and record the results."""

from argparse import ArgumentParser
from gzip import BadGzipFile, GzipFile, compress
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
from time import perf_counter


CHUNK_SIZE = 64 * 1024


def command(executable, order, records):
    return [str(executable.resolve()), str(order), str(records)]


def require_success(status, stdout, stderr, order, records):
    observed = stdout.decode("ascii").strip()
    if status or observed != f"order={order} records={records}" or stderr:
        raise ValueError(("native checker failed", status, observed, stderr))


def process_stream(executable, source, order, records):
    stream_digest = sha256()
    with subprocess.Popen(
        command(executable, order, records),
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ) as child:
        broken_pipe = False
        try:
            with child.stdin, GzipFile(fileobj=source, mode="rb") as stream:
                while chunk := stream.read(CHUNK_SIZE):
                    stream_digest.update(chunk)
                    child.stdin.write(chunk)
        except BrokenPipeError:
            broken_pipe = True
        stdout = child.stdout.read()
        stderr = child.stderr.read()
        require_success(child.wait(), stdout, stderr, order, records)
        if broken_pipe:
            raise ValueError("native checker closed its input before the gzip stream ended")
    return stream_digest.hexdigest()


def stream_archive(executable, archive, order, records, expected_sha256=None):
    start = perf_counter()
    raw_digest = sha256()
    with archive.open("rb") as source:
        digest = process_stream(executable, source, order, records)
        source.seek(0)
        while chunk := source.read(CHUNK_SIZE):
            raw_digest.update(chunk)
    if expected_sha256 is not None and digest != expected_sha256:
        raise ValueError(("unexpected uncompressed SHA-256", digest, expected_sha256))
    return {
        "order": order,
        "records": records,
        "uncompressed_sha256": digest,
        "compressed_sha256": raw_digest.hexdigest(),
        "elapsed_seconds": round(perf_counter() - start, 3),
    }


def controls(executable):
    one = b"RSC1\x01" + bytes((0,1,2,0,1,3))
    two = b"RSC1\x02" + bytes((0,1,2,0,3,4,0,2,7,1,4))
    alternate = two[:5] + bytes((4,1,0,4,3,2,7,2,4,1,0))
    # This fixture meets the edge rule at order 14, but uses the excluded vertex label 42.
    loose = bytes.fromhex(
        "00010200030401050603070805090a000b0c000d0e000f1000111200131403151603171802191a021b1c"
        "0314242a1b081321051f23101817292b00112726200b01250c22021d0a"
    )
    rows = [loose[i:i+3] for i in range(0,42,3)]
    marks = loose[42:]
    spectrum = sorted(abs(marks[a] - marks[b]) for row in rows for a,b in combinations(row,2))
    if len(set(marks)) != 29 or max(marks) != 43 or 42 not in marks or spectrum != [*range(1,42),43]:
        raise ValueError("invalid hooked vertex-hole control")
    positive = (
        ("graceful", one, 1, 1),
        ("strict hooked", two, 2, 1),
        ("renamed vertices and reordered rows", alternate, 2, 1),
        ("multiple input chunks", two[:5] + two[5:] * 2050, 2, 2050),
    )
    negative = (
        ("wrong magic", b"X" + two[1:], 2, 1, b"RSC1 header"),
        ("wrong order", two, 1, 1, b"RSC1 header"),
        ("truncated header", two[:4], 2, 1, b"RSC1 header"),
        ("truncated last record", two + two[5:-1], 2, 2, b"truncated record 1"),
        ("missing last record", two, 2, 2, b"expected 2 records, received 1"),
        ("extra full record", two + alternate[5:], 2, 1, b"more records than expected"),
        ("out-of-bounds vertex", two[:5] + bytes((5,)) + two[6:], 2, 1, b"invalid record 0"),
        ("repeated vertex in a triangle", two[:5] + bytes((1,)) + two[6:], 2, 1, b"invalid record 0"),
        ("repeated vertex label", two[:-1] + bytes((7,)), 2, 1, b"invalid record 0"),
        ("out-of-range vertex label", two[:-1] + bytes((8,)), 2, 1, b"invalid record 0"),
        ("repeated edge difference", two[:-1] + bytes((3,)), 2, 1, b"invalid record 0"),
        ("hooked vertex hole with exact spectrum", b"RSC1\x0e" + loose, 14, 1, b"invalid record 0"),
    )
    for name, blob, order, count in positive:
        result = subprocess.run(command(executable, order, count), input=blob, capture_output=True)
        try:
            require_success(result.returncode, result.stdout, result.stderr, order, count)
        except ValueError as error:
            raise ValueError(f"positive control failed: {name}") from error
    for name, blob, order, count, diagnostic in negative:
        result = subprocess.run(command(executable, order, count), input=blob, capture_output=True)
        if result.returncode != 1 or result.stdout or diagnostic not in result.stderr:
            raise ValueError(("negative control failed", name, result.returncode, result.stdout, result.stderr))
    damaged = bytearray(compress(two, mtime=0))
    damaged[-8] ^= 1
    try:
        process_stream(executable, BytesIO(damaged), 2, 1)
    except BadGzipFile:
        pass
    else:
        raise ValueError("gzip reader accepted a corrupt CRC")
    return {
        "positive_controls": [item[0] for item in positive],
        "rejected_controls": [item[0] for item in negative],
        "rejected_adapter_controls": ["gzip CRC corruption"],
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("archive", nargs="?", type=Path)
    parser.add_argument("--order", type=int)
    parser.add_argument("--records", type=int)
    parser.add_argument("--expected-sha256")
    opts = parser.parse_args()
    if opts.archive is not None and (opts.order is None or opts.records is None):
        parser.error("checking an archive requires --order and --records")
    # Limit Lean's runtime task pool. The gzip feeder and native checker each run serially.
    os.environ["LEAN_NUM_THREADS"] = "1"
    result = controls(opts.executable)
    if opts.archive is not None:
        result.update(stream_archive(
            opts.executable, opts.archive, opts.order, opts.records, opts.expected_sha256,
        ))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
