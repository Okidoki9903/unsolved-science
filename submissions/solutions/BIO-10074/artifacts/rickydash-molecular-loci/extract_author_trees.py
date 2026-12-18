#!/usr/bin/env python3
"""Extract the original published bootstrap consensus trees, preserving bytes."""

from pathlib import Path
import argparse, hashlib, io, json, tarfile
from extract_focal import EXPECTED_MD5, EXPECTED_SIZE, digest


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--archive",
        type=Path,
        default=root / "Misof_et_al_Supplementary_Archives.tar.gz",
    )
    ap.add_argument("--out", type=Path, default=root / "original_trees")
    a = ap.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    assert (
        a.archive.stat().st_size == EXPECTED_SIZE
        and digest(a.archive, "md5") == EXPECTED_MD5
    )
    manifest = []

    def walk(blob, prefix=""):
        with tarfile.open(fileobj=io.BytesIO(blob), mode="r:*") as sub:
            for member in sub.getmembers():
                if not member.isfile():
                    continue
                raw = sub.extractfile(member).read()
                name = prefix + member.name
                if member.name.endswith((".tar.gz", ".tgz", ".tar")):
                    walk(raw, name + "::")
                elif member.name.endswith((".tre", ".tree", ".nex", ".nwk")):
                    p = a.out / Path(member.name).name
                    p.write_bytes(raw)
                    manifest.append(
                        {
                            "file": p.name,
                            "archive_member": name,
                            "sha256": hashlib.sha256(raw).hexdigest(),
                        }
                    )

    with tarfile.open(a.archive, "r|gz") as outer:
        for m in outer:
            if m.isfile() and m.name == "Supplementary_Archive_13.tar.gz":
                b = outer.extractfile(m).read()
                walk(b)
                break
    assert len(manifest) == 4
    (a.out / "manifest.json").write_text(
        json.dumps(
            {"files": manifest, "archive13_sha256": hashlib.sha256(b).hexdigest()},
            indent=2,
        )
        + "\n"
    )
    print(
        json.dumps(
            {"files": len(manifest), "verified_original_archive_md5": EXPECTED_MD5},
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
