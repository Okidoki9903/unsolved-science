"""Check the input bytes recorded during the all-order cut-path calculation."""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
MIDDLE = HERE / "middle"
# Inclusive line numbers with CRLF in the original Windows run.
CRLF_LINES = {
    "FOUR-WAY.md": [(13, 13)],
    "index.json": [(1, 1466)],
    "Join.cs": [(1, 8), (13, 167), (169, 204), (241, 243), (294, 294), (356, 356), (365, 365)],
    "literal_witness.py": [],
    "README.md": [(7, 8)],
    "receipt.json": [(1, 150)],
    "recorded.py": [(11, 11), (51, 52)],
    "run.py": [(18, 18), (120, 120)],
}
RECEIPT_HASH = "db60e03da0115516b1620b4351cb6f68c8ae4b81db47d17da2a8b6644d27c396"

def check_original(name, wanted):
    lines = (MIDDLE / name).read_bytes().replace(b"\r\n", b"\n").splitlines(keepends=True)
    for first, last in CRLF_LINES[name]:
        for index in range(first - 1, last):
            lines[index] = lines[index].replace(b"\n", b"\r\n")
    if sha256(b"".join(lines)).hexdigest() != wanted:
        raise ValueError(f"Frozen source differs: {name}")


def check_dependency(path, wanted):
    data = path.read_bytes()
    lf = data.replace(b"\r\n", b"\n")
    if all(sha256(candidate).hexdigest() != wanted for candidate in (data, lf, lf.replace(b"\n", b"\r\n"))):
        raise ValueError(f"Dependency differs: {path.name}")


def main():
    check_original("receipt.json", RECEIPT_HASH)
    receipt = json.loads((MIDDLE / "receipt.json").read_text(encoding="utf-8"))
    files = receipt["sha256_files"]
    for name, wanted in files.items():
        check_original(name, wanted)
    bundle = "".join(f"{name} {digest}\n" for name, digest in sorted(files.items()))
    if sha256(bundle.encode()).hexdigest() != receipt["sha256_bundle"]:
        raise ValueError("Bundle digest differs")
    for field, directory in (("sha256_existing_inputs", HERE.parent.parent), ("sha256_supplement_inputs", HERE / "supplement")):
        for name, wanted in receipt[field].items():
            check_dependency(directory / name, wanted)
    print(f"Verified receipt, {len(files)} frozen files and {len(receipt['sha256_existing_inputs']) + len(receipt['sha256_supplement_inputs'])} earlier inputs.")


if __name__ == "__main__":
    main()
