"""Some open problems on Banach spaces

The source poses Problem 1.1 as open and proves nothing about it. It only records that 2-Daugavet excludes an unconditional basis and that the Daugavet property forces a copy of ℓ1.

Decide whether the James space J admits an equivalent norm in which every finite rank operator T: J→J satisfies ‖Id+T‖² ≥ 1+‖T‖² (Problem 1.1, PDF page 1). Success is either an explicit equivalent norm with a proof of the inequality for all finite rank T, or a proof that no equivalent norm works. The source says the only way to a negative answer is to find a new isomorphic consequence; the excerpt breaks off before finishing the phrase, and context indicates a consequence of the 2-Daugavet property.

Aiming for the stronger identity ‖Id+T‖ = 1+‖T‖ in a renorming of J is ruled out: the source notes that the Daugavet property forces an isomorphic copy of ℓ1, so J has it in no equivalent norm. A positive answer would therefore make J a space with the 2-Daugavet property that has the Daugavet property under no equivalent norm, whereas every known 2-Daugavet example has the Daugavet property in its original norm or after a renorming.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.30970/ms.38.2.203-211'
PDF_SHA256 = '76d4a40d6b801886cc2368b30a73c90d8505503569c49f4b06e6689707d6a03b'
EVIDENCE = [(1, 'Is it true that the James space J'), (1, 'Daugavet property contains a isomorphic copy of')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
