"""Open problems on the relation between additive and multiplicative structure

The paper poses Problem 5 as open and, per the excerpt, has examples only with prime conductor. It establishes nothing for composite conductor.

Decide whether there exists a tamely ramified cyclic number field K of degree l over Q with composite conductor m such that some unit of K has Galois conjugates forming an integral normal basis of K over Q (Problem 5, PDF page 3). Success is an explicit field and unit with verification that the conjugates form a Z-basis of the ring of integers, or a proof that no such field exists. The degree symbol is garbled in the excerpt, so any restriction on l must be taken from the paper.

A field of prime conductor with a unit-generated integral normal basis does not answer the question, because the source says all fields in its existing list already have prime conductor. A unit whose conjugates form only a field basis of K over Q, not a basis of the ring of integers, is also rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.us.edu.pl/index.php/AMSIL/article/download/14105/10827'
PDF_SHA256 = '322a7cd87d1a45e8a752be71d90c41874149f4b31a3d9f5c7f31d9ade44f6101'
EVIDENCE = [(3, 'conductors of all fields in the list above are prime'), (3, 'with composite conductor m and with integral normal')]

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
