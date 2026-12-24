"""Some open questions in real algebraic geometry

Established: a positive answer for n=1, and for orientable X the closure of regular maps is either everything or exactly the even-degree maps. Open: which alternative holds for odd n≥3, and the non-orientable case.

Address Question 2. Let X be a compact connected nonsingular real algebraic variety of odd dimension n≥3. Decide whether the regular maps from X to the unit n-sphere are dense in the space of smooth maps with the smooth topology. Success is a proof of density for all such X, or a specific X with a smooth map that is not a limit of regular maps.

For orientable X, showing that every even-degree map is approximable settles nothing, since both branches of the known dichotomy already contain those maps. The deciding test is whether some regular map from X to the n-sphere has odd topological degree, which rules out the even-degree branch; non-orientable X is not covered by the dichotomy at all.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.revistaproyecciones.cl/index.php/proyecciones/article/download/5278/4006'
PDF_SHA256 = '9a47203cd4ff34b3eb4f07042a5385885c0091dcaebafbdb8e3147167b03b667'
EVIDENCE = [(3, 'The answer is known to be positive for'), (3, 'is the topological degree of')]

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
