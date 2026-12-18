"""Perspective and open problems on birational properties and singularities of moduli scheme of sheaves on surfaces

The survey recalls the local model (1) from the literature and notes that the Kodaira dimension of M(c2) can be read off when M(c2) is projective (e.g. c2 odd) with only canonical singularities. Canonicity of all singular points is posed as open (Problem 1.4), and evaluating higher-order terms is a separate open Problem 2.1.

Problem 1.4 (p. 2): let X be a minimal complex projective smooth surface with Kodaira dimension 1, elliptic over P^1 as in the paper's Section 1 setting, with c1 = 0 and H a v-suitable ample line bundle; let M(c2) be the coarse moduli scheme of rank-two H-stable sheaves with these Chern classes. Determine whether every singular point E of M(c2) is a canonical singularity. By formula (1) each such point has completed local ring C[[t_1..t_{D+b}]]/(F_1..F_b), with b = dim Hom(E,E(K_X))° nonzero and each F_i starting in degree two. Success is a proof covering all singular points, or one explicit E shown to be non-canonical.

An argument that inspects only the quadratic parts of F_1..F_b is insufficient: p. 3, citing Theorem 1.7, says second-order terms alone may fail to decide canonicity, which is why Problem 2.1 separately asks for third-order methods. Showing canonicity for only one of the three generic-fibre types (e.g. Case I) also leaves the 'all singularities' question open.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2404.05549'
PDF_SHA256 = '5a2ef98ac01adae39aa9aa5f8d239064f10e943079dd25b4df3e1b6f0127aa4f'
EVIDENCE = [(2, 'is a power series starting from degree-two terms'), (3, 'may not be known from the second-order terms alone')]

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
