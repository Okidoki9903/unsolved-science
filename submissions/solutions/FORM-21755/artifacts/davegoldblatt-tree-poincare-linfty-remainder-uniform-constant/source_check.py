"""NLS ground states on metric trees: existence results and open questions

The authors prove Theorem 1.5 and use it to explain why small-mass ground states may fail to exist. The excerpt states no open question, so none is asserted here.

Reproduce Theorem 1.5 (p. 6): for G equal to the paper's unrooted tree T or rooted tree T_o, and λ1 the constant of the Poincaré inequality (6), show that for every u in H^1(G) the quantity ∫_G |u'|^2 dx − λ1 ∫_G |u|^2 dx is at least C times the square of the L^∞(G) norm of u. Success requires a single constant C > 0 that works for all u in H^1(G) simultaneously.

A proof that gives a positive constant depending on u is rejected: Theorem 1.5 requires one C > 0 independent of u. The authors explain on p. 6 that the uniform bound is what forces a function of given mass, with kinetic integral close to optimal in (6), to have a small L∞ norm. A u-dependent constant does not rule out a near-optimal kinetic term together with a large sup norm.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1905.00655'
PDF_SHA256 = '31704e9a065ce523452d0b4b5ce6871242a4571733c739faeb7166f56b44549c'
EVIDENCE = [(6, 'for some constant C > 0 independent of u'), (6, 'achieving a small kinetic term and a large')]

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
