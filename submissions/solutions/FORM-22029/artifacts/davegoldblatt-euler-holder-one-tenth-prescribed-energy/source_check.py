"""Dissipative Euler flows and Onsager's conjecture

Proved: existence for every θ<1/10 with prescribed smooth positive energy, via the iteration of Proposition 2.2. The paper calls this a first result toward part (b) of Onsager's conjecture (θ<1/3) and does not establish that range; the excerpt does not address later status.

Reproduce Theorem 1.1 (p.2): given a smooth positive e:[0,1]→R and any θ<1/10, construct (v,p) continuous on T^3×[0,1] that solves the incompressible Euler equations in the weak sense (3), satisfies the Hölder condition (4) with exponent θ, and has ∫_{T^3}|v(x,t)|² dx = e(t) for all t in [0,1]. Success requires all three properties at once, with the energy identity exact for every t. Exponents from 1/10 up to 1/3 are the residual range this theorem does not cover.

The earlier weak solutions violating energy conservation (2), cited on p.2, are insufficient because they are not continuous. Theorem 1.1 requires (v,p) ∈ C(T^3×[0,1]) with v satisfying the Hölder condition (4) for the given θ < 1/10. A construction that only shows energy is not conserved, without matching the prescribed e(t) at every t ∈ [0,1], also fails the stated criterion.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1205.3626'
PDF_SHA256 = '23f1bdbbf8c8efc59cc9b927c7ab049867f067db064eef3a5db505e2c501a35c'
EVIDENCE = [(2, 'solves the incompressible Euler equations in the sense'), (2, 'the solutions constructed in these papers are not')]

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
