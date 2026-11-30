"""On meromorphic solutions of certain Fermat-type difference and analogues equations concerning open problems

The authors prove the Riccati-generated representation for (1.5), and analogously for (1.6) and (2.1), and claim answers to Liu–Yang's Open problems 1 and 2. Those problems concern equations (3.1) and (3.2), which the excerpt does not show, so nothing here should be posed as still open.

Reproduce Theorem 2.1 (PDF p.4) for equation (1.5). Let c be a non-zero complex number and f a non-constant meromorphic function on C, of any order, with f(z)^2+f(z+c)^2=1. Show that f=2ω/(1+ω^2) for a non-constant meromorphic ω satisfying either ω(z+c)=(1+ω(z))/(1−ω(z)) or ω(z+c)=(1−ω(z))/(1+ω(z)). Success is the derivation of this form from Propositions B and C, plus a check that each Riccati relation gives f(z+c)=(1−ω^2)/(1+ω^2).

Taking ω(z)=z, which Proposition B allows as an arbitrary meromorphic parameter, gives f(z)=2z/(1+z^2). This fails equation (1.5) because f(z) and f(z+c) both tend to 0 as z→∞. The correct formulation rejects it since ω(z+c)=z+c satisfies neither Riccati relation.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2502.02940'
PDF_SHA256 = 'abbd522552d2897b37dedf5fe2734c1c3752553381d3bc3c61f3c113eca7c3a1'
EVIDENCE = [(4, 'meromorphic function satisfying the Riccati type equations either'), (3, 'meromorphic solutions with any order of the equations')]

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
