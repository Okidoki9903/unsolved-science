"""Some open questions in hydrodynamics

Unresolved per the paper (PDF page 12). The paper describes its purpose as pedagogical (PDF page 8). It uses the known boundedness of the kinetic energy at all times and discusses partial bounds involving the gradient of the velocity (PDF pages 12 and 16). Conjecture 5.3 (finite-time blow-up apart from special data such as small data) is conjectural. The broader 'most general conditions' wording of Question 3.1 (PDF page 7) and its Euler version are separate problems.

Settle the problem that PDF page 12 relates Question 3.1 to. Consider the three-dimensional incompressible Navier–Stokes equations on all of R^3 with initial velocity that is divergence free, infinitely differentiable, square integrable and strongly decaying at infinity. Either prove that every such datum has a unique solution that stays smooth for all t >= 0, and hence square integrable with finite kinetic energy at all times, or exhibit one admissible datum whose solution develops a singularity at a finite time T*. Success is a proof covering all admissible data, or one explicit admissible datum with a proof of finite-time blow-up.

A theorem giving global smoothness only for small initial data does not settle the question. Conjecture 5.3 (PDF p.16) itself sets small data aside as a case where regularity is already ensured, so the task concerns data of arbitrary size.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1409.2336'
PDF_SHA256 = '65c46879d39f87622c7b9f9cb3171aebf56e08d3d445dff9d863b1814552d8a3'
EVIDENCE = [(12, 'square integrable and with strong decay properties at infinity'), (16, 'small initial data where the global regularity is ensured')]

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
