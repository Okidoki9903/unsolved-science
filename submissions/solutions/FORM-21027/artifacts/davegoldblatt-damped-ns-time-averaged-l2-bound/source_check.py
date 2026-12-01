"""A study on turbulence and open problems for a damped Navier–Stokes equation

Proved by the authors: existence of weak solutions with energy inequality (2.1), the time-averaged bound (2.10), and the two-sided dissipation estimate of Theorem 2 under hypotheses (3.1), (3.2), (3.5) that the excerpt does not show. The abstract's closing remarks on the validity of the turbulence theory are not stated as precise problems here.

Reproduce Proposition 2.1 (PDF p.6). Take the damped incompressible Navier–Stokes system (1.7) on R^3 with viscosity nu>0, damping beta>0, divergence-free u0 in L^2, and divergence-free time-independent f in L^2 ∩ Ḣ^{-1}. Show that every weak solution in L^∞_loc([0,∞),L^2) ∩ L^2_loc([0,∞),Ḣ^1) obeying the energy inequality (2.1) satisfies limsup_{T→∞} (1/T)∫_0^T ||u(t)||_{L^2}^2 dt ≤ ||f||_{Ḣ^{-1}}^2/(nu·beta). Success is a derivation from (2.1) and the Ḣ^{-1}–Ḣ^1 duality alone.

The undamped case beta=0 is outside the statement. The right-hand side ||f||_{Ḣ^{-1}}^2/(nu·beta) is undefined there, and the term 2·beta·∫||u||_{L^2}^2 in the energy inequality (2.1), which is the quantity the proof of (2.10) bounds, vanishes. Proposition 2.1 is stated within the framework of Theorem 1, which assumes 0<beta.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2304.03134'
PDF_SHA256 = '61251301ebfe52a1545ae5d6cedfd0bf1fbe552315473f563d5377a90182279f'
EVIDENCE = [(6, 'the characteristic velocity U given in'), (4, 'be a divergence free and time independent external force')]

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
