"""A hierarchical renormalization model: some properties and open questions

Proved: the characterisation of the critical regime (Theorem 1, Collet et al.) and E(m^{X_n}) → 1 (Theorem 2). The n^{-2} asymptotic is conjectural; its constant is read here from broken typesetting in the excerpt and is consistent with Conjectures 2 and 3 (geometric conditional mean m/(m−1)).

Following Conjecture 1 (PDF p.3), fix an integer m ≥ 2 and a Z+-valued X0 that is not almost surely constant, with (m−1)E(X0 m^{X0}) = E(m^{X0}) < ∞. Define X_{n+1} = (X_n^{(1)} + … + X_n^{(m)} − 1)^+ from independent copies of X_n. Prove or refute that n²·P(X_n ≠ 0) → 4/(m−1)² as n → ∞. Success requires the exact constant. Because the authors note that additional integrability conditions, such as E(X0³ m^{X0}) < ∞ in their Theorem 3, may be necessary for the conjecture to hold, a proof may assume such a condition if it is stated explicitly. A refutation must exhibit a law of X0 satisfying the criticality condition, together with any integrability condition the claimed failure relies on.

Theorem 2 gives only E(m^{X_n}) → 1, hence P(X_n ≠ 0) → 0 with no rate; re-deriving this does not count. A two-sided bound of order n^{-2} that does not identify the constant 4/(m−1)² is a partial result. A counterexample whose X0 violates the criticality condition (m−1)E(X0 m^{X0}) = E(m^{X0}) < ∞ falls outside the conjecture (Theorem 1 places such laws in the regimes F∞ > 0 or outside the critical case).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1705.04787'
PDF_SHA256 = '616cefe3bbbd7ca6b52ea34b649d22b072c030f10837a313cd0f967ac81ef929'
EVIDENCE = [(3, 'a general asymptotic picture described by the following two conjectures'), (4, 'Possibly some additional integrability conditions')]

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
