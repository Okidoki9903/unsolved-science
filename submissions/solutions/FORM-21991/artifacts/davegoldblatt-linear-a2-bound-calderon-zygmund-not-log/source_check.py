"""A Simple Proof of the A2 Conjecture

Lerner gives a simpler proof of a theorem already settled by Hytönen. The result is established, not open, and the excerpt poses no residual question.

Reproduce Theorem 1.1 (PDF p. 1): for an L^2 bounded Calderón–Zygmund operator T on R^n and a weight w with ||w||_{A_2}=sup_Q w(Q)w^{-1}(Q)/|Q|^2 finite, prove ||T||_{L^2(w)} ≤ c(n,T)||w||_{A_2}. Success requires a constant depending only on n and T and first-power dependence on the A_2 constant. The paper's route uses the local mean oscillation decomposition into a sparse family (Theorem 2.2, PDF p. 5) instead of Haar shift operators.

A proof yielding ||w||_{A_2} log(1+||w||_{A_2}) for general T, the earlier bound credited to Pérez, Treil and Volberg, is insufficient. It grows faster than linearly in the A_2 constant, whereas Theorem 1.1 demands the first power.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1202.2824'
PDF_SHA256 = '384a87097d7859f059be0595966698f6e121a79b3d9b043ea0f25ebdd10e5af7'
EVIDENCE = [(1, 'a rather simple proof of the A2 conjecture recently'), (1, 'bound for general T by')]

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
