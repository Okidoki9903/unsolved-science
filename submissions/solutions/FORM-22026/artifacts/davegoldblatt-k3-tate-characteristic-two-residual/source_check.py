"""The Tate conjecture for K3 surfaces in odd characteristic

Proved: Theorem 1 (characteristic ≠ 2), the étale period map over Z[2^{-1}] (Theorem 5), and quasi-projectivity and irreducibility for p>2 (Corollary 6). Characteristic 2 is left as a question in this 2014 text; the excerpt does not speak to its later status.

Scoped residual task, per 'Further remarks' (p.4): for a K3 surface X over a finitely generated field k of characteristic 2 and a prime ℓ invertible in k, decide whether the ℓ-adic Chern class map from Pic(X)⊗Q_ℓ to the Galois invariants of H²_ét(X_{k^sep}, Q_ℓ(1)) is an isomorphism. Success is a proof valid at p=2. The paper names the obstacle as the lack of a good theory of integral models of orthogonal Shimura varieties over 2-adic rings of integers. Reproducing Theorem 1 for characteristic ≠ 2 is a separate, already-proved target.

An argument that runs through the étale period map of Theorem 5 is insufficient, because that map and the regular model S(L_d) are constructed over Z[2^{-1}] and carry no information on the fibre at 2. A proof covering only finite fields of characteristic at least 5 merely repeats a case listed as already known on p.1.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1301.6326'
PDF_SHA256 = '59cb094351b9ac3b882af3afb7effb88e6fc91dcb3c2ebe19bd662a0c14ca8b4'
EVIDENCE = [(4, 'remains the question of extending these results to characteristic'), (1, 'K3 surface over a finitely generated field k of characteristic')]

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
