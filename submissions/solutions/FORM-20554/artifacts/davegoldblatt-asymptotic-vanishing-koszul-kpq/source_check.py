"""Syzygies of projective varieties of large degree: recent progress and open problems

The source records the q = 2 case (via Theorem F), the Veronese q = n case, and Raicu's reduction to projective space. Vanishing in the stated range for general q is conjectural.

In the setting of Theorem 1.8 (a smooth projective variety X of dimension n, embedding line bundles L_d determined by data A and P, and a twisting divisor B), fix q with 2 <= q <= n. Prove Conjecture 1.10 (p. 8): there is a constant C_3 depending only on X, A, B and P such that K_{p,q}(X,B;L_d) = 0 for all p <= C_3·d^(q-1) and all sufficiently large d. By Raicu's reduction cited on that page, it suffices to treat X = P^n. Success is a proof for some q not already covered, or a refutation showing nonvanishing for p <= epsilon·d^(q-1) for every epsilon > 0 along arbitrarily large d.

Proving the vanishing only for q = 2, or only for q = n on Veronese embeddings, does not count. The source says q = 2 essentially follows from Theorem F and that q = n is verified for Veronese embeddings in Example 2.4. The constant C_3 must also be independent of d and p, not chosen degree by degree.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1605.07477'
PDF_SHA256 = '42c90dddb868deb919d789a68a1a3d6d7418e07132f4782caab7058c283229fa'
EVIDENCE = [(8, 'the main open problem concerning the rough asymptotics'), (8, 'implies its truth for arbitrary varieties')]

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
