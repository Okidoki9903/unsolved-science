"""A variational approach to the Yau–Tian–Donaldson conjecture

The authors prove Theorems A–D for smooth X in the twisted/log Fano setting. Page 5 attributes singular log Fano pairs to Li–Tian–Wang and infinite automorphism groups to Li. The excerpt poses no open problem.

Reproduce Theorem B (p. 2): let X be a smooth projective variety and ∆ an effective Q-divisor with (X,∆) klt and −(K_X+∆) ample. Prove the equivalence of (i) c1(X,∆) contains a unique ∆-twisted Kähler–Einstein current; (ii) c1(X,∆) contains such a current and Aut(X,∆) is finite; (iii) (X,∆) is uniformly log K-stable. Success is all three equivalences under exactly these hypotheses, presented as a proved result rather than an open question.

A log Fano manifold that carries a ∆-twisted Kähler–Einstein current but has infinite Aut(X,∆) fails (ii), so by the equivalence it also fails (i) and (iii). A formulation equating mere existence with uniform K-stability is therefore wrong; p. 5 says this case needs uniform K-stability relative to reductive subgroups ([Li19]).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1509.04561'
PDF_SHA256 = '6973d1df47b527ce9c27e2496d8bd91b949c8e28b4123c2f708e45ccc6836b00'
EVIDENCE = [(2, 'X is a smooth projective variety and'), (5, 'the log Fano pair in question has finite automorphism group')]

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
