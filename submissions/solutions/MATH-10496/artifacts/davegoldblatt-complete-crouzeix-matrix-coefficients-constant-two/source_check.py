"""Crouzeix's conjecture (Shanmu Jin using GPT-5.6 Sol, 2026. Subsequent independent proof by Emiel...

The preprint claims the full finite-dimensional matrix-coefficient inequality for polynomials, with sharpness only in the uniform sense. The excerpt does not treat infinite-dimensional operators or non-polynomial functions, and it shows no peer review or independent verification of the claim.

Attribute to the OpenAI preprint of September 26, 2026, Theorem 1.1. The setting is: for all positive integers n and m, every A in M_n(C), every degree d, and every polynomial P(z) = sum of B_k z^k with B_k in M_m(C), where P[A] = sum of A^k ⊗ B_k. The claim is ||P[A]|| ≤ 2 max over z in W(A) of ||P(z)||, and the constant 2 cannot be lowered uniformly over n, m and d. Scalar Crouzeix is the case m = 1. Success requires the bound uniform in m, including matrices whose numerical range is a point or a segment.

Theorem 1.1 explicitly covers matrices whose numerical range is a point or a line segment, which are compact convex sets with empty interior (abstract and p.1). Theorem 3.2 alone does not give (1.1). It bounds ||F[A]|| by 2 only when ||F|| ≤ 1 on the boundary of an analytic convex domain Ω containing W(A), not on W(A) itself. Reaching the maximum over W(A) requires Section 4's construction of such enclosing domains, including for compact convex sets with empty interior, and shrinking them to W(A). A proof restricted to numerical ranges with nonempty interior is therefore insufficient. So is an argument valid only for m = 1, because noncommuting coefficient matrices mean a scalar proof need not survive matrix amplification.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026/paper.pdf'
PDF_SHA256 = 'd9aa4ef2dccb1f044fdf78afd7a4c93f64e71bd60e53d0f0460329596f199bb6'
EVIDENCE = [(1, 'complete Crouzeix conjecture asks whether the constant two holds uniformly'), (8, 'even for compact convex sets with empty interior')]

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
