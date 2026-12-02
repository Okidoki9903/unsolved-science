"""Homological stability for Hurwitz spaces and the Cohen-Lenstra conjecture over function fields

Shown in the excerpt: the criterion for an orbit to be defined over F_q, and the authors' reduction of the unique-orbit claim to Lemma 8.9 via the Tate module. Stated as proved in the abstract: the positive-fraction theorem for ℓ > 2 and q > Q(A). Cited, not proved here: the big-monodromy theorem (monodromy image equal to Sp(V) for large g and ℓ ≠ 2), Yu's unpublished result with other proofs by Achter–Pries and Hall. Reported for ℓ = 2: the monodromy group is smaller. The proof of Lemma 8.9 is not in the excerpt. No residual open problem is stated, so the task is reproduction of a proved step.

Reproduce the claim on PDF page 43. Setting (PDF pages 42–43): ℓ is an odd prime, A a finite abelian ℓ-group with ℓ^k A = 0, and V the ℓ^k-torsion of the Jacobian. V carries the Weil pairing ⟨·,·⟩ into Z/ℓ^k Z(1), and GSp_m(V) denotes the automorphisms that multiply the pairing by m. Take as given the cited big-monodromy input (Yu [51]; also Achter–Pries, Hall): for large enough g the monodromy image is Sp(V). Then geometric components correspond to Sp(V)-orbits on Sur(V, A), and an orbit O is defined over F_q iff the stabilizer in GSp(V) of some (equivalently every) x ∈ O has nontrivial intersection with GSp_q(V). Show that for sufficiently large n exactly one Sp(V)-orbit on Sur(V, A) is defined over F_q. The paper's route: with T the full Tate module of the Jacobian, pullback along T → V identifies Sur(V, A) with Sur(T, A). GSp_q(T) → GSp_q(V) is surjective by smoothness. The claim then follows from Lemma 8.9, a statement about a finite free Z_ℓ-module of rank 2g with a perfect pairing. The full statement of Lemma 8.9 is not in the excerpt, so success means proving the unique-orbit claim itself, not an unspecified substitute lemma.

The case ℓ = 2 must be rejected. The source notes that the monodromy group is then strictly smaller than Sp(V), so components no longer correspond to Sp(V)-orbits and the unique-orbit count is not justified by this argument.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0912.0325'
PDF_SHA256 = '4adef21f11f95d2de29e98ddeb4368d1350f92328ea5b5869f8c212f499a771c'
EVIDENCE = [(43, 'We claim that, for sufficiently large n, there is a unique'), (43, 'the monodromy group is in')]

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
