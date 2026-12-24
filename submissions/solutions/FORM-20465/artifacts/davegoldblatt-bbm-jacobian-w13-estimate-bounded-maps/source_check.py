"""On an open problem for Jacobians raised by Bourgain, Brezis and Mironescu

Established: estimate (5) under (H0)+(H1) (Theorem 1.2), proved using the curve inequality of Theorem 1.3 and the approximation of Theorem 2.1. The excerpt does not settle the estimate without (H1): Remark 1(b) addresses this but is not included, and the paper does not say the case is open.

Reproduction task: on the unit ball B^3, let u_ε satisfy the paper's standing hypothesis (H0), with constant M0, and also (H1): ‖u_ε‖_{L∞(B^3)} ≤ M1. For every compact K ⊂ B^3, prove that for ε sufficiently small |∫_{B^3} J u_ε ∧ φ| ≤ C(K, M1) M0 ‖φ‖_{W^{1,3}(B^3)} for all φ ∈ C_0^∞(K; Λ^1 R^3). The constant C(K, M1) may depend only on K and M1, not on ε or M0 (Theorem 1.2). Whether (H1) is needed is discussed in Remark 1(b), which is not in the excerpt. This task does not ask for its removal.

A bound controlling ∫ J u_ε ∧ φ by the sup norm of φ alone, uniformly in ε, is wrong: the paper notes estimate (3) fails at α = 0, so the Jacobian has no uniform L1 bound. A proof that implicitly yields such a bound must contain an error. A constant that grows with M0 beyond the linear factor M0 also fails the stated uniformity.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/S1631-073X(03)00367-4.pdf'
PDF_SHA256 = 'aa60fafcde605be7d4eaf0060fc18474e31ce814527aaf579d6a4757ba30eed9'
EVIDENCE = [(2, 'is no estimate (uniform in ε) for the Jacobian in L1'), (2, 'under the additional assumption that uε is bounded in')]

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
