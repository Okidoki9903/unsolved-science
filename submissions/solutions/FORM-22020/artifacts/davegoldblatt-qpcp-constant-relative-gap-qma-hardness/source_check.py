"""Guest column: the quantum PCP conjecture

This is a survey. It states quantum PCP (Conjecture 1.3, and the verifier form Conjecture 1.4, equivalent per [AALV09] when the reductions may be quantum) and the NLTS conjecture (Conjecture 4.1) as open. It proves neither, and records only that qPCP implies NLTS. Per p. 6, to the authors' knowledge, allowing quantum reductions is necessary for the equivalence, specifically for showing that Conjecture 1.4 implies Conjecture 1.3.

Input: a k-local Hamiltonian H = sum_{i=1}^m H_i whose absolute promise gap is Gamma = Omega(1/poly), with ground energy either at most a or at least b >= a + Gamma. Task, per Conjecture 1.3 (p. 6): prove or refute that a quantum polynomial-time transformation exists which, with constant nonzero probability, outputs a local H' = sum_{i=1}^{m'} H'_i with gap Gamma' = Omega(m'), so that yes-instances map to ground energy <= a' and no-instances to >= b' >= a' + Gamma'. Equivalently, show that the local Hamiltonian problem with constant relative gap gamma > 0 is QMA-hard under quantum polynomial-time reductions. Success means a construction of such a reduction or a proof that none exists; restating Dinur-style classical gap amplification (Theorem 3.1) does not count.

An NLTS family (Conjecture 4.1, p. 24) does not by itself settle Conjecture 1.3. Such a family is a universal constant c > 0, an integer k and k-local Hamiltonians H^(n) on n particles whose states of average energy less than c above the ground energy are all non-trivial, i.e. not the output of a constant-depth quantum circuit applied to |0^n⟩. The survey shows only one direction: if qPCP holds with relative gap γ, the Hamiltonians produced by the qPCP reduction satisfy NLTS with c = γ. It gives no converse. An NLTS witness is therefore a consequence that any qPCP proof must yield, not a demonstrated route to QMA-hardness with constant relative gap.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://authors.library.caltech.edu/records/2n9h9-4e110/files/1309.7495v1.pdf'
PDF_SHA256 = '770e8095bd0fdbe040c71a1c0b62477fe438d46934c66aa4561a2bafb5caa784'
EVIDENCE = [(6, 'LH problem with a constant relative promise gap'), (24, 'why the NLTS conjecture is implied by the qPCP conjecture')]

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
