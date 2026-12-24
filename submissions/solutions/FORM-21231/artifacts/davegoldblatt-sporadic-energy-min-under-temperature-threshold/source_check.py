"""Power-Aware Real-Time Scheduling: Models, Open Problems, and Practical Considerations

The source is an abstract that introduces models and suggests two high-level open problems; the supplied pages contain no solution or theorem for either. It also reports the observation (citing its reference [4]) that many previously suggested power-aware schemes that purport to be energy-efficient may actually increase energy consumption over non-power-aware approaches.

Adopt Problem 2 (PDF page 3). The inputs are a sporadic task system τ of tasks τ_i = (C_i, T_i, D_i) (worst-case execution requirement, minimum inter-arrival separation, relative deadline), a scheduling algorithm A, and a temperature threshold T_thresh. The task is to determine the function s named in the problem statement (its definition lies outside the excerpt and must be taken from the source, not guessed) that minimizes energy consumption subject to the constraints that τ is A-schedulable and the CPU temperature never exceeds T_thresh. Success requires both constraints to hold, together with an optimality argument for the energy objective.

A function s that is optimal for Problem 1 (lowest peak temperature) is not thereby a solution: Problem 2 treats temperature only as a threshold and optimizes energy. An s with lower energy whose temperature exceeds T_thresh at any instant, or under which τ stops being A-schedulable, is also rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol10071/DagSemProc.10071.9/DagSemProc.10071.9.pdf'
PDF_SHA256 = '462a0814268390e271f0c5d809ab98f335a5d661c131865b7bc0125d902820dd'
EVIDENCE = [(3, 'A-schedulable and the CPU temperature never'), (3, 'which minimizes peak system temperature subject to')]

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
