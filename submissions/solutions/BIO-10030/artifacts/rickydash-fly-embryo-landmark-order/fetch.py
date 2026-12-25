"""Verify the authors' Figshare archive and preserve the 37 source members used here."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import argparse
import shutil
import zipfile

URL="https://ndownloader.figshare.com/files/3420020"
SHA="a9f434da4ecb98ec4078c0e61a6194f9fae3e8fcb6cc9401d2d95cdefac378da"
ROOT="DryadSubmission10-12-15/"
EVENTS=("clypeolabrum_ventral_lobe_even","heart-shaped_midgut")
META="OxygenExperimentDatesAndPositions.csv"


def extract(raw,dest):
    with raw.open("rb") as source:
        from hashlib import file_digest
        if file_digest(source,"sha256").hexdigest()!=SHA:
            raise ValueError("Full source file does not match the pinned public release")
    with zipfile.ZipFile(raw) as source:
        fields=[ROOT+META]
        for event in EVENTS:
            prefix=ROOT+event+"/TimeLapseCorrections_trial15_"
            files=[n for n in source.namelist() if n.startswith(prefix) and n.endswith(".txt")]
            if len(files)!=18:raise ValueError(f"Expected 18 conditions for {event}")
            fields.extend(files)
        dest.parent.mkdir(parents=True,exist_ok=True)
        with zipfile.ZipFile(dest,"w",compression=zipfile.ZIP_STORED) as z:
            for name in sorted(fields):
                meta=zipfile.ZipInfo(name, date_time=(1980,1,1,0,0,0))
                meta.create_system=3
                meta.external_attr=0o100644<<16
                z.writestr(meta,source.read(name))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--original",type=Path)
    args=p.parse_args()
    if args.original:extract(args.original,args.output)
    else:
        with TemporaryDirectory() as temp:
            raw=Path(temp)/"original.zip"
            with urlopen(URL,timeout=120) as r,raw.open("wb") as f:shutil.copyfileobj(r,f)
            extract(raw,args.output)
    print(sha256(args.output.read_bytes()).hexdigest(),args.output)
