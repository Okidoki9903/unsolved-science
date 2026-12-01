"""Extract Cα coordinates and deposited conformer weights for a small PED benchmark."""
import argparse, hashlib, io, json, subprocess, tarfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
TARGETS={1:'Sic1',23:'Sic1',3:'synuclein',24:'synuclein',4:'p27',17:'tau',22:'enhancer'}
MOD={'SPO':'SER','HID':'HIS','TPO':'THR','SEP':'SER','PTR':'TYR'}
BASE='https://deposition.proteinensemble.org/v1/entries'
def extract(args):
    entry,ens,cache=args
    name=f'PED{entry:05d}e{ens:03d}'
    url=f'{BASE}/PED{entry:05d}/ensembles/e{ens:03d}/download-all-data/'
    f=cache/(name+'.tar.gz')
    if not f.exists():
        subprocess.run(['curl','-fsSL','--max-time','180','--retry','2',url,'-o',str(f)+'.part'],check=True)
        Path(str(f)+'.part').replace(f)
    digest=hashlib.sha256(f.read_bytes()).hexdigest()
    with tarfile.open(f) as outer:
        weights=np.atleast_2d(np.loadtxt(outer.extractfile('weights.tsv')))[:,1]
        with tarfile.open(fileobj=io.BytesIO(outer.extractfile('ensemble.tar.gz').read())) as inner:
            coords=[]; labels=[]; model=[]; seq=[]
            for member in inner.getmembers():
                if not member.name.endswith('.pdb'): continue
                for raw in inner.extractfile(member):
                    line=raw.decode('ascii')
                    if line.startswith(('ATOM  ','HETATM')) and line[12:16].strip()=='CA' and line[16] in ' A':
                        model.append([float(line[i:i+8]) for i in (30,38,46)])
                        seq.append((line[21],line[22:27].strip(),line[17:20]))
                    if line.startswith(('ENDMDL','END')) and model:
                        if not labels:labels=seq
                        if labels!=seq:raise ValueError((name,'unequal topology'))
                        coords.append(model);model=[];seq=[]
                if model:raise ValueError((name,'unfinished model'))
    assert len(set(row[0] for row in labels))==1 and len(coords)==len(weights)
    arr=np.array(coords)
    assert np.all(np.diff([int(row[1]) for row in labels])==1)
    assert np.isfinite(arr).all() and (weights>=0).all() and abs(weights.sum()-1)<.02
    np.savez_compressed(cache/(name+'.npz'),xyz=arr,weights=weights/weights.sum(),seq=[MOD.get(r[2],r[2]) for r in labels],resid=[int(r[1]) for r in labels])
    print(name,arr.shape,flush=True)
    return dict(name=name,url=url,sha256=digest,shape=list(arr.shape))
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('cache',type=Path);a=parser.parse_args()
    a.cache.mkdir(exist_ok=True,parents=True)
    for filename in ('source-manifest.json','replication-manifest.json'):
        expected=json.loads((HERE/filename).read_text())
        tasks=[(int(r['name'][3:8]),int(r['name'][-3:]),a.cache) for r in expected]
        with ThreadPoolExecutor(5) as pool:
            actual=list(pool.map(extract,tasks))
        if actual!=expected:
            raise ValueError(f'PED source bytes or topology changed in {filename}')
