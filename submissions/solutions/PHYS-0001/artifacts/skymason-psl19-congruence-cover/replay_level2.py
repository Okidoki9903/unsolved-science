"""Check and optionally replay all 38 orbit-root searches."""
import argparse,json,os,tempfile,subprocess,sys,zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here=Path(__file__).resolve().parent

def run(*argv,**opts):return subprocess.run(argv,cwd=here,check=True,**opts)
def main():
 p=argparse.ArgumentParser()
 p.add_argument('--rerun',action='store_true')
 p.add_argument('--workers',type=int,default=min(4,os.cpu_count() or 1))
 a=p.parse_args()
 claims=json.loads((here/'level2-summary.json').read_text())
 label=(here/'level2-incidences.txt').read_bytes()
 m=int(label.splitlines()[0])
 assert m==361 and claims['physical_qubits']==19*(19*(19**2-1)//2)*19**3
 assert claims['minimum_logical_qubits']==3*claims['physical_qubits']//19
 with tempfile.TemporaryDirectory() as d:
  temp=Path(d)
  with zipfile.ZipFile(here/'level2-receipts.zip') as z:
   assert set(z.namelist())==set(t['file'] for t in claims['tasks'])
   for t in claims['tasks']:
    f=t['file']
    assert Path(f).name==f and f.endswith('.log')
    (temp/f).write_bytes(z.read(f))
  expected={}
  for solver in ('fast','parity'):
   paths=[str(temp/t['file']) for t in claims['tasks'] if t['solver']==solver]
   raw=run(sys.executable,str(here/'level2-check-certificates.py'),str(here/'level2-incidences.txt'),*paths,capture_output=True,text=True).stdout
   expected[solver]=[json.loads(s) for s in raw.splitlines()]
  assert expected==claims['recomputed_receipts']
  if a.rerun:
   for solver in ('fast','parity'):
    run('c++','-O3','-std=c++20',str(here/f'level2-{solver}.cpp'),'-o',str(temp/solver))
   def task(t):
    expected=(temp/t['file']).read_bytes()
    result=run(str(temp/t['solver']),*(str(t[k]) for k in ('sector','cap','first','last')), '8',input=label,capture_output=True,env={**os.environ,'CSS_CERTS':'1'}).stdout
    assert result==expected,t
   with ThreadPoolExecutor(max_workers=a.workers) as pool:list(pool.map(task,claims['tasks']))
  print(json.dumps({k:claims[k] for k in ('physical_qubits','minimum_logical_qubits','distance_lower_bound','independent_distance_lower_bound','recomputed_receipts')},indent=2))
if __name__=='__main__':main()
