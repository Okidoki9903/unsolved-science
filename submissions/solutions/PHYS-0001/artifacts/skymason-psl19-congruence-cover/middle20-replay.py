"""Validate the archived coverage receipt, or reproduce and check the entire cutoff-20 run."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,hashlib,json,os,re,subprocess,sys,tempfile
P=Path(__file__).resolve().parent

def root_rows(text):
 return [l for l in text.splitlines() if l.startswith('root ')]
def check(rows):
 assert len(rows)==19
 for i,l in enumerate(rows):
  s=l.split()
  assert s[0]=='root' and int(s[1])==i and s[-2:]==['status','EXHAUSTED']
def main():
 p=argparse.ArgumentParser()
 p.add_argument('--rerun',action='store_true')
 p.add_argument('--workers',type=int,default=min(8,os.cpu_count() or 1))
 o=p.parse_args()
 r=json.loads((P/'middle20-receipts.json').read_text())
 pairs={(t['sector'],t['orbit']) for t in r['tasks']}
 assert len(r['tasks'])==40 and pairs=={(k,j) for k in range(2) for j in range(20)}
 for t in r['tasks']:check(t['root_receipts'])
 for sector,v in enumerate(r['independent_certificate_check']):
  grouped=[l.split() for t in r['tasks'] if t['sector']==sector for l in t['root_receipts']]
  assert v['sector']==sector and v['roots']==len(grouped)==380
  assert v['nodes']==sum(int(l[3]) for l in grouped)
  assert v['verified_certificates']==sum(int(l[5]) for l in grouped)
 if o.rerun:
  with tempfile.TemporaryDirectory() as d:
   d=Path(d)
   exe=d/'search'
   subprocess.run(['c++','-O3','-std=c++20',str(P/'middle-fast.cpp'),'-o',str(exe)],check=True)
   inp=(P/'level2-incidences.txt').read_bytes()
   def go(t):
    s,j=t['sector'],t['orbit']
    f=d/f'middle-fast-s{s}-orbit{j}-cap20.log'
    with f.open('wb') as z:
     subprocess.run([str(exe),str(s),'20','0','18','8',str(j)],input=inp,stdout=z,check=True,env={**os.environ,'CSS_CERTS':'1'})
    assert hashlib.sha256(f.read_bytes()).hexdigest()==t['sha256'],(s,j)
    assert root_rows(f.read_text())==t['root_receipts']
    return f
   with ThreadPoolExecutor(max_workers=o.workers) as pool:files=list(pool.map(go,r['tasks']))
   v=subprocess.check_output([sys.executable,str(P/'middle-check-certificates.py'),str(P/'level2-incidences.txt'),*map(str,files)],text=True)
   assert [json.loads(s) for s in v.splitlines()]==r['independent_certificate_check']
 print(json.dumps(r['independent_certificate_check'],indent=2))
if __name__=='__main__':main()
