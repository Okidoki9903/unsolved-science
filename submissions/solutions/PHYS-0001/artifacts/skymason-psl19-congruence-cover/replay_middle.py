"""Check the rank and search certificates. Use --rerun for complete support enumeration."""
import argparse,json,os,pathlib,re,subprocess,sys,tempfile,zipfile
from concurrent.futures import ThreadPoolExecutor
here=pathlib.Path(__file__).resolve().parent
def run(*a,**kw):return subprocess.run(a,cwd=here,check=True,**kw)
def read_lines(p):return [json.loads(l) for l in p.splitlines()]
def main():
 p=argparse.ArgumentParser();p.add_argument('--rerun',action='store_true');p.add_argument('--rerun-base20',action='store_true');p.add_argument('--workers',type=int,default=min(6,os.cpu_count() or 1))
 op=p.parse_args()
 s=json.loads((here/'middle-summary.json').read_text())
 labels=here/'level2-incidences.txt'
 out=run(sys.executable,str(here/'middle-rank-affine.py'),str(labels),capture_output=True,text=True)
 assert read_lines(out.stdout)==s['ranks_by_hyperplane']
 out=run(sys.executable,str(here/'middle-rank-direct.py'),str(labels),capture_output=True,text=True)
 assert read_lines(out.stdout)==s['middle_direct_rank']
 with tempfile.TemporaryDirectory() as d:
  d=pathlib.Path(d)
  for arc,expected in s['archives'].items():
   with zipfile.ZipFile(here/arc) as z:
    assert set(z.namelist())==set(expected)
    for q in expected:
     assert re.fullmatch(r'middle-(fast|parity)-s[01]-orbit([0-9]|1[0-9])-cap\d+.log',q)
     (d/q).write_bytes(z.read(q))
  for sol in ('fast','parity'):
   tasks=[t for t in s['tasks'] if t['solver']==sol]
   assert sorted((t['sector'],t['orbit']) for t in tasks)==[(x,o) for x in (0,1) for o in range(20)]
   for t in tasks:
    text=(d/t['file']).read_text()
    b=[i.split() for i in text.splitlines() if i.startswith('root ')]
    assert [int(l[1]) for l in b]==list(range(19)) and all(l[-1]=='EXHAUSTED' for l in b)
   o=run(sys.executable,str(here/'middle-check-certificates.py'),str(labels),*(str(d/t['file']) for t in tasks),capture_output=True,text=True)
   assert read_lines(o.stdout)==s['middle_distance_receipts'][sol]
  if op.rerun:
   for sol in ('fast','parity'):
    run('c++','-std=c++20','-O3',str(here/f'middle-{sol}.cpp'),'-o',str(d/sol))
   def task(t):
    ans=run(str(d/t['solver']),str(t['sector']),str(t['cap']),'0','18','8',str(t['orbit']),input=labels.read_bytes(),capture_output=True,env={**os.environ,'CSS_CERTS':'1'})
    assert ans.stdout==(d/t['file']).read_bytes()
   with ThreadPoolExecutor(max_workers=op.workers) as pool:list(pool.map(task,s['tasks']))
  if op.rerun_base20:
   for f in ('construction.json','presentation.py','verify_psl.py','PSL19.txt'):
    (d/f).write_bytes((here/f).read_bytes())
   subprocess.run([sys.executable,'presentation.py'],cwd=d,check=True)
   subprocess.run([sys.executable,'verify_psl.py','19'],cwd=d,check=True)
   run('c++','-std=c++20','-O3',str(here/'logical_search.cpp'),'-o',str(d/'search'))
   H=json.loads((d/'psl19-matrix-sparse.json').read_text())
   for j in (0,1):
    rows=H[j]+H[1-j]
    inp=f"64980 {len(H[j])} {len(H[1-j])} 20\n"+'\n'.join(' '.join(map(str,[len(r),*r])) for r in rows)+'\n'
    r=run(str(d/'search'),'3420',input=inp,text=True,capture_output=True)
    assert r.stdout.strip()==str(s['base_weight20_nodes'][j])
 print(json.dumps({k:s[k] for k in ('full_level2_exact','middle_exact','middle_distance','base_weight20_nodes')},indent=2))
if __name__=='__main__': main()
