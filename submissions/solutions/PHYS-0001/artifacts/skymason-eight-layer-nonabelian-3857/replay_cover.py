"""Audit frozen results or rerun the simulation from pinned public inputs."""
import argparse,json,os,pathlib,shutil,subprocess,sys,tempfile
from cover_audit import audit
root=pathlib.Path(__file__).resolve().parent
prior='https://raw.githubusercontent.com/SkyMason/unsolved-science/f906c57d530c3a7f500c98b83825c802e3a87369/submissions/solutions/PHYS-0001/artifacts/skymason-eight-layer-css-memory/'
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--rerun',action='store_true');a=ap.parse_args()
 os.chdir(root)
 expected=audit()
 assert expected==json.loads((root/'cover-summary.json').read_text())
 if a.rerun:
  with tempfile.TemporaryDirectory(prefix='cover3857-') as wd:
   wd=pathlib.Path(wd); work=wd/'other3991'; work.mkdir()
   env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','MPLCONFIGDIR':str(wd/'mpl')}
   def cmd(*args,where=wd): subprocess.run(args,cwd=where,env=env,check=True)
   for f in ('compare.py','prepare_short.py','fetch_baseline.sh','baseline_sha256.txt'):
    cmd('curl','--fail','--silent','--show-error',prior+f,'-o',f)
   shutil.copyfile(root/'prior-inputs.sha256',wd/'prior-inputs.sha256')
   cmd('sha256sum','-c','prior-inputs.sha256')
   cmd('bash','fetch_baseline.sh')
   cmd(sys.executable,'prepare_short.py')
   for f in ('calendar_8.json','construction.json','schedule.py','setup_cover.py','certify_cover.py','cover_audit.py','rank_cover.py'):
    shutil.copyfile(root/f,work/f)
   cmd(sys.executable,'setup_cover.py',where=work)
   static=json.loads(subprocess.check_output([sys.executable,'rank_cover.py'],cwd=work,env=env,text=True))
   assert static==json.loads((root/'cover-gf2.json').read_text())
   with (work/'cover_certificate.jsonl').open('w') as f:
    subprocess.run([sys.executable,'certify_cover.py'],cwd=work,env=env,check=True,stdout=f)
   cmd(sys.executable,'compare_cover.py','--p','.0015','.0025','.003','.004','.008','--shots','80','--workers','4',where=work)
   (work/'cover-banks.json').write_text(json.dumps([json.loads(p.read_text()) for p in sorted(work.glob('cover_*_80.json'))]))
   q=subprocess.check_output([sys.executable,'cover_audit.py'],cwd=work,env=env,text=True)
   assert json.loads(q)==expected
 print(json.dumps(expected,indent=2))
