"""Recompute local construction and optional exhaustive distance receipts."""
import argparse, json, os, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import numpy as np
source=pathlib.Path(__file__).resolve().parent
names=("presentation.py","construction.json","verify_psl.py","PSL19.txt","hensel.py","calendar_8.json","audit_65000_calendar.py","logical_search.cpp","parity_dense_active.cpp")
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("--rerun-distance",action="store_true");p.add_argument("--rerun-level2",action="store_true");opt=p.parse_args()
 with tempfile.TemporaryDirectory(prefix="phys19-") as ds:
  d=pathlib.Path(ds)
  for f in names:shutil.copyfile(source/f,d/f)
  def cmd(*args):subprocess.run(args,cwd=d,check=True)
  cmd(sys.executable,"presentation.py");cmd(sys.executable,"verify_psl.py","19")
  out=json.loads((d/"psl19-result.json").read_text())
  assert (out["n"],out["k"],out["ranks"],out["commutation_violations"])==(64980,10260,[27360,27360],0)
  nested=d/"screen/19-1";nested.mkdir(parents=True)
  for f in ("psl19-result.json","psl19-matrix-sparse.json"):shutil.copyfile(d/f,nested/f)
  cmd(sys.executable,"hensel.py")
  cmd(sys.executable,"audit_65000_calendar.py")
  # Independently verify the finite-lift Jacobian ranks by vectorized exact F_19 elimination.
  for lift in json.loads((d/"candidate-19-1-congruence-lifts.json").read_text()):
   J=np.asarray(lift["jacobian_mod19"],dtype=np.int64)
   rank=0
   for j in range(J.shape[1]):
    hits=np.flatnonzero(J[rank:,j]%19)
    if not len(hits):continue
    k=rank+int(hits[0]);J[[rank,k]]=J[[k,rank]]
    J[rank]=(J[rank]*pow(int(J[rank,j]),-1,19))%19
    scale=J[:,j].copy();scale[rank]=0
    J=(J-scale[:,None]*J[rank])%19
    rank+=1
    if rank==J.shape[0]:break
   assert rank==6
  for f in ("candidate-19-1-congruence-lifts.json","calendar-19-1-audit.json"):
   assert json.loads((source/f).read_text())==json.loads((d/f).read_text())
  tasks=[(exe,cap,i) for exe,cap in (("logical_search",19),("parity_dense_active",18)) for i in (0,1)]
  for exe,cap,b in tasks:
   ref=json.loads((source/f"candidate-19-1-{exe}-{'Z' if b==0 else 'X'}.json").read_text())
   assert not ref["timeout"] and not ref["witness"] and ref["cap"]==cap
  if opt.rerun_distance:
   for exe in ("logical_search","parity_dense_active"):cmd("c++","-O3","-std=c++20",exe+".cpp","-o",exe)
   H=json.loads((d/"psl19-matrix-sparse.json").read_text())
   def run(task):
    exe,cap,b=task; h,st=H[b],H[1-b]
    data=f"64980 {len(h)} {len(st)} {cap}\n"+"\n".join(str(len(r))+" "+" ".join(map(str,r)) for r in h+st)+"\n"
    result=subprocess.run([str(d/exe),"3420"],input=data,text=True,capture_output=True,check=True).stdout.split()
    ref=json.loads((source/f"candidate-19-1-{exe}-{'Z' if b==0 else 'X'}.json").read_text())
    assert len(result)==1 and int(result[0])==ref["nodes"]
   with ThreadPoolExecutor(max_workers=4) as e:list(e.map(run,tasks))
  print(json.dumps({"physical_qubits":64980,"logical_qubits":10260,"circuit_layers":8,"distance_lower_bound":20,"independent_distance_lower_bound":19,"jacobian_rank":6},indent=2))

 for file in ("level2-verify-incidences.py","level2-symbolic-calendar.py","replay_level2.py"):
  args=["--rerun"] if opt.rerun_level2 and file=="replay_level2.py" else []
  subprocess.run([sys.executable,str(source/file),*args],check=True)
