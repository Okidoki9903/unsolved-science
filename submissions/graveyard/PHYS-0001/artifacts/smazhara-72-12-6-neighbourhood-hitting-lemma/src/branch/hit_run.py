# driver for hit.py (first branch implementation) with the same command line as hit2.py:
# node limit: environment variable HIT_LIMIT (default 1e7, the value in hit.py)
#   python3 hit_run.py <seed> Z,6,4 X,6,4 ...      (needs W_<seed>.pkl written by lw.py in the current directory)
import sys,pickle,os
from hit import feasible
s=sys.argv[1]; n,K,WZ,WX=pickle.load(open("W_%s.pkl"%s,"rb"))
for a in sys.argv[2:]:
    lab,u,v=a.split(","); W=WZ if lab=="Z" else WX
    try:
        r,nd,sols=feasible(W,n,int(u),int(v),limit=int(float(os.environ.get('HIT_LIMIT','1e7'))))
        print(s,lab,"u=%s v=%s feasible=%s nodes=%d"%(u,v,r,nd),flush=True)
    except Exception as e: print(s,lab,u,v,"LIMIT",flush=True)
