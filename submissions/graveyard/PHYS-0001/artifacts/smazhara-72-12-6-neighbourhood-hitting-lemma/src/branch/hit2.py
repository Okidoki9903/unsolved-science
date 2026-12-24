# same decision as hit.py, stronger bound (sum of the top residual degrees) -- used for the pivot seed (12,2)
import sys,pickle
from prep import echelon
sys.setrecursionlimit(10000)
def feasible(W,n,u,v,limit=10**8):
    words=list(W.items()); nodes=[0]
    def rec(forb,missed,unhit,ul):
        nodes[0]+=1
        if nodes[0]>limit: raise Exception("limit")
        if not unhit: return True
        mleft=max((1<<v)-1-len(missed),0)
        need=len(unhit)-mleft
        if need>0:
            if ul==0: return False
            deg={}
            for w,c in unhit:
                x=w&~forb
                while x:
                    b=x&-x; deg[b]=deg.get(b,0)+1; x^=b
            if sum(sorted(deg.values(),reverse=True)[:ul])<need: return False
        # choose unhit word with fewest free qubits
        w,c=min(unhit,key=lambda t:bin(t[0]&~forb).count("1"))
        rest=[x for x in unhit if x[0]!=w]
        if len(echelon(missed+[c]))<=v and len(missed)<(1<<v)-1:
            if rec(forb,missed+[c],rest,ul): return True
        if ul>0:
            f=forb
            for q in range(n):
                if w>>q&1 and not forb>>q&1:
                    if rec(f,missed,[x for x in unhit if not x[0]>>q&1],ul-1): return True
                    f|=1<<q
        return False
    return rec(0,[],words,u),nodes[0]
if __name__=="__main__":
    s=sys.argv[1]; n,K,WZ,WX=pickle.load(open("W_%s.pkl"%s,"rb"))
    for a in sys.argv[2:]:
        lab,u,v=a.split(","); W=WZ if lab=="Z" else WX
        try: print(s,lab,"u=%s v=%s feasible=%s nodes=%d"%((u,v)+feasible(W,n,int(u),int(v))),flush=True)
        except Exception as e: print(s,lab,u,v,"LIMIT",flush=True)
