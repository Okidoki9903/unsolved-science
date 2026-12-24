# Necessary condition for a d>=7 weight<=6-generated code T relative to a seed S (d=6):
# a_X = dim T_X/(T_X∩S_X), a_Z likewise.  Every weight-6 Z-logical word w of S either meets the support U_X
# (|U_X|<=6 a_X) of the new X generators, or lies in T_Z; the S-classes of the latter span a space of dim <= a_Z.
# feasible(W,u,v): is there a qubit set U, |U|<=u, such that classes of words of W missing U span dim <= v ?
import sys,pickle
from prep import echelon,red
sys.setrecursionlimit(10000)
def feasible(W,n,u,v,count=False,limit=10**7):
    words=list(W.items()); deg=[0]*n
    for w,c in words:
        for q in range(n):
            if w>>q&1: deg[q]+=1
    D=max(deg); nodes=[0]; sols=[]
    def rec(U,forb,missed,unhit,ul):
        nodes[0]+=1
        if nodes[0]>limit: raise Exception("limit")
        if not unhit:
            sols.append((U,tuple(missed))); return not count
        # bound: unhit words that must still be hit
        mleft=(1<<v)-1-len(missed)
        if len(unhit)-max(mleft,0)>ul*D: return False
        w,c=unhit[0]
        # branch: miss w
        b=echelon([x for x in missed]+[c])
        if len(b)<=v:
            if rec(U,forb,missed+[c],[x for x in unhit[1:] if not x[0]&0] ,ul): return True
        if ul>0:
            f=forb
            for q in range(n):
                if w>>q&1 and not forb>>q&1:
                    if rec(U|1<<q,f,missed,[x for x in unhit if not x[0]>>q&1],ul-1): return True
                    f|=1<<q
        return False
    r=rec(0,0,[],words,u)
    return (r if not count else len(sols)),nodes[0],sols
if __name__=="__main__":
    for s in sys.argv[1:]:
        n,K,WZ,WX=pickle.load(open("W_%s.pkl"%s,"rb"))
        for lab,W in (("Z",WZ),("X",WX)):
            for (u,v) in ((6,3),(6,4),(12,2),(12,3),(18,1),(18,2)):
                try:
                    r,nd,sols=feasible(W,n,u,v)
                    print(s,lab,"u=%d v=%d feasible=%s nodes=%d"%(u,v,r,nd),flush=True)
                except Exception as e: print(s,lab,u,v,"LIMIT",flush=True)
