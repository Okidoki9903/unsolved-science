import sys,itertools,pickle
from collections import Counter
from prep import *
from seeds import *
def allwords(H,L,n):
    """all weight<=6 words of ker(H) with class vector (pairing with L); returns list (mask,class)"""
    hs=list(echelon(H).values())
    col=[(sum((hs[i]>>j&1)<<i for i in range(len(hs))),sum((L[i]>>j&1)<<i for i in range(len(L)))) for j in range(n)]
    tab={}
    for r in range(4):
        for S in itertools.combinations(range(n),r):
            s=c=0;m=0
            for j in S: s^=col[j][0];c^=col[j][1];m|=1<<j
            tab.setdefault(s,[]).append((m,c))
    res={}
    for s,l in tab.items():
        for i in range(len(l)):
            for j in range(i+1,len(l)):
                v=l[i][0]^l[j][0]
                if bin(v).count("1")<=6: res[v]=l[i][1]^l[j][1]
    return res
if __name__=="__main__":
    for s in sys.argv[1:]:
        HX,HZ,n=load(s); K,Lx,Lz=logicals(HX,HZ,n)
        WZ={w:c for w,c in allwords(HX,Lx,n).items() if c}   # Z-type logical words
        WX={w:c for w,c in allwords(HZ,Lz,n).items() if c}
        for lab,W in (("Z",WZ),("X",WX)):
            cc=Counter(W.values()); deg=[sum(1 for w in W if w>>q&1) for q in range(n)]
            print(s,lab,"K",K,"words",len(W),"classes",len(cc),"span",len(echelon(list(cc))),"perclass",sorted(Counter(cc.values()).items()),"deg",min(deg),max(deg),"wts",sorted(Counter(bin(w).count('1') for w in W).items()))
        pickle.dump((n,K,WZ,WX),open("W_%s.pkl"%s,"wb"))
