"""Brute force: gamma_2 and gamma_dve of the 18-vertex tree Tc (independent of the Lean proof)."""
import itertools
s='((((((()))))((())))((((()))))((())))'
st=[];E=[];k=0
for ch in s:
    if ch=='(':
        if st: E.append((st[-1],k))
        st.append(k);k+=1
    else: st.pop()
n=k;print(n,E)
N=[set() for _ in range(n)]
for a,b in E: N[a].add(b);N[b].add(a)
print("degrees",[len(x) for x in N])
def is2(S): return all(v in S or len(N[v]&S)>=2 for v in range(n))
def isd(S): return all(len(S&(N[a]|N[b]))>=2 for a,b in E)   # N[a]|N[b] = closed nbhds union for an edge
def mins(test):
    for r in range(1,n+1):
        f=[set(c) for c in itertools.combinations(range(n),r) if test(set(c))]
        if f: return r,f
g2,S2=mins(is2); d,Sd=mins(isd)
print("gamma_2",g2,len(S2),"gamma_dve",d,len(Sd))
print("in some g2-set:",sorted(set().union(*S2)),"in some dve-set:",sorted(set().union(*Sd)))
print(S2[:2],Sd[:2])
