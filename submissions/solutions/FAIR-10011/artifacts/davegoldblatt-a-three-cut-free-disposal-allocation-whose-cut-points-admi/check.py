from fractions import Fraction as F
from itertools import product
V={'A':[4,3,3,2],'B':[3,4,3,2],'C':[3,3,4,2]}  # hypothetical quarter values, in twelfths
G='ABC'
assert all(sum(V[i])==12 for i in G)
def ef(bund,val):
    return all(val(i,bund[i])>=val(i,bund[j]) for i in G for j in G)
q=lambda i,S: sum(V[i][k] for k in S)
dispose={'A':[0],'B':[1],'C':[2]}  # cuts at 1/4,1/2,3/4; Q4 discarded
assert ef(dispose,q) and all(3*q(i,dispose[i])>=12 for i in G)
good=[s for s in product(G,repeat=4) if ef({i:[k for k in range(4) if s[k]==i] for i in G},q)]
assert good==[]
def seg(i,p):
    x,y=p
    return sum(max(F(0),min(y,F(k+1,4))-max(x,F(k,4)))*4*V[i][k] for k in range(4))
conn={'A':(F(0),F(9,32)),'B':(F(9,32),F(19,32)),'C':(F(19,32),F(1))}
assert ef(conn,seg)
assert [seg(i,conn[i]) for i in G]==[F(35,8),F(37,8),F(9,2)]
print('complete EF assignments with the disposal cuts:',len(good))
