# Burnside count of weight 1..6 words on Z13x5 under shifts x multipliers x block perms
import itertools
from fractions import Fraction
P,B=13,5; tot=0; n=0
for sig in itertools.permutations(range(B)):
    for u in range(1,P):
        for t in range(P):
            seen=[False]*65; cyc=[]
            for s in range(65):
                if not seen[s]:
                    l=0;x=s
                    while not seen[x]:
                        seen[x]=True; l+=1; x=sig[x//P]*P+(u*(x%P)+t)%P
                    cyc.append(l)
            poly=[1]+[0]*6
            for l in cyc:
                for d in range(6,l-1,-1): poly[d]+=poly[d-l]
            tot+=sum(poly[1:]); n+=1
print('group order',n,'orbits',Fraction(tot,n))
