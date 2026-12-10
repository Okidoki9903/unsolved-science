"""Independent exact controls using direct linear interpolation of the signed overlap."""
import json
from fractions import Fraction as F
from itertools import product


def integrals(p):
    n=len(p)
    dx=F(2,n)
    m=[sum(y*((-1+(i+1)*dx)**(j+1)-(-1+i*dx)**(j+1))/(j+1)
           for i,y in enumerate(p)) for j in range(5)]
    lag={k:dx*sum(p[i]*(1-p[i+k]) for i in range(max(-k,0),min(n,n-k)))
         for k in range(-n,n+1)}
    moments=[]
    for j in range(5):
        total=0
        for k in range(-n,n):
            a,b=k*dx,(k+1)*dx
            slope=(lag[k+1]-lag[k])/dx
            total+=(lag[k]-a*slope)*(b**(j+1)-a**(j+1))/(j+1)
            total+=slope*(b**(j+2)-a**(j+2))/(j+2)
        moments.append(total)
    return m,moments


if __name__=='__main__':
    checked=0
    for n in range(1,7):
        for p in product((F(0),F(1,2),F(1)),repeat=n):
            if sum(p)!=F(n,2):
                continue
            m,(mass,h,two,three,four)=integrals(p)
            expected=(1,-2*m[1],F(2,3)+h*h/2,-2*m[3]-2*m[1],
                      F(16,15)+8*m[1]*m[3]-6*(m[2]-F(1,3))**2)
            if (mass,h,two,three,four)!=expected:
                raise ArithmeticError(f'moment mismatch at {p}')
            checked+=1
    print(json.dumps({'balancedProfiles':checked,'highestSignedMoment':4}))
