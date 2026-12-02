"""Check the logistic branch slope and finite-element equilibria in a habitat of length pi."""
import argparse
import csv
from fractions import Fraction
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import root
from threadpoolctl import threadpool_limits

R=0.25
L=math.pi
GAMMA=3.0


def analytic_slope():
    def deriv(x):
        if x<R:
            b=x+R
            return (b*math.sin(b)-(1-math.cos(b)))/(b*b)
        if x>L-R:return -deriv(L-x)
        return math.sin(R)/R*math.cos(x)
    b,error=quad(lambda x:math.sin(x)*math.cos(x)*deriv(x),0,L,points=[R,L-R],epsabs=1e-13)
    lower=Fraction(2,3)*Fraction(95,96)*Fraction(31,32)**3
    assert GAMMA*lower>Fraction(4,3)
    slope=(4/3-GAMMA*b)/(math.pi/2)
    assert b>=float(lower) and slope<0
    return {"B_quadrature":b,"quadrature_error_estimate":error,"B_rational_lower_bound":str(lower),
            "branch_slope":slope,"slope_rigorous_sign":"negative"}


def basis(points,nodes,h):
    t=(points[:,None]-nodes)/h
    return np.maximum(1-abs(t),0)


def primitives(points,nodes,h):
    t=(points[:,None]-nodes)/h
    return h*np.where(t<=-1,0,np.where(t<=0,.5*(t+1)**2,np.where(t<1,1-.5*(1-t)**2,1)))


def mesh(cells):
    grid=np.linspace(0,L,cells+1);nodes=grid[1:-1];h=L/cells
    # Break quadrature wherever the integrated P1 basis or clipped interval changes formula.
    cut=np.unique(np.clip(np.concatenate([grid,grid+R,grid-R]),0,L))
    gl,gw=np.polynomial.legendre.leggauss(4)
    mid=(cut[1:]+cut[:-1])/2;half=np.diff(cut)/2
    x=(mid[:,None]+half[:,None]*gl).ravel();wt=(half[:,None]*gw).ravel()
    p=basis(x,nodes,h);t=(x[:,None]-nodes)/h
    dp=np.where(abs(t)<1,-np.sign(t)/h,0)
    left=np.maximum(0,x-R);right=np.minimum(L,x+R)
    dl=(x>R).astype(float);dr=(x<L-R).astype(float)
    length=right-left
    mean=(primitives(right,nodes,h)-primitives(left,nodes,h))/length[:,None]
    dmean=(dr[:,None]*basis(right,nodes,h)-dl[:,None]*basis(left,nodes,h)
           -(dr-dl)[:,None]*mean)/length[:,None]
    st=dp.T@(wt[:,None]*dp);mass=p.T@(wt[:,None]*p);first=(wt*np.sin(x))@p
    return nodes,p,dp,dmean,wt,st,mass,first


def branch(cells):
    nodes,p,dp,kp,wt,st,mass,first=mesh(cells)
    low=np.r_[np.sin(nodes),1.]
    rows=[]
    for amp in (0.,.001,.02,.05):
        def system(vector):
            v,r=vector[:-1],vector[-1];u=p@v;pot=kp@v
            top=-st@v+r*(mass@v)+amp*(GAMMA*dp.T@(wt*u*pot)-p.T@(wt*u*u))
            return np.r_[top,first@v-L/2]
        def jac(vector):
            v,r=vector[:-1],vector[-1];u=p@v;pot=kp@v
            nonlinear=(GAMMA*dp.T@(wt[:,None]*(pot[:,None]*p+u[:,None]*kp))
                       -p.T@((2*wt*u)[:,None]*p))
            out=np.zeros((cells,cells));out[:-1,:-1]=-st+r*mass+amp*nonlinear
            out[:-1,-1]=mass@v;out[-1,:-1]=first
            return out
        solution=root(system,low,jac=jac,tol=1e-11)
        error=float(max(abs(system(solution.x))))
        if not solution.success or error>1e-9 or min(solution.x[:-1])<=0:raise ValueError((cells,amp,solution.message,error))
        low=solution.x
        rows.append({"cells":cells,"amplitude":amp,"r":float(low[-1]),"weak_residual_inf":error,
                     "smallest_interior_density":float(amp*min(low[:-1]))})
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path);args=p.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    result=analytic_slope()
    with threadpool_limits(limits=1):
        rows=[r for cells in (32,64,128) for r in branch(cells)]
    with (args.output/"branch.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n");w.writeheader();w.writerows(rows)
    last=rows[-4:];s=(last[1]["r"]-last[0]["r"])/last[1]["amplitude"]
    assert abs(s-result["branch_slope"])<.005 and last[2]["r"]<1 and last[3]["r"]<1
    result.update(finest_mesh_slope=s,finest_mesh_r_amplitude_0_02=last[2]["r"],
                  max_residual=max(r["weak_residual_inf"] for r in rows),meshes=[32,64,128])
    (args.output/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__=="__main__":
    main()
