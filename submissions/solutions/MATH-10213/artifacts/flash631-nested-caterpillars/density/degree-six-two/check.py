"""Read-only proof replay and bounded native census entry points."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent


def load(name):
    return run_path(str(HERE/name))


def automaton_controls(A):
    rng=Random(5532903)
    controls=0
    for length in range(3,10):
        for _ in range(8):
            w=[rng.randint(1,4) for _ in range(length)]
            pins={i:rng.randrange(2) for i in rng.sample(range(length),2)}
            brute=[x for x in product((0,1),repeat=length)
                   if all(x[i]==bit for i,bit in pins.items())
                   and all(0<sum(x[i:i+3])<3 for i in range(length-2))]
            forward=A["reachable"](length,pins)
            for final in range(4):
                restricted=[x for x in brute if x[-2]*2+x[-1]==final]
                for choose in (min,max):
                    dp=A["front_extrema"](w,pins,forward,length,final,choose)
                    values=[choose((sum(v*b for v,b in zip(w[i:],x[i:],strict=True))
                                    for x in restricted),default=None)
                            for i in range(length+1)]
                    if dp!=values:
                        raise ValueError("weighted interval count",length,w,pins,final)
                    controls+=len(dp)
    return controls


def integer_bridge():
    import z3
    A=load("admission.py")
    E=load("finite_z3.py")
    P=load("pairings.py")
    counts=automaton_controls(A)
    variants=0
    for m in range(11,22):
        result=A["admission"](m)
        if result["exceptions"] or any(A["hilton_original"](m,t)[0]<=0 for t in (False,True)):
            raise ValueError("finite rail admission",m,result)
        variants+=result["cases"]
    print("finite core rail variants",variants,"small extremum controls",counts,flush=True)
    frozen=json.loads((HERE/"certificates.json").read_bytes())
    expected={11,12,13,14,15,16,18,21}
    if set(map(int,frozen))!=expected:
        raise ValueError("missing finite integer order")
    ready=[]
    for key,steps in frozen.items():
        m=int(key)
        solver,x=E["build_solver"](m)
        solver.set(timeout=60000)
        for case in steps:
            recipe,tips=case["recipe"],case["tips"]
            P["inventory"](m,recipe[0])
            if any(bit not in (0,1) for bit in tips):
                raise ValueError("non-binary private-side selector")
            solver.add(z3.Not(E["covered"](m,x,recipe,tips)))
        answer=solver.check()
        if answer!=z3.unsat:
            diagnostic=solver.model() if answer==z3.sat else solver.reason_unknown()
            raise ValueError("unclosed finite integer order",m,str(answer),diagnostic)
        ready.append(m)
        print("finite order",4*m+2,"UNSAT",flush=True)
    return {"rail_variants":variants,"brute_extremum_controls":counts,"unsat_m":ready}


def universal():
    n=load("checkpoints.py")["projection_controls"]()
    front=load("front.py")["check"]()
    print("prefix profiles",n,"O'Keefe front cases",len(front),flush=True)
    points=load("coordinate_controls.py")["numeric_coordinates"]()
    obligations=load("transport.py")["check"]()
    literal=load("literal_controls.py")["run"]()
    if len(front)!=17 or n!=5039 or points!=3312 or len(obligations)!=4 or literal["graphs"]!=140:
        raise ValueError("complete proof controls were not exercised")
    if (literal["switches"]["O / low / early"],literal["switches"]["O / low / late"])!=(14,42):
        raise ValueError("O'Keefe repair stages were not exercised")
    return {"prefix_controls":n,"front_m":front,"coordinate_controls":points,
            "unbounded_obligations":obligations,"literal":literal}


def native(orders):
    N=load("native.py")
    out=[]
    for m in orders:
        if m not in (17,19,20):
            raise ValueError("native bridge expects m from 17,19,20")
        value=N["residual_check"](m)
        out.append(value)
        print(4*m+2,"native residual shapes",value["shapes"],"unmatched",value["unmatched"],flush=True)
    return out


def hashes():
    receipt=json.loads((HERE/"verified.json").read_bytes())
    for name,want in receipt["sha256"].items():
        if sha256((HERE/name).read_bytes()).hexdigest()!=want:
            raise ValueError("input SHA256 differs from reference",name)
    return len(receipt["sha256"])


def main():
    options=ArgumentParser()
    options.add_argument("--part",choices=("proof","small","native","hashes"),default="proof")
    options.add_argument("--orders",nargs="+",type=int)
    a=options.parse_args()
    if a.part=="proof":
        result={"integer_bridge":integer_bridge(),"universal":universal()}
    elif a.part=="small":
        result=load("native.py")["small_check"](a.orders or list(range(2,43,4)))
    elif a.part=="native":
        result=native(a.orders or (17,19,20))
    else:
        result={"files_verified":hashes()}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
