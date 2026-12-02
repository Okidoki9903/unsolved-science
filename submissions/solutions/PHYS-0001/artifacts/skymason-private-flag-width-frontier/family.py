"""Matched finite five-block codes over (C11 semidirect C5) x C_T.

Each group's low coordinate is the cyclic layer. Native data order is four
(2i+j) edge blocks followed by one vertex block. Sparse check rows are
ordered by the generator label first and then by increasing group index.
"""
from pathlib import Path
import json

P = 11
H = 5
H_SIZE = P * H
BASE = (11, 24)
A_VOLTAGE = (-1,-1)
B_VOLTAGE = (-5,-3)
POWERS = (1,3,9,5,4)


def base_product(g,h):
    e,r = divmod(g,P)
    f,s = divmod(h,P)
    return P*((e+f) % H)+(r+POWERS[e]*s) % P


def base_inverse(g):
    e,r=divmod(g,P)
    return P*((-e) % H)+(-POWERS[-e % H]*r) % P


def check_matrices(period):
    """Return (n, H_X, H_Z) with each check stored as sorted qubit indices."""
    if period < 1:
        raise ValueError("period must be a positive integer")
    group_size=H_SIZE*period
    def site(block,g,t):
        return block*group_size+g*period+t % period
    hx,hz=[],[]
    for j in range(2):
        for g in range(H_SIZE):
            for t in range(period):
                x=[site(4,g,t),site(4,base_product(g,base_inverse(BASE[j])),t-B_VOLTAGE[j])]
                z=[site(4,g,t),site(4,base_product(base_inverse(BASE[j]),g),t-A_VOLTAGE[j])]
                for i in range(2):
                    x.extend((site(2*i+j,g,t),site(2*i+j,base_product(BASE[i],g),t+A_VOLTAGE[i])))
                    z.extend((site(2*j+i,g,t),site(2*j+i,base_product(g,BASE[i]),t+B_VOLTAGE[i])))
                hx.append(sorted(x))
                hz.append(sorted(z))
    return 5*group_size,hx,hz


def weight_ten(period, sector):
    """Return a lifted balanced base cycle, known nontrivial by projection."""
    word="aabbaBAAAB"
    g,t=0,0
    support=[]
    for letter in word:
        j="ab".index(letter.lower())
        positive=letter.islower()
        u=BASE[j]
        if sector=="X":
            v=base_product(g,u if positive else base_inverse(u))
            s=(t+(1 if positive else -1)*B_VOLTAGE[j]) % period
            block=j
            h,w=(v,s) if positive else (g,t)
        else:
            v=base_product(base_inverse(u) if positive else u,g)
            s=(t+(-1 if positive else 1)*A_VOLTAGE[j]) % period
            block=2*j
            h,w=(g,t) if positive else (v,s)
        support.append((block*H_SIZE+h)*period+w)
        g,t=v,s
    if (g,t)!=(0,0) or len(set(support))!=10:
        raise ArithmeticError("balanced cycle did not close in ten distinct qubits")
    return sorted(support)


def emit_native(path,period,distance):
    n,x,z=check_matrices(period)
    with Path(path).open("w") as out:
        out.write('{"name":'+json.dumps(f"Five-block fixed-voltage family, period {period}")+
                  ',"max_weight_limit":6,"claimed_distance":'+str(distance))
        for key,rows in (("H_X",x),("H_Z",z)):
            out.write(',"'+key+'":[')
            zero=bytearray(b"[" + b"0,"*(n-1)+b"0]")
            for i,row in enumerate(rows):
                bits=zero.copy()
                for q in row:bits[1+2*q]=ord("1")
                if i:out.write(",")
                out.write(bits.decode("ascii"))
            out.write("]")
        out.write("}\n")
