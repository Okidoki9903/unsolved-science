"""Verify a parameter-uniform obstruction directly from the Li-Wang-Hu notebook."""
import argparse
import ast
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re

import sympy as sp

PIN='e5c553e71cdb1ed0e36c6ff6fa8e3d9e21d147ee21b51295195d6a8c26966909'
T=sp.Symbol('t')
PAIRS=[(1,32),(2,48),(3,40),(5,22),(6,35),(7,34),(8,28),(10,17),
       (11,25),(13,4),(14,44),(16,9),(21,38),(24,19),(26,12),(27,15)]


def expr(node):
    if isinstance(node,ast.Constant) and type(node.value) is int:return sp.Integer(node.value)
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return -expr(node.operand)
    if isinstance(node,ast.Name) and node.id=='t':return T
    if isinstance(node,ast.BinOp):
        a,b=expr(node.left),expr(node.right)
        if isinstance(node.op,ast.Add):return a+b
        if isinstance(node.op,ast.Sub):return a-b
        if isinstance(node.op,ast.Mult):return a*b
        if isinstance(node.op,ast.Div):return a/b
    raise ValueError(ast.dump(node))


def parse(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==PIN
    src='\n'.join(''.join(c['source']) for c in json.loads(raw)['cells'])
    data={}
    for mode,index,body in re.findall(r'([UVW])(\d+)\s*=\s*Expression\[([^\]]+)\]',src):
        # Julia permits whitespace inside parenthesized expressions.
        body=re.sub(r'\([^()]*\)',lambda m:re.sub(r'\s+','',m[0]),body)
        body=re.sub(r'(?<=\S) ([-+]) (?=\S)',r'\1',body)
        rows=[r.split() for r in body.strip().splitlines()]
        assert len(rows)==4 and all(len(row)==4 for row in rows)
        entries=[sp.cancel(expr(ast.parse(x.replace('//','/'),mode='eval').body)) for row in rows for x in row]
        for x in entries:
            p=sp.Poly(sp.cancel(T*x),T)
            assert p.is_zero or p.degree()<=2
        data[mode,int(index)]=sp.Matrix(4,4,entries)
    assert len(data)==144
    return [[data[m,i] for m in 'UVW'] for i in range(1,49)]


def tensor_test(terms,t):
    sums={}
    for triple in terms:
        a,b,c=({ij:Fraction(v.subs(T,t)) for ij,v in m.todok().items()} for m in triple)
        for (i,j),u in a.items():
            for (k,l),v in b.items():
                for (m,n),w in c.items():
                    idx=i,j,k,l,m,n
                    sums[idx]=sums.get(idx,0)+u*v*w
    assert {idx:val for idx,val in sums.items() if val}=={
        (i,j,j,k,k,i):1 for i in range(4) for j in range(4) for k in range(4)}


def main(path):
    terms=parse(path)
    # Each entry of t^3 times the tensor residual is a polynomial of degree <=6.
    for t in range(1,8):tensor_test(terms,t)
    products=[(a*b*c).applyfunc(sp.cancel) for a,b,c in terms]
    assert len(set(sum(([i,j] for i,j in PAIRS),[])))==32
    traces=[sp.cancel(sp.trace(products[i-1]*products[j-1])) for i,j in PAIRS]
    assert all(abs(x)==sp.Rational(1,2) for x in traces)
    print('Verified the full Laurent identity and 16 disjoint constant half-integral traces.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('notebook',type=Path)
    main(ap.parse_args().notebook)
