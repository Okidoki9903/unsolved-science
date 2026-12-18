"""The terminal repeat construction on the two-end odd-length word."""

from pathlib import Path
from runpy import run_path
import z3

HERE=Path(__file__).resolve().parent
count=run_path(str(HERE/"ordinary_symbolic.py"))["count"]


def bad(m,a,b,reverse,i,j):
    n=4*m
    prefix=lambda h:count(h,n,a,b,reverse)
    u=prefix(2*m)
    end=prefix(n-2)+3*m+1
    early_l=prefix(i)
    early_gap=4*m-2*i
    late_l=prefix(2*m+1+j)+2*m
    late_gap=4*m-1-2*j-z3.If(j>=m,2,0)
    late_width=8*m-1-j
    return z3.And(0<=i,i<2*m,1<=j,j<=2*m-3,
                  early_l+early_gap>=u+2*m+1,
                  late_l+late_gap==end,
                  early_l+8*m+i==late_l+late_width-late_gap)
