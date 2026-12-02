"""Exclude composite odd indices from the Newman–Shanks–Williams prime search by an exact divisibility identity

Write (1+√2)^j=A_j+B_j√2. Its conjugate is (1−√2)^j=A_j−B_j√2, so the NSW candidate at odd index j is A_j and A_j²−2B_j²=−1. If j=dh with d>1 and h>1 odd, expand (A_d+B_d√2)^h. Each rational term uses an even number of radical factors and an odd positive power of A_d. Consequently A_d divides A_j. The recurrence (A_(j+1),B_(j+1))=(A_j+2B_j,A_j+B_j) makes 1<A_d<A_j for d≥3. Thus an odd prime value forces prime index, although prime index need not suffice.

The checker compares the Pell-pair recurrence with the scalar A_(j+2)=2A_(j+1)+A_j, verifies the norm and tests every odd divisibility pair with index at most 1001. Prime index 11 already gives the composite 8119=23·353.

Lean verifies that the rational coefficient of every odd power of a+b√2 is divisible by a using the explicit coefficient recurrence.

Run with Python 3.10 or later.
"""

A=[1];B=[0]
for i in range(1001):
    a,b=A[-1],B[-1];A.append(a+2*b);B.append(a+b)
for j in range(2,1002):assert A[j]==2*A[j-1]+A[j-2]
for j in range(1,1002,2):
    assert A[j]**2-2*B[j]**2==-1
    for d in range(3,j,2):
        if j%d==0:assert 1<A[d]<A[j] and A[j]%A[d]==0
assert A[11]==23*353
print("All odd indices through 1001 checked; prime-index counterexample:",A[11])
