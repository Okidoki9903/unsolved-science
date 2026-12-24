"""Determine the exact three-petal sunflower threshold for two-element sets and classify the extremal six-set family

Regard a family of distinct two-element sets as a simple graph. Three edges form a sunflower exactly when they form a matching of size three or share a vertex. Thus an avoiding graph has maximum degree ≤2 and maximum matching ≤2. Every component with an edge is a path or cycle. A path with e edges has matching number ceil(e/2); a cycle with e edges has matching number floor(e/2). In each case e≤3ν, with equality only for a triangle. Adding over components gives at most six edges. Equality forces two disjoint triangles, which indeed have neither a three-edge matching nor a vertex of degree three.

The sharp forcing threshold for (k,r)=(2,3) is seven sets on an arbitrary ground set. The computer check independently enumerates all labelled graphs on six vertices and confirms the six-edge extremizers. It does not bound the growth in k for the general sunflower question.

Run with Python 3.10 or later.
"""

from itertools import combinations
E=list(combinations(range(6),2))
top=[];max_size=0
for mask in range(1<<len(E)):
    es=[E[i] for i in range(len(E)) if mask>>i&1]
    if any(sum(v in e for e in es)>=3 for v in range(6)):continue
    if any(len(set(a+b+c))==6 for a,b,c in combinations(es,3)):continue
    if len(es)>max_size:max_size=len(es);top=[]
    if len(es)==max_size:top.append(es)
assert max_size==6 and len(top)==10
assert all(sum(all(e in es for e in combinations(t,2)) for t in combinations(range(6),3))==2 for es in top)
print("Maximum 6; 10 labelled two-triangle extremizers on six points.")
