"""Check a uniform lower bound on the antisymmetric part of each signed-lag certificate."""

from itertools import product


def leading_minors(matrix):
    indices = range(len(matrix))
    a = [row.copy() for row in matrix]
    minors = []
    prior = 1
    for k in indices:
        pivot = a[k][k]
        if pivot <= 0:
            raise ArithmeticError("A leading principal minor is nonpositive")
        minors.append(pivot)
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v,r=divmod(pivot*a[i][j]-a[k][i]*a[k][j],prior)
                if r:
                    raise ArithmeticError("Inexact Bareiss division")
                a[i][j]=v
        prior=pivot
    return minors


def check(n, bounds, b, denominator):
    # Odd spin vectors embed as (y_0,...,y_(n-1),-y_(n-1),...,-y_0).
    basis = []
    for i in range(n):
        left = [int(j==i) for j in range(n)]
        basis.append(left+[-v for v in reversed(left)])
    minimum = None
    for w in product(*bounds):
        if any(1000*sum(map(abs,row)) > 2*weight*denominator for row,weight in zip(b,w)):
            raise ArithmeticError("A prefix coefficient exceeds its allowance")
        # G is 1000*(P'B+B'P-2*A). B is stored in units 1/denominator.
        G = [[(1000//denominator)*(sum(row[j] for row in b[i:])+sum(row[i] for row in b[j:]))
              for j in range(n)] for i in range(n)]
        for d,weight in enumerate(w,1):
            for i,x in enumerate(basis):
                for j,y in enumerate(basis):
                    G[i][j] -= weight*sum(x[k]*y[k+d]+y[k]*x[k+d] for k in range(2*n-d))
        minors = leading_minors(G)
        minimum = minors if minimum is None else list(map(min,minimum,minors))
    print(n,"cells per color, least leading minors across all corners:",minimum)


if __name__=='__main__':
    check(4,[(367,368),(425,426),(206,207)],
          [[1,1,1,1],[1,2,3,1],[1,1,1,0]],10)
    check(5,[(232,233),(343,344),(288,289),(135,136)],
          [[1,1,1,1,0],[2,2,3,2,1],[2,2,3,2,1],[1,1,1,1,0]],20)
