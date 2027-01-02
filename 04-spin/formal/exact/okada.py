"""Cross-check each swap column against Okada, arXiv:2502.14165, Examples 3.2.2 and 3.3.2."""
from fractions import Fraction as Q
from math import factorial as f

def W(n,t,j):
    return sum((-1)**(t+j+s)*Q((2*t+1)*f(t)**2*f(j)**2*f(n-t)*f(n-j)*f(n+s+1),
                f(n+t+1)*f(n+j+1)*f(s-t)**2*f(s-j)**2*f(t+j-s)**2*f(n-s))
               for s in range(max(t,j),min(t+j,n)+1))

def check_okada(n, rows):
    V=range(n+1)
    mat=[[W(n,t,k) for k in V] for t in V]
    for r,column in rows:
        for t in V:
            if sum(mat[t][k]*column[k] for k in V)!=column[t]:
                raise ValueError(('rank-one enumerators',n,r,t))
            if sum((-1)**k*mat[t][k]*column[k] for k in V)!=int(t==n-r):
                raise ValueError(('shadow normalization',n,r,t))
    print('N=%d: all columns agree with both Okada transforms.'%n)
