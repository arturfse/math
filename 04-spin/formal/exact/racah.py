"""Racah sum used as a cross-check, adapted from the original Opus search."""
from fractions import Fraction as F

def cmat(N):
    # Independent route using an exact factorial sum.
    from math import factorial as f
    j2=N
    def tri(a,b,c): # all doubled
        return F(f((a+b-c)//2)*f((a-b+c)//2)*f((-a+b+c)//2), f((a+b+c)//2+1))
    def six(j2,k,J): # {j j k; j j J}, k,J integers
        a=b=d=e=j2; c=2*k; fJ=2*J
        # triads (a b c),(a e f),(d b f),(d e c)
        root=tri(a,b,c)*tri(a,e,fJ)
        s=0
        t1=[(a+b+c)//2,(a+e+fJ)//2,(d+b+fJ)//2,(d+e+c)//2]; t2=[(a+b+d+e)//2,(b+c+e+fJ)//2,(c+a+fJ+d)//2]
        for z in range(max(t1),min(t2)+1):
            den=1
            for x in t1: den*=f(z-x)
            for x in t2: den*=f(x-z)
            s+=F((-1)**z*f(z+1),den)
        return root*s
    Js=list(range(N,-1,-2))
    M=[[ (-1)**((N+J)%2)*(2*k+1)*six(j2,k,J) for J in Js] for k in range(N+1)]
    return Js,M
