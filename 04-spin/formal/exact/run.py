"""Independent integer/rational check of five spin exclusions. No solver required."""
from math import comb, factorial as f
from fractions import Fraction as Q
from functools import lru_cache
from racah import cmat
from grid import check_grid
from threshold import check_threshold, check_small

cases=[
  (17,6,[168,26,56,-124,-97,-180],{9:90,15:13}, Q(-187660919,232676280)),
  (21,7,[419,321,-36,-112,-252,-453,-272],{10:48,11:142,17:63}, Q(-94,161)),
  (26,8,[910,882,267,-405,-480,-657,-723,-652],{13:298,18:134,19:260,24:39}, Q(-97457,237510)),
]

def c(m,k):
    return Q(f(m)**2,f(m-k)*f(m+k+1)) if m>=k else Q(0)

def columns(N):
    @lru_cache(None)
    def prob(m,i,k):
        if i<k:return Q(0)
        return Q(comb(m,k)*comb(N-m,i-k),comb(N,i))
    def trace(m,r):
        return sum(prob(m,i,k)*prob(m,r-i,k) for i in range(r+1)
                   for k in range(1+min(i,r-i,m)))
    js, recoupling = cmat(N)
    for r in range(0,N+1,2):
        u=[]
        for m in range(N+1):
            lam=trace(m,r)-trace(m,r-1)
            u.append((lam-sum(c(m,k)*u[k] for k in range(m)))/c(m,m))
        for k in range(N+1):
            if c(N,k)*u[k]!=recoupling[k][js.index(N-r)]:
                raise ValueError(('Racah disagreement',N,k,r))
        if u[0]!=1: raise ValueError('bad normalization')
        yield r,[c(N,k)*u[k] for k in range(N+1)]

def certificate(N,t,low,high,expected):
    if len(low)!=t or any(k<=t or k>N or val<0 for k,val in high.items()):
        raise ValueError('bad coefficient signs or indices')
    b=[0]+low+[high.get(k,0) for k in range(t+1,N+1)]
    totals=[]
    for r,column in columns(N):
        z=sum(b[k]*column[k] for k in range(N+1))
        totals.append(z)
        if z>=0:raise ValueError((N,t,r,z))
        print('N=%d t=%d r=%d  value=%s'%(N,t,r,z))
    if max(totals)!=expected:raise ValueError('incorrect maximum')
    print('Maximum =',expected)

if __name__=='__main__':
    check_grid()
    for row in cases:certificate(*row)
    print('All 34 strict inequalities and every Racah coefficient agree.')
    check_threshold(columns)
    check_small()
    from okada import check_okada
    for N in (10,11,17,21,26):
        check_okada(N,columns(N))
