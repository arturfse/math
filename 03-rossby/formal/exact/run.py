"""Recompute the Gaussian generating-function checks in rational arithmetic."""
from pathlib import Path
import subprocess, sys
from fractions import Fraction as F
from poly import Poly
from moments import moment
from math import comb, factorial
path=Path(__file__).parent
for item in ['cert3','cert_pure','unique','residue']:
    text=subprocess.check_output([sys.executable,'-B',str(path/(item+'.py'))],text=True)
    if (item=='cert3' and 'check: True True True' not in text) or (item!='cert3' and 'False' in text) or not text.strip():
        raise ValueError(item+' failed')
    print(text.strip())
M={n:moment(n) for n in range(2,10)}
p,q,r,s,d=(Poly.var(5,i) for i in range(5))
C=lambda x:Poly.const(5,F(x))
def delta(n,P=p,S=s):
    return M[n].subs([P,q-d*F(21,4),r+d,S])-M[n].subs([P,q,r,S])
def require(x,y):
    if x!=y:raise ValueError('coefficient identity failed')
P=C(F(11,2))
K,T=q+r*F(21,4),2*r+d
require(delta(3),0)
require(delta(5),F(32,231)*d*(p-P))
require(delta(7,P),F(-256,429)*d*(s-1))
require(delta(6,P,C(1)),d*(F(128,1001)*K-F(2048,3003)*T))
require(delta(8,P,C(1)),d*(F(19456,21879)*K-F(40960,7293)*T))
require(M[9].subs([P,-r*F(21,4),r,1]),F(32768,46189)*r*(r*r-1))
for k in range(1,10):
    lhs=F(16**k*factorial(2*k)**2*comb(2*k,k),factorial(4*k+1))
    value=moment(2*k).subs([F(11,2),F(-21,4),1,1])
    require(lhs,value)
print('All moment differences and closed even moments through degree 18 agree exactly.')
# Check the signed reflection directly in the coefficient formula.
for n in range(2,10):
    require(M[n].subs([p,-q,-r,s]),(-1)**n*M[n].subs([p,q,r,s]))
require(M[3].subs([6,6,2,4]),F(44,35))
require(M[3].subs([6,-6,-2,4]),F(-44,35))
# Independent average over z in [-1,1], keeping the usual area normalization.
def cube_average(a):
    values=[1]
    for _ in range(3):
        v=[0]*(len(values)+2)
        for i,x in enumerate(values):
            for j,y in enumerate([-a,1,3*a]):
                v[i+j]+=x*y
        values=v
    return sum(F(x,i+1) for i,x in enumerate(values) if i%2==0)
require(cube_average(1),F(44,35))
require(cube_average(-1),F(-44,35))
print('Signed reflection verified through order nine. Zonal third moments are 44/35 and -44/35.')
