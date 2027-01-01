import sympy as s
x,y,z,a,b,c = s.symbols('x y z a b c')
X = x,y,z
w = a*x*x+b*y*y+c*z*z
def lap(p):
    return s.expand(sum(s.diff(p,k,2) for k in X))
def block(mons):
    return s.Matrix([[s.Poly(lap(w*u)/2,*X).coeff_monomial(v) for u in mons] for v in mons])
T=block([x*x,y*y,z*z])
print("degree four",T,"det",s.factor(T.det()))
print("mixed xy",block([x*y]),"det eval",s.factor(T.det().subs(c,-3*(a+b))))
print("minor",s.factor(T.extract([0,1],[0,2]).det()),s.factor(T.extract([0,1],[1,2]).det()))
U=block([x**3,x*y*y,x*z*z])
V=block([x*x*y,y**3,y*z*z])
print("degree five",U,"det",s.factor(U.det()))
print("xyz",block([x*y*z]),"det eval",s.factor(U.det().subs(c,-a-b)))
f,g=[s.expand(p.det().subs(c,1)/6) for p in (U,V)]
print("symmetric functions sum and difference",*[s.symmetrize(s.cancel(p),[a,b],formal=True)[:2] for p in [f+g,(f-g)/(a-b)]])
def row(x,y):
    i=x*(3*x+y+5)
    k=7*x+y+1
    return s.Matrix([i,-3*i-(3*x+y+6)*k,k])
r=row(a,b)
t=row(b,a)[[1,0,2],:]
u=x*w.subs(c,1)*sum(d*e**2 for d,e in zip(r,X))
v=y*w.subs(c,1)*sum(d*e**2 for d,e in zip(t,X))
I=s.groebner([(a+b)**2-2*(a+b)-7,a*b+7*(a+b)+13], a,b)
for poly in [u,v]:
    print("lap",s.factor(lap(poly)))
    assert all(I.reduce(q)[1]==0 for q in s.Poly(lap(poly),*X).coeffs())
A=(1+2*s.sqrt(2)+s.sqrt(89+60*s.sqrt(2)))/2
B=1+2*s.sqrt(2)-A
def numeric(l):
    return [s.N(e.subs({a:A,b:B}),10) for e in l]
print("coefficients",numeric([a,b]),numeric(r),numeric(t))
D=s.Matrix([a,b,1])
for i,j in [(s.eye(3)[:,0],s.eye(3)[:,1]),(s.eye(3)[:,0],t),(r,s.eye(3)[:,1]),(r,t)]:
    N=i.cross(j)
    point=N/sum(N)
    print("squares",numeric(point),"w",numeric([point.dot(D)]))

# Exact block and real-sign checks for the auxiliary claims about degree five.
assert s.factor(T.det().subs(c,-3*(a+b))-96*(a-b)**2*(a+b)) == 0
assert s.expand(U.det().subs(c,-a-b)+48*a*(a+2*b)**2)==0
for rows in ((0,1),(0,2)):
    print("degree five minor",s.factor(U.extract(list(rows),[1,2]).det()))
h,j=s.symbols('h j')
P=16*h**3+42*h**2+20*h+40*j+2
Q=14*h**2+28*h+8*j+6
assert s.cancel((f+g)-P.subs({h:a+b,j:a*b}))==0
assert s.cancel((f-g)/(a-b)-Q.subs({h:a+b,j:a*b}))==0
assert s.expand(P-5*Q-4*(4*h+1)*(h*h-2*h-7))==0
print("exact elimination",s.factor(P-5*Q))
from fractions import Fraction as F
def add(I,J):return (I[0]+J[0],I[1]+J[1])
def mul(I,J):
    l=[i*j for i in I for j in J]
    return (min(l),max(l))
def bounds(poly,aa,bb):
    result=(0,0)
    for (i,k),co in s.Poly(poly,a,b).terms():
        piece=(int(co),)*2
        for _ in range(i):piece=mul(piece,aa)
        for _ in range(k):piece=mul(piece,bb)
        result=add(result,piece)
    return result
def sign(poly):
    left,right=bounds(poly,aa,bb)
    if left>0:return 1
    if right<0:return -1
    assert left==right==0
    return 0
L=F(14142135623,10**10)
H=L+F(1,10**10)
assert 0<L**2<2<H**2
for sgn in (1,-1):
    lo,hi=(L,H) if sgn==1 else (-H,-L)
    dl,dh=89+60*lo,89+60*hi
    den=10**8
    from math import isqrt
    def down(q):return F(isqrt(q.numerator*den**2//q.denominator),den)
    ll,rr=down(dl),down(dh)+F(1,den)
    assert 0<ll**2<=dl<=dh<rr**2
    aa=((1+2*lo+ll)/2,(1+2*hi+rr)/2)
    bb=((1+2*lo-rr)/2,(1+2*hi-ll)/2)
    assert bb[1]<0
    if sgn==-1:
        assert F(1,10)<aa[0]<aa[1]<F(11,100)
        print("second cone simple with 0.1 < a < 0.11, b < 0")
        continue
    assert 8<aa[0]<aa[1]<9
    for i,k,test in [(s.eye(3)[:,0],s.eye(3)[:,1],[0,0,1,1]),(s.eye(3)[:,0],t,[0,1,1,-1]),(r,s.eye(3)[:,1],[-1,0,1,-1]),(r,t,[1,1,1,1])]:
        N=i.cross(k)
        sig=sign(sum(N))
        assert sig!=0
        signs=[sign(e)*sig for e in [*N,N.dot(D)]]
        assert signs==test
        print("certified signs of x^2, y^2, z^2, w",signs)
print("All symbolic and rational interval checks passed")
