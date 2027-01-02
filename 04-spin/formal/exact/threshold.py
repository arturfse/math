"""Reproduce the two order-four exclusions using He’s complementary projection idea.
Source of the idea: abstract archived at https://api.datacite.org/dois/10.5281/zenodo.25119300
Only exact rational arithmetic is used. No code from the unavailable record is needed.
"""
from fractions import Fraction as Q
from math import factorial as f

def require(test, label):
    if not test:
        raise ValueError(label)

def scale(s,X):
    return {ij:s*x for ij,x in X.items() if s*x}

def add(*args):
    ret={}
    for X in args:
        for ij,x in X.items():
            ret[ij]=ret.get(ij,0)+x
    return scale(1,ret)

def product(A,B):
    ret={}
    for (i,k),a in A.items():
        for (m,j),b in B.items():
            if k==m:
                ret[i,j]=ret.get((i,j),0)+a*b
    return scale(1,ret)

def trace(A):
    return sum(x for (i,j),x in A.items() if i==j)

def frame(N):
    # Unnormalized monomials X^i Y^(N-i). This basis avoids square roots.
    d=N+1
    H=[f(i)*f(N-i) for i in range(d)]
    def adjoint(A):
        return {(j,i):x*Q(H[i],H[j]) for (i,j),x in A.items()}
    def flip(A):
        # Linear transpose conjugated by the anti-diagonal spin metric.
        return {(N-j,N-i):(-1)**(i+j)*x*Q(H[i],H[j]) for (i,j),x in A.items()}
    I={(i,i):Q(1) for i in range(d)}
    Z=scale(1,{(i,i):i-Q(N,2) for i in range(d)})
    P={(i+1,i):Q(N-i) for i in range(N)}
    M=adjoint(P)
    c=Q(N*(N+2),4)
    T=[I,Z,P,M,add(product(Z,Z),scale(-c/3,I)),product(P,P),product(M,M)]
    T.extend(add(product(Z,X),product(X,Z)) for X in (P,M))
    gram=[[trace(product(adjoint(A),B)) for A in T] for B in T]
    require(all((x>0 if i==j else x==0) for i,row in enumerate(gram)
                for j,x in enumerate(row)), 'degree-two Gram matrix')
    def conj(A,X):
        return product(product(A,X),adjoint(A))
    def casimir(X):
        return add(conj(Z,X),scale(Q(1,2),add(conj(P,X),conj(M,X))))
    eigenvalues=[]
    X=I
    for k in range(d):
        # J_+^k is a highest vector in the rank-k component.
        x=c-Q(k*(k+1),2)
        e=1+3*x/c+5*(x*x-x/2-c*c/3)/(2*c*c/3-c/2)
        require(X and casimir(X)==scale(x,X),('Casimir',N,k))
        require(flip(X)==scale((-1)**k,X),('spin flip',N,k))
        image=add(*(scale(Q(d,gram[i][i]),conj(U,X)) for i,U in enumerate(T)))
        require(image==scale(e,X),('normalized tensor sum',N,k))
        eigenvalues.append((x,e if k else d-9))
        X=product(P,X)
    print('N=%d: nine tensor norms, spin flip, Casimir and projection scalings agree.'%N)
    return eigenvalues

def solve(A,y):
    # All selected pivots are nonzero for both sizes.
    rows=[list(row)+[val] for row,val in zip(A,y)]
    for i in range(len(rows)):
        p=rows[i][i]
        require(p!=0,'zero pivot')
        rows[i]=[x/p for x in rows[i]]
        for j in range(len(rows)):
            if j!=i:
                rows[j]=[x-rows[j][i]*b for x,b in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]

def check_threshold(columns):
    for N,q,h in [(10,Q(-4414,845),Q(-7172,169)),(11,Q(-618,1183),Q(-3672,1001))]:
        eigen=frame(N)
        # columns(N): r=0,2,...,10. Each column gives the multipole powers
        # of a unit mass in channel r via the swap recurrence and the Racah check.
        row=list(columns(N))
        require(len(row)==6 and [r for r,_ in row]==list(range(0,11,2)),'columns')
        totals=[sum((-1)**k*(x if N==10 else 1)*e*e*coeff[k]
                    for k,(x,e) in enumerate(eigen)) for r,coeff in row]
        first=[[Q(1)]+entry[1:5] for r,entry in row]
        b=solve(first[:5],totals[:5])
        require(b[0]==q and q<0 and h<0,'wrong constant')
        for (r,entry),lhs,z in zip(row,totals,first):
            require(lhs==sum(a*x for a,x in zip(b,z))+(h if r==10 else 0),
                    ('complement identity',N,r))
        print('N=%d: subtract sum b_k a_k with b_1,...,b_4 ='%N,*map(str,b[1:]))
        print('N=%d: %s + (%s) w_10 < 0, all six columns checked.'%(N,q,h))

def check_small():
    for n,weights in ((10,{0:1,5:3,10:1}),(11,{0:17,3:55,8:55,11:17})):
        for k in range(4):
            require((n+1)*sum(i**k*w for i,w in weights.items())==
                    sum(weights.values())*sum(i**k for i in range(n+1)),('third order',n,k))
        if n==11:
            from math import prod
            def factor(a):
                return prod((n-i)*(i+1) for i in range(a,a+3))
            require(factor(0)==factor(8),'ladder cancellation')
    def poly(t):
        return t**3-t*t+Q(7,45)*t-Q(1,243)
    require(poly(0)<0<poly(Q(1,10)) and poly(Q(1,2))<0<poly(1),'cubic sign checks')
    require((4*Q(1,3)+12*(1-2*Q(7,45)))/16==Q(3,5),'fourth moment')
    require((Q(1,243)*9)==Q(1,27),'third moment')
    print('Small-spin diagonal moments, ladder factors and the 16-point design checks agree.')
