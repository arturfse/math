"""Finite polynomial checks from Section 3, using coefficients in increasing order."""
from math import comb

def add(a,b):
    v=[0]*max(len(a),len(b))
    for i,c in enumerate(a): v[i]+=c
    for i,c in enumerate(b): v[i]+=c
    return v

def prod(*args):
    v=[1]
    for g in args:
        if isinstance(g,int): g=[g]
        p=[0]*(len(v)+len(g)-1)
        for i,x in enumerate(v):
            for j,y in enumerate(g):
                p[i+j]+=x*y
        v=p
    return v

def shift(g,x):
    return [sum(c*comb(j,i)*x**(j-i) for j,c in enumerate(g) if j>=i)
            for i in range(len(g))]

def check_grid():
    M=[0,1]
    A=[-21600,11160,-1474,17]
    B=[100800,-105480,31493,-3033,34]
    for c,m0,fac,prime in ((1,20,A,13),(2,15,B,17)):
        h=[[1],[0]]
        for y in range(1,8):
            left=prod([y*(c-2*y-1),2*y],h[-1])
            right=prod(-y*y,[c-y,1],[1-y,1],h[-2])
            h.append(add(left,right))
        if min(shift(prod(-1,h[6]),m0))<=0 or min(shift(h[8],m0))<=0:
            raise ValueError('grid signs')
        expected=(prod(-12,M,M,[-6,1],[-2,1],A) if c==1
                  else prod(-6,M,[-3,1],[1,1],B))
        if h[7]!=expected or any(shift(fac,x)[0]%prime==0 for x in range(prime)):
            raise ValueError('residue test')
        print('c =',c,'threshold =',m0,'signs and factorization at 7 verified modulo',prime)
