"""Exact check of the closed moment formula for f* = x3 + W, W = (3x3^2-1)/2 + sqrt2 (x1^2-x2^2):
   M_m(f*) = 2^m (m!)^2/(2m+1)! * [v^m] (1-16 v^2)^(-1/2)   and the same for G = 2(x1^2-x2^2)."""
from fractions import Fraction as Fr
from math import factorial, comb
from moments import moment
def closed(m):
    if m % 2: return Fr(0)
    k = m//2
    return Fr(16**k*factorial(2*k)**2*comb(2*k, k), factorial(4*k+1))
def G(m):   # 2(x1^2-x2^2) = x^T A x, A = diag(2,-2,0), no linear part: average of (2(1-z^2)cos 2phi)^m
    if m % 2: return Fr(0)
    k = m//2
    iz = Fr(4**m*factorial(m)**2, factorial(2*m+1))      # (1/2) int (1-z^2)^m dz
    return 2**m*iz*Fr(comb(2*k, k), 4**k)
pt = [Fr(11,2), Fr(-21,4), Fr(1), Fr(1)]
print(all(moment(m).subs(pt) == closed(m) == G(m) for m in range(0, 15)))
