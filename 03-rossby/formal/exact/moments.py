"""Moments of f = b.x + x^T A x on S^2 (|b|=1, tr A=0) in the invariants
   p = tr A^2, q = tr A^3, r = b^T A b, s = b^T A^2 b."""
from fractions import Fraction as Fr
from math import factorial
from poly import Poly
NV = 4
p, q, r, s = (Poly.var(NV, i) for i in range(4))
NAMES = ["p", "q", "r", "s"]
P, Q, S = p*Fr(1, 2), q*Fr(1, 3), s - p*Fr(1, 2)
def dfact(n):
    x = 1
    while n > 1: x *= n; n -= 2
    return x
def smul(a, b, K):
    out = [Poly(NV) for _ in range(K+1)]
    for i, x in enumerate(a):
        if x.is_zero(): continue
        for j, y in enumerate(b):
            if i+j > K: break
            if not y.is_zero(): out[i+j] = out[i+j] + x*y
    return out
def spow_half(j, K):
    """(1 - P t^2 - Q t^3)^(-j-1/2) as a series in t up to t^K."""
    u = [Poly(NV) for _ in range(K+1)]
    if K >= 2: u[2] = P
    if K >= 3: u[3] = Q
    res = [Poly(NV) for _ in range(K+1)]; res[0] = Poly.const(NV, 1)
    term = [Poly(NV) for _ in range(K+1)]; term[0] = Poly.const(NV, 1)
    a = Fr(2*j+1, 2); k = 0
    while True:
        k += 1
        if 2*k > K: break
        term = smul(term, u, K)
        term = [x*((a+k-1)/k) for x in term]
        res = [x+y for x, y in zip(res, term)]
    return res
def moment(m):
    tot = Poly(NV)
    for j in range(m//2+1):
        K = m-2*j
        N = [Poly.const(NV, 1)] + ([r] if K >= 1 else []) + ([S] if K >= 2 else [])
        ser = spow_half(j, K)
        for _ in range(j): ser = smul(ser, N, K)
        tot = tot + ser[K]*Fr(1, 8**j*factorial(j)*dfact(2*m-2*j+1))
    return tot*(factorial(m)*2**m)
if __name__ == "__main__":
    for m in range(1, 9):
        print(f"M{m} =", moment(m).show(NAMES))
