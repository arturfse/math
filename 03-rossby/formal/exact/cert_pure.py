"""Same certificate for G = 2(x^2-y^2): variables z, c = x^2 - y^2."""
from fractions import Fraction as Fr
from poly import Poly
from linalg import solve
z, c = Poly.var(2, 0), Poly.var(2, 1); one = Poly.const(2, 1)
def dz(p): return Poly(2, {(k[0]-1, k[1]): v*k[0] for k, v in p.c.items() if k[0]})
def dc(p): return Poly(2, {(k[0], k[1]-1): v*k[1] for k, v in p.c.items() if k[1]})
Gzz, Gzc, Gcc = one - z*z, z*c*(-2), (one - z*z)*4 - c*c*4
gz = lambda H: Gzz*dz(H) + Gzc*dc(H)
gc = lambda H: Gzc*dz(H) + Gcc*dc(H)
div_z = lambda H: gz(H) - z*H*2
div_c = lambda K: gc(K) - c*K*6
F = c*2; E1, E3 = gz(F), gc(F)
def monos(d): return [Poly(2, {(i, j): 1}) for j in range(d//2+1) for i in range(d-2*j+1)] if d >= 0 else []
for d in range(1, 8):
    cols = [("H1", p) for p in monos(d)] + [("K1", p) for p in monos(d)] + [("H0", p) for p in monos(d)] + [("K0", p) for p in monos(d)]
    eqs = {}
    for j, (k, p) in enumerate(cols):
        es = {"H1": {1: E1*p, 2: div_z(p)}, "K1": {1: E3*p, 2: div_c(p)}, "H0": {2: E1*p, 3: div_z(p)}, "K0": {2: E3*p, 3: div_c(p)}}[k]
        for t, e in es.items():
            for mo, v in e.c.items(): eqs.setdefault((t,)+mo, {})[j] = v
    rhs = {1: F*(F*F - one*4)*4, 2: F*F*12 - one*16, 3: F*3}
    keys = sorted(set(eqs) | {(t,)+k for t in rhs for k in rhs[t].c})
    sol = solve([eqs.get(k, {}) for k in keys], [rhs[k[0]].c.get(k[1:], 0) for k in keys])
    if sol is None: print(d, None); continue
    out = {}
    for j, (k, p) in enumerate(cols):
        if sol.get(j, 0): out[k] = out.get(k, Poly(2)) + p*sol[j]
    print(d, {k: p.show(["z", "c"]) for k, p in out.items()}); break
