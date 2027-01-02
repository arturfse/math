"""Certificate: V1 = H1 grad z + K1 grad c,  V0 = H0 grad z + K0 grad c on S^2,  c = sqrt2 (x^2-y^2),
   F = z + (3z^2-1)/2 + c,  with   dF.V1 = 4F(F^2-4),  div V1 + dF.V0 = 12F^2-16,  div V0 = 3F."""
from fractions import Fraction as Fr
from poly import Poly
from linalg import solve
z, c = Poly.var(2, 0), Poly.var(2, 1); one = Poly.const(2, 1)
def dz(p): return Poly(2, {(k[0]-1, k[1]): v*k[0] for k, v in p.c.items() if k[0]})
def dc(p): return Poly(2, {(k[0], k[1]-1): v*k[1] for k, v in p.c.items() if k[1]})
Gzz, Gzc, Gcc = one - z*z, z*c*(-2), (one - z*z)*8 - c*c*4
def dgrad_z(H): return Gzz*dz(H) + Gzc*dc(H)          # grad H . grad z
def dgrad_c(H): return Gzc*dz(H) + Gcc*dc(H)          # grad H . grad c
def div_z(H): return dgrad_z(H) - z*H*2               # div(H grad z)
def div_c(K): return dgrad_c(K) - c*K*6               # div(K grad c)
F = z + (z*z*3 - one)*Fr(1, 2) + c
E1, E3 = dgrad_z(F), dgrad_c(F)
def monos(d): return [Poly(2, {(i, j): 1}) for j in range(d//2+1) for i in range(d-2*j+1)] if d >= 0 else []
def find(dH1, dK1, dH0, dK0):
    cols = [("H1", p) for p in monos(dH1)] + [("K1", p) for p in monos(dK1)] + \
           [("H0", p) for p in monos(dH0)] + [("K0", p) for p in monos(dK0)]
    eqs = {}
    for j, (k, p) in enumerate(cols):
        es = {"H1": {1: E1*p, 2: div_z(p)}, "K1": {1: E3*p, 2: div_c(p)},
              "H0": {2: E1*p, 3: div_z(p)}, "K0": {2: E3*p, 3: div_c(p)}}[k]
        for t, e in es.items():
            for mo, v in e.c.items(): eqs.setdefault((t,)+mo, {})[j] = v
    rhs = {1: F*(F*F - one*4)*4, 2: F*F*12 - one*16, 3: F*3}
    keys = sorted(set(eqs) | {(t,)+k for t in rhs for k in rhs[t].c})
    sol = solve([eqs.get(k, {}) for k in keys], [rhs[k[0]].c.get(k[1:], 0) for k in keys])
    if sol is None: return None
    out = {}
    for j, (k, p) in enumerate(cols):
        if sol.get(j, 0): out[k] = out.get(k, Poly(2)) + p*sol[j]
    return out
if __name__ == "__main__":
    for d in range(2, 9):
        r = find(d, d-1, d-2, d-3)
        print(d, r is not None)
        if r:
            for k, p in r.items(): print(" ", k, "=", p.show(["z", "c"]))
            H1, K1, H0, K0 = (r.get(k, Poly(2)) for k in ("H1", "K1", "H0", "K0"))
            print("  check:", E1*H1 + E3*K1 == F*(F*F-one*4)*4, div_z(H1)+div_c(K1)+E1*H0+E3*K0 == F*F*12-one*16, div_z(H0)+div_c(K0) == F*3)
            break
