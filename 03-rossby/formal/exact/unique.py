"""Exact algebra behind: moments 2..9 determine the invariants (p,q,r,s), up to one exceptional pair."""
from fractions import Fraction as Fr
from poly import Poly
from moments import moment
M = {m: moment(m) for m in range(2, 12)}
# variables of the difference computation: p,s common; (q,r) versus (q1,r1)
# work in Q[p,q,r,s,d] with r1 = r + d, q1 = q - 21/4 d  (forced by M3)
n = 5
P_, Q_, R_, S_, D_ = (Poly.var(n, i) for i in range(5))
def at(m, q, r, p=P_, s=S_): return M[m].subs([p, q, r, s])
def diff(m, p=P_, s=S_): return at(m, Q_ - D_*Fr(21, 4), R_ + D_, p, s) - at(m, Q_, R_, p, s)
nm = ["p", "q", "r", "s", "d"]
c = lambda v: Poly.const(n, v)
print("M3:", diff(3).show(nm))
print("M5:", diff(5).show(nm), "   <- factor (p-11/2)*d")
print("M7 at p=11/2:", diff(7, c(Fr(11, 2))).show(nm), "   <- factor (s-1)*d")
d6, d8 = diff(6, c(Fr(11, 2)), c(1)), diff(8, c(Fr(11, 2)), c(1))
print("M6 at p=11/2,s=1:", d6.show(nm)); print("M8 at p=11/2,s=1:", d8.show(nm))
# K = q + 21/4 r, sum = 2r + d
K = Q_ + R_*Fr(21, 4); T = R_*2 + D_
for a, e in ((6, d6), (8, d8)):
    # e = d*(x K + y T): solve for x,y
    x = e.c.get((0, 1, 0, 0, 1), 0); y = e.c.get((0, 0, 0, 0, 2), 0)
    print(f"M{a}: d*({x} K + {y} T) ok:", e == D_*(K*x + T*y))
q9 = at(9, R_*Fr(-21, 4), R_, c(Fr(11, 2)), c(1)); print("M9 on q=-21r/4, p=11/2, s=1:", q9.show(nm))
q11 = at(11, R_*Fr(-21, 4), R_, c(Fr(11, 2)), c(1)); print("M11 same line:", q11.show(nm))
print("M9 =", M[9].show(["p", "q", "r", "s"]))
