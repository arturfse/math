"""Integer certificate. Run with Python 3.8+ and no third-party packages."""
from fractions import Fraction as Q
from math import factorial as fac, isqrt

J, N, S = 900, 384, 1 << 1320


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def ceildiv(x, y):
    return -((-x) // y)


def analytic_bounds():
    # Truncation estimates for the compact interval only.
    check(2**42*Q(3, 8)**200/1180 < Q(1, 2**180), "space")
    check(2**23*10**10*Q(3, 8)**170 < Q(1, 2**180), "series")
    check(4*(1+16**4)*Q(11, 4)**118 < 2**207, "circle")
    check(3*2**207*385**3*2**150 < 2**385, "Cauchy")
    eta = Q(1, 2**139)
    check(2*Q(1, 2**180)+Q(1, 2**150)+Q(1, 2**140) < eta, "eta")
    check(4*2**20*eta+2*eta**2 < Q(1, 2**110), "products")


def beta_interval():
    # pi/4 = 4 atan(1/5) - atan(1/239).
    def atan(q):
        return sum((-1)**i*S//((2*i+1)*q**(2*i+1)) for i in range(320))
    p = 16*atan(5)-4*atan(239)
    check(5**641 > S and 7*(p+6500) < 22*S, "pi")
    return isqrt((p-6500)*S//2), isqrt((p+6500)*S//2)+1


def weights(bl, bh):
    # U[j] = 8^j K_j for j >= 1. U[0] is unused.
    u, w = [0, 1], [(S, S)]
    for j in range(1, J+1):
        if j >= 2:
            conv = sum(u[i]*u[j-i] for i in range(1, j))
            u.append(2*(3*j-4)*u[-1]+conv)
            check(j*u[j] <= (6*j*(j-1)+5)*u[j-1], "ratio")
        v = 4*4**j*2**(j//2)*u[j]
        if j % 2:
            lo, hi, d = 2*v*bl, 2*v*bh, fac((3*j-3)//2)
        else:
            m = (3*j-2)//2
            lo = hi = v*4**m*fac(m)*S
            d = fac(2*m)
        w.append((lo//d, ceildiv(hi, d)))
    check(w[-1][1]+w[-2][1] < S*10**10, "last two weights")
    return w


def moments():
    # Enclose exp(alpha), then B_s, then M_s. Scale S throughout.
    el = eh = lo = hi = S
    for j in range(1, 3501):
        lo, hi = 2048*lo//(3*j), ceildiv(2048*hi, 3*j)
        el, eh = el+lo, eh+hi
    eh += hi
    b = [(0, S)]*15006
    for s in reversed(range(15000)):
        lo, hi = b[s+6]
        b[s] = ((S+4096*lo)//(s+1), ceildiv(S+4096*hi, s+1))
    return [(l*S//eh, ceildiv(h*S, el)) for l, h in b[:3*J+4*N+1]]


def polynomial(w, m):
    t = []
    for r in range(2*N+1):
        lo = sum(l*m[2*r+3*j][0] for j, (l, h) in enumerate(w))
        hi = sum(h*m[2*r+3*j][1] for j, (l, h) in enumerate(w))
        t.append((lo//S, ceildiv(hi, S)))
    p = []
    error = norm = 0
    for n in range(N+1):
        lo = hi = 0
        for k in range(n//2+1):
            a, b = t[2*n-3*k]
            v = 128**(n-2*k)*(-8)**k
            d = fac(n-2*k)*fac(k)
            lo += min(a*v, b*v)//d
            hi += ceildiv(max(a*v, b*v), d)
        p.append(lo)
        weight = 3**n*max(1, n**3)
        error += weight*(hi-lo)
        norm += weight*abs(lo)
    check(0 <= error*2**140 < S and norm < S*2**20, "coefficients")
    return p


def deriv(p):
    return [i*p[i] for i in range(1, len(p))]


def numerator(p, d):
    h = [0]*(2*N-1)
    for u, v, sign in ((p, deriv(d), 1), (d, d, -1)):
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                h[i+j] += sign*a*b
    return h


def bernstein(p, a, b, sign, target, name):
    check(a < b and sign in (-1, 1), "Bernstein domain")
    check(name in ("H", "H'") and len(p) == 2*N-1-(name == "H'"),
          "Bernstein degree")
    den, r = [1], [sign*p[-1]]
    for v in reversed(p[:-1]):
        den = [8*(x+y) for x, y in zip(den+[0], [0]+den)]
        r = [a*x+b*y+sign*v*z for x, y, z in zip(r+[0], [0]+r, den)]
    lower = min(10**8*x//(S*S*z) for x, z in zip(r, den))
    check(lower == target > 1000, "Bernstein")
    print("Bernstein", name, sign, a, b, 8, len(p)-1, 10**8, lower)


def value(p, a, b, q, error):
    # Horner on [a/q,b/q]. The argument must be nonnegative.
    check(0 <= a <= b and q > 0 and error >= 0, "Horner domain")
    lo = hi = 0
    for v in reversed(p):
        lo, hi = v+min(a*lo, b*lo)//q, v+ceildiv(max(a*hi, b*hi), q)
    return lo-error, hi+error


def enclose(data, name, a, b, target, width=1, scale=10**18):
    check(name not in data and width > 0 and scale > 0, "row")
    data[name] = (a, b)
    check(target <= a*scale <= b*scale <= target+width, name)
    print(name, "x", scale, target, target+width)


def isolate(p, h, e, e2, r, x):
    check(value(p, 3, 3, 1, e)[0] > 11*S, "Phi(3)")
    check(value(h, x, x, r, e2)[0] > 0, "left endpoint")
    check(value(h, x+1, x+1, r, e2)[1] < 0, "right endpoint")


def main():
    analytic_bounds()
    bl, bh = beta_interval()
    p = polynomial(weights(bl, bh), moments())
    d = deriv(p)
    h = numerator(p, d)
    hp = deriv(h)
    bernstein(h, -24, 8, 1, 98266, "H")
    bernstein(hp, 7, 9, -1, 57636625, "H'")
    bernstein(h, 9, 24, -1, 17212082, "H")
    e, e2 = S >> 139, (S*S) >> 110
    r, x = 10**27, 1008817680289224291912063856
    isolate(p, h, e, e2, r, x)
    print("Phi 3 > 11")
    data = {"lambda": (Q(x, r), Q(x+1, r))}
    print("lambda x", r, x, x+1)
    l, u = value(p, x, x+1, r, e)
    a, b = value(d, x, x+1, r, e)
    y, z = value(hp, x, x+1, r, e2)
    check(l > 0 and a > 0 and z < 0, "signs at peak")
    f0, f1 = Q(4*l, bh), Q(4*u, bl)
    g0, g1 = Q(a, u), Q(b, l)
    c0, c1 = Q(-z, u**2), Q(-y, l**2)
    enclose(data, "g", g0, g1, 1134890488069183332694122077, 4, r)
    enclose(data, "f", f0, f1, 5403697785910703187)
    enclose(data, "-g''", c0, c1, 398820358094747696)
    print("PASS exact")
    return data, p, h


if __name__ == "__main__":
    main()
