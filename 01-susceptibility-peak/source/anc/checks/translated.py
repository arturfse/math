"""Cross-check with translated Taylor polynomials.

    uv run --python 3.12 --with python-flint==0.9.0 python -BO checks/translated.py

No imports from other checkers. The manuscript is read only after the new enclosures
have been computed. All sign decisions use strict inequalities between balls.
"""
import re
from pathlib import Path
from math import factorial
from flint import arb, arb_poly, ctx
import flint

ctx.prec = 1152
N, L = 472, 1700
PI = arb.pi()
ETA = 3 * arb(2)**(270-N-1) * (N+1)**3
E = arb(0, ETA)


def need(test, what):
    if not test:
        raise ArithmeticError(what)


def moments():
    # Bound K_j by (3/4)^(j-1) j!/8. Only positive operations here.
    k = [arb(0), arb(1)/8]
    upper = k[1]
    w = [arb(1)]
    major = [arb(1)]
    for j in range(1, L+1):
        if j > 1:
            upper *= arb(3*j)/4
            convolution = 2*sum(k[i]*k[j-i] for i in range(1, (j+1)//2))
            if j % 2 == 0:
                convolution += k[j//2]**2
            k.append((3*j-4)*k[-1]/4+convolution)
        scale = 4*PI.sqrt() / ((arb(2).sqrt())**j * (arb(3*j-1)/2).gamma())
        w.append(scale*k[j])
        major.append(scale*upper)
    need(all(0 < x < 1 for x in major[1:6]), "first majorants")
    need(4*N+1+3*(L-1) < 6*(L-3), "two-step tail ratio")
    # I_s = integral x^(s/2-1) exp(-x^3/6) dx / sqrt(2 pi).
    ii = [None]
    for s in range(1, 4*N+2+3*L):
        if s <= 6:
            ii.append(arb(6)**(arb(s)/6)*(arb(s)/6).gamma()/(3*(2*PI).sqrt()))
        else:
            ii.append(ii[s-6]*(s-6))
    f = [None, None]
    for m in range(2, 2*N+3):
        j0 = 2*m-3
        t = sum(a*ii[j0+3*j] for j, a in enumerate(w))
        rad = sum(major[j]*ii[j0+3*j] for j in (L-1, L))
        f.append(t+arb(0, rad))
    need(f[3].contains(2), "third moment")
    return f


def polynomial(f):
    fac = [factorial(i) for i in range(N+1)]
    a = []
    for n in range(N+1):
        a.append(sum((-1)**k*f[2+2*n-3*k] /
                     (2**(n-k)*fac[n-2*k]*fac[k]) for k in range(n//2+1)))
    need(6*(4*3+4*32**3)*11**167 < 3*4**167*2**270, "circle")
    need(3*(N+2)**3 < 4*(N+1)**3, "Cauchy ratio")
    need(ETA < arb(2)**-170, "Taylor truncation")
    norm = sum(abs(c)*3**n*max(1, n**3) for n, c in enumerate(a))
    need(norm < 2**24, "polynomial norm")
    err = 4*norm*ETA+2*ETA**2
    need(err < arb(2)**-144, "determinant error")
    p = arb_poly(a)
    d = p.derivative()
    h = p*d.derivative()-d*d
    return p, d, h, h.derivative(), arb(0, err)


def cover(q, error, a, b, label):
    # All endpoints are dyadic. Test q(c+h*t) for -1 <= t <= 1.
    todo = [(arb(a)/8, arb(b)/8, 0)]
    accepted = []
    while todo:
        lo, hi, depth = todo.pop()
        mid = (lo+hi)/2
        coeff = q(arb_poly([mid, (hi-lo)/2])).coeffs()
        margin = coeff[0]-sum(abs(v) for v in coeff[1:])+error
        if margin > 0:
            accepted.append(margin*PI/32)
        else:
            need(depth < 16, "cover " + label)
            todo.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
    lower = min(int((x*10**10).lower().floor().unique_fmpz()) for x in accepted)
    need(lower > 0, "positive margin")
    print(label, "endpoints x8", a, b, "pieces", len(accepted),
          "lower bound for Phi normalization x10^10", lower)


def compare(values, h, he):
    tex = (Path(__file__).resolve().parents[2]/"paper.tex").read_text(encoding="utf-8")
    keys = [r"\ls", r"\gs", r"\fs", r"\cs"]
    for key, val in zip(keys, values, strict=True):
        pattern = re.escape(r"\("+key+r"\)&")+r"(\d+)&(\d+)&(\d+)\\\\"
        [(digits, a, b)] = re.findall(pattern, tex)
        scale = 10**int(digits)
        need(int(a) < val*scale < int(b), "table "+key)
        if key == r"\ls":
            left = (h(arb(int(a))/scale)+he)*PI/32
            right = (h(arb(int(b))/scale)+he)*PI/32
            need(left > 0 and right < 0, "narrow bracket")
            print("H_Phi at printed endpoints", left.str(14), right.str(14))
    print("PASS strict containment in four printed rows")


def main():
    print("python-flint", flint.__version__, "FLINT", flint.__FLINT_VERSION__)
    print("degree", N, "excursion cutoff", L, "precision", ctx.prec)
    p, d, h, hp, he = polynomial(moments())
    cover(h, he, -24, 8, "H")
    cover(-hp, he, 7, 9, "-H'")
    cover(-h, he, 9, 24, "-H")
    f3 = p(3)+E
    need(f3 > 35 and (2*PI).sqrt()*f3 > 88, "right-tail entry point")
    print("f(3)", f3.str(32))
    print("g'(1)", ((h(1)+he)/(p(1)+E)**2).str(32))
    lo, hi = arb(0), arb(2)
    need(h(lo)+he > 0 and h(hi)+he < 0, "initial bracket")
    for _ in range(128):
        m = (lo+hi)/2
        t = h(m)+he
        if t > 0:
            lo = m
        else:
            need(t < 0, "bisection")
            hi = m
    x = (lo+hi)/2 + arb(0, (hi-lo)/2)
    f = p(x)+E
    g, c = (d(x)+E)/f, -(hp(x)+he)/f**2
    need(c > 0 and f > g > 0, "peak signs")
    data = (x, g, f, c)
    for label, y in zip(("lambda", "g", "f", "-g''"), data, strict=True):
        print(label, y.str(34))
    print("peak gain", (g-(d(1)+E)/(p(1)+E)).str(28))
    compare(data, h, he)
    return dict(zip(("lambda", "g", "f", "-g''"), data, strict=True))


if __name__ == "__main__":
    main()
