"""Independent check via whole-line gamma integrals and Arb subdivision.

Uses the linear recurrence in section 6 of the paper.
Requires python-flint 0.9.0. All numbers used for decisions are exact or balls.
"""
from fractions import Fraction as Q
import flint
from flint import arb, arb_poly, ctx, fmpz

ctx.prec = 896
N, L = 448, 1600
RADIUS = 3 * arb(120).exp() * (N+1)**3 * (arb(3)/5)**(N+1)
ERROR = arb(0, RADIUS)


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def scalar_checks():
    # Compare independently generated excursion constants.
    k = [Q(-1, 2)]
    for j in range(1, 101):
        k.append((3*j-4)*k[-1]/4+sum(k[i]*k[j-i] for i in range(1, j)))
        if j >= 2:
            check(k[j]/k[j-1] <= Q(3*(j-1), 4)+Q(5, 8*j), "K bound")
        if j >= 4:
            delta = j-2-(3*j-3)*(3*j-5)*(3*j-7)*k[j-2]/(48*k[j])
            check(0 < j*delta < 2, "delta bound")
    return k


def exact_quotient(a, b):
    q, r = divmod(a, b)
    check(r == 0, "integer recurrence")
    return q


def coefficients(k):
    # Janson (4)-(5), j >= 1. A_j=16^j Gamma(3j+1/2)/(j! Gamma(j+1/2)).
    # U_j=16^j gamma_j/j!=2*576^j K_j. The zero slot of U is unused.
    a, u = [fmpz(1)], [fmpz(0)]
    w = [arb(1)]
    for j in range(1, L+1):
        a.append(exact_quotient(a[-1]*12*(6*j-5)*(6*j-1), j))
        v = exact_quotient(12*j*a[j], 6*j-1)
        v -= sum(a[i]*u[j-i] for i in range(1, j))
        check(v > 0, "Louchard coefficient")
        u.append(v)
        if j < len(k):
            check(v*k[j].denominator == 2*576**j*k[j].numerator, "weights")
        denominator = (576*arb(2).sqrt())**j * (arb(3*j-1)/2).gamma()
        w.append(2*arb.pi().sqrt()*arb(v)/denominator)
    check(sum(w)+w[-1]+w[-2] < 4, "Psi(1)")
    return w


def polynomial(k):
    w = coefficients(k)
    integrals = [None]
    for s in range(1, 7):
        z = arb(s)/6
        integrals.append(arb(6)**z*z.gamma()/(3*(2*arb.pi()).sqrt()))
    kmax = 2*N+2
    for s in range(7, 2*kmax+3*L-2):
        integrals.append((s-6)*integrals[s-6])
    row = []
    for k in range(2, kmax+1):
        terms = [v*integrals[2*k+3*j-3] for j, v in enumerate(w)]
        row.append(sum(terms)+arb(0, terms[-1]+terms[-2]))
    check(row[1].contains(2), "f3(0)")
    prev = [arb(0)]*len(row)
    a = [row[0]]
    for n in range(1, N+1):
        old = row
        row = [(old[i+2]/2-prev[i+1])/n for i in range(len(old)-2)]
        prev = old
        a.append(row[0])
    return arb_poly(a)


def local(p, center):
    result = [p(arb_poly([center, 1]))]
    for _ in range(3):
        result.append(result[-1].derivative())
    return result


def evaluate(polys, y):
    f, a, b, c = [p(y)+ERROR for p in polys]
    return f, a, f*b-a*a, f*c-a*b


def cover(p, left, right, mode):
    # left and right are integers in units of 1/8. All centers are dyadic.
    polys = local(p, arb(left+right)/16)
    todo, count = [(arb(0), arb(right-left)/16)], 0
    while todo:
        y, h = todo.pop()
        _, _, sign, slope = evaluate(polys, y+arb(0, h))
        if (sign, -slope, -sign)[mode] > 0:
            count += 1
        else:
            check(h > arb(2)**-30, "unresolved sign")
            todo.extend(((y-h/2, h/2), (y+h/2, h/2)))
    print("cover x 8", left, right, ("H", "-Hprime", "-H")[mode], "leaves", count)


def verify(data, label, ball, num, width=1, power=18):
    check(label not in data, "duplicate")
    data[label] = ball
    scaled = ball*10**power
    check(num < scaled and scaled < num+width, label)
    print(label, "x", 10**power, num, num+width)


def main():
    print("python-flint", flint.__version__, "FLINT", flint.__FLINT_VERSION__)
    check(RADIUS*10**38 < 1, "Cauchy tail")
    k = scalar_checks()
    p = polynomial(k)
    for a, b, mode in [(-24, -8, 0), (-8, 8, 0), (7, 9, 1), (9, 24, 2)]:
        cover(p, a, b, mode)
    f3 = evaluate(local(p, 3), arb(0))[0]
    check(f3 > 35 and (2*arb.pi()).sqrt()*f3 > 88, "f at 3")
    polys = local(p, 1)
    lo, hi = arb(0), arb(1)/8
    for _ in range(106):
        y = (lo+hi)/2
        h = evaluate(polys, y)[2]
        if h > 0:
            lo = y
        else:
            check(h < 0, "bisection")
            hi = y
    root = (lo+hi)/2 + arb(0, (hi-lo)/2)
    f, a, _, slope = evaluate(polys, root)
    check(f > 0 and slope < 0, "peak signs")
    g, c = a/f, -slope/f**2
    data = {}
    verify(data, "lambda", 1+root, 1008817680289224291912063856, 1, 27)
    verify(data, "g", g, 1134890488069183332694122077, 4, 27)
    verify(data, "f", f, 5403697785910703187)
    verify(data, "-g''", c, 398820358094747696)
    print("PASS Arb")
    return data


if __name__ == "__main__":
    main()
