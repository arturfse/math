"""Reproduce the two polylines in paper.tex using the exact coefficient arrays."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import exact

ROOT = Path(__file__).resolve().parents[1]


def point(poly, x, radius):
    lo = hi = 0
    a, q = x.numerator, x.denominator
    for v in reversed(poly):
        lo, hi = v+min(a*lo, a*hi)//q, v+exact.ceildiv(max(a*lo, a*hi), q)
    return lo-radius, hi+radius


def six(x):
    y = round(x*10**6)
    return ("-" if y < 0 else "")+str(abs(y)//10**6)+"."+str(abs(y)%10**6).zfill(6)


def make():
    p = exact.polynomial(exact.weights(*exact.beta_interval()), exact.moments())
    d = exact.deriv(p)

    def g(x):
        l, h = point(p, x, exact.S >> 139)
        a, b = point(d, x, exact.S >> 139)
        exact.check(a > 0 and l > 0, "figure domain")
        return Q(a, h), Q(b, l)

    g1 = g(Q(1))
    for zoom, num in ((False, 96), (True, 64)):
        rows, points = [], []
        for i in range(num+1):
            t = Q(i, 16) if not zoom else Q(5*i, 16)
            x = t-3 if not zoom else 1+t/1000
            lo, hi = g(x)
            if zoom:
                lo, hi = 100000*(lo-g1[1]), 100000*(hi-g1[0])
            exact.check(six(lo) == six(hi), "plot rounding")
            points.append("("+six(t)+","+six(lo)+")")
        for i in range(0, len(points), 3):
            rows.append(" ".join(points[i:i+3]))
        yield "\n".join(rows)


def main():
    tex = (ROOT.parent / "paper.tex").read_text(encoding="utf-8")
    for tag, coords in zip(("profile", "detail"), make()):
        if "--print" in sys.argv:
            print("% BEGIN "+tag+"\n"+coords+"\n% END "+tag)
        else:
            body = tex.split("% BEGIN "+tag+"\n", 1)[1].split("\n% END "+tag, 1)[0]
            exact.check(body == coords, "plot "+tag)
    if "--print" not in sys.argv:
        print("PASS figure")


if __name__ == "__main__":
    main()
