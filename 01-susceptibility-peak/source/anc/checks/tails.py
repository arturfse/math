"""Independent arithmetic audit of Sections 3 and 4 (standard library).

The two tail proofs are analytic. This program recomputes their constants,
checks the elementary induction, and bounds f(3) separately by lower sums.
No functions or data from the compact-interval proof are used.
"""
from fractions import Fraction as R
from math import factorial, isqrt


def need(test, name):
    if not test:
        raise ArithmeticError(name)


def recurrence(last):
    k = [R(-1, 2)]
    for j in range(1, last+1):
        k.append((3*j-4)*k[-1]/4+sum(k[i]*k[j-i] for i in range(1, j)))
        if j >= 2:
            rho = k[j]/k[j-1]-R(3*(j-1), 4)
            need(rho <= R(5, 8*j) and (j == 2 or rho >= 0), "ratio")
        if j >= 4:
            d = j-2-(3*j-3)*(3*j-5)*(3*j-7)*k[j-2]/(48*k[j])
            need(R(1, 9*(j-2)) <= d < R(2, j), "delta")
    need(k[2]/k[1] == R(5, 8) and k[3]/k[2] == R(3, 2)
         and k[4]/k[3]-R(9, 4) == R(5, 96), "induction base")
    # Both sides of the cleared induction inequality are quadratics.
    cap = 1/(1-R(5, 6)/2)
    for m in (5, 6, 7):
        gap = 6*(m-2)*(m-3)-2*m*(m-3)-2*cap*m*(m-5)
        need(gap == R(4, 7)*((m-6)**2+27), "induction identity")
    return k


def left():
    # Integrate the tangent lower bound against chi-square(1) directly.
    # E[V^m] = (2m-1)!!, sqrt(pi/8) E[V^(7/2)] = 2^2 Gamma(4).
    moments = [1]
    for j in range(1, 6):
        moments.append((2*j-1)*moments[-1])
    linear = moments[3]+4*factorial(3)-R(moments[4], 2)
    quad = -R(moments[4], 4)-R(moments[5], 6)
    need(linear < 0 and quad < 0, "monotonicity in a")
    bound = moments[2]+linear/27+quad/27**2
    need(bound == R(2185, 972) and bound-2 == R(241, 972), "left tail")
    print("left tail, second moment and margin", bound, bound-2)


def right():
    # w_3/w_1 = 5/64. Use pi > 3 and sqrt(3) > 5/3.
    need(12*R(5, 64) < 1 and R(5, 3)**2 < 3, "excursion tail")
    need(R(5, 24)+R(5, 128)*3*R(5, 3) > R(2, 5), "envelope")
    # sqrt(2/3)>102/125, sqrt(2*pi)>12/5, e>8/3.
    need(R(102, 125)**2 < R(2, 3) and R(12, 5)**2 < 6, "Gaussian")
    mass = R(102, 125)-R(2, 3)*R(3, 8)**3/R(12, 5)
    need(mass > R(4, 5) and 32**5 > 75**4
         and R(2, 5)*75*R(4, 5) == 24, "lower bound at three")
    need((R(3, 2)-R(1, 12))**2 > 2, "P")
    # Recover B_j(3) from Q and Gamma(s_j) by squaring. Coefficients
    # for odd j have one factor pi in their square, even j get it
    # from Gamma(s_j)^2, cancelling the pi in the denominator.
    b = []
    for j, sq in enumerate((R(4), R(1, 8), R(1, 144), R(1, 8*192**2))):
        s = R(1+3*j, 2)
        t = s
        while t > 1:
            t -= 1
            sq *= t*t
        need(t == (1 if j % 2 else R(1, 2)), "gamma parity")
        sq *= R(8, 9)**(2*s.numerator//s.denominator)/2
        v = R(isqrt(sq.numerator), isqrt(sq.denominator))
        need(v*v == sq, "gamma constant")
        b.append(v)
    need(b == [R(4, 3), R(16, 81), R(160, 2187), R(1024, 59049)], "B")
    # Maximizing c*z-z^2/8 costs 2*c^2, c^2=3/(4e).
    need(R(15, 4)+2*R(3, 4)*R(3, 8) < R(9, 2), "Young")
    q = sum((R(9, 2)+R(3, 8)*8*R(1+3*j, 2))*v for j, v in enumerate(b))
    need(q == R(226544, 19683) < 12, "weighted gamma integral")
    margin = -2+R(3, 2)*(R(3, 4)+R(12, 24))
    need(margin == -R(1, 8), "right tail")
    print("right tail, weighted integral and margin", q, margin)


def lower_sum(k):
    # Independent lower sum in x=2*y^2 on [0,2] in y. Positive truncation
    # of 2 Psi(2 sqrt(2) y^3)/sqrt(pi), with 1/sqrt(pi)>14/25.
    scale, mesh = 2**400, 512
    need(R(14, 25)**2*R(22, 7) < 1, "inverse square root")
    weights = [scale*28//25]
    for j in range(1, len(k)):
        v = 8*2**j*k[j]
        if j % 2:
            v /= factorial((3*j-3)//2)
        else:
            h = (3*j-2)//2
            v *= R(4**h*factorial(h), factorial(2*h))*R(14, 25)
        weights.append(int(scale*v))
    total = 0
    for i in range(2*mesh):
        w = 0
        for c in reversed(weights):
            w = c+w*i**3//mesh**3
        # F(x,3) increases, since dF/dx=(x-3)^2/2. Evaluate at right.
        x = R(2*(i+1)**2, mesh**2)
        h = ((x-3)**3+27)/6
        need(0 <= h < 2**28, "exponential domain")
        e = int(scale*(1-h/2**28))
        for _ in range(28):
            e = e*e//scale
        total += e*w
    lower = R(total, scale**2*mesh)
    need(lower > 24, "independent lower sum for f(3)")
    print("independent f(3) lower bound, floor x 10^6", int(lower*10**6))


if __name__ == "__main__":
    left()
    right()
    lower_sum(recurrence(128))
    print("PASS analytic constants")
