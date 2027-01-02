"""Minimal exact multivariate polynomial arithmetic over Q (pure Python)."""
from fractions import Fraction as Fr

class Poly:
    __slots__ = ("n", "c")
    def __init__(self, n, c=None):
        self.n = n
        self.c = {k: Fr(v) for k, v in (c or {}).items() if v != 0}
    @staticmethod
    def const(n, v): return Poly(n, {(0,)*n: Fr(v)})
    @staticmethod
    def var(n, i): return Poly(n, {tuple(1 if j == i else 0 for j in range(n)): Fr(1)})
    def _co(self, o): return o if isinstance(o, Poly) else Poly.const(self.n, o)
    def __add__(self, o):
        o = self._co(o); d = dict(self.c)
        for k, v in o.c.items(): d[k] = d.get(k, 0) + v
        return Poly(self.n, d)
    __radd__ = __add__
    def __neg__(self): return Poly(self.n, {k: -v for k, v in self.c.items()})
    def __sub__(self, o): return self + (-self._co(o))
    def __rsub__(self, o): return self._co(o) - self
    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly(self.n, {k: v*Fr(o) for k, v in self.c.items()})
        d = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(a+b for a, b in zip(k1, k2)); d[k] = d.get(k, 0) + v1*v2
        return Poly(self.n, d)
    __rmul__ = __mul__
    def __pow__(self, e):
        r = Poly.const(self.n, 1)
        for _ in range(e): r = r*self
        return r
    def is_zero(self): return not self.c
    def __eq__(self, o): return (self - o).is_zero()
    def subs(self, vals):
        """Substitute a list of Poly/number for the variables."""
        m = next((v.n for v in vals if isinstance(v, Poly)), None)
        if m is None:
            t = Fr(0)
            for k, v in self.c.items():
                x = v
                for e, a in zip(k, vals): x *= Fr(a)**e
                t += x
            return t
        vals = [v if isinstance(v, Poly) else Poly.const(m, v) for v in vals]
        t = Poly.const(m, 0)
        for k, v in self.c.items():
            x = Poly.const(m, v)
            for e, a in zip(k, vals): x = x*a**e
            t = t + x
        return t
    def coeff_of(self, i):
        """Coefficients w.r.t. variable i: {power: Poly with exponent i = 0}."""
        d = {}
        for k, v in self.c.items():
            kk = k[:i] + (0,) + k[i+1:]
            d.setdefault(k[i], {})[kk] = v
        return {e: Poly(self.n, c) for e, c in d.items()}
    def show(self, names):
        if not self.c: return "0"
        out = []
        for k in sorted(self.c, key=lambda k: (-sum(k), tuple(-x for x in k))):
            m = "*".join(f"{a}^{e}" if e > 1 else a for a, e in zip(names, k) if e)
            out.append(f"{self.c[k]}" + (f"*{m}" if m else ""))
        return " + ".join(out).replace("+ -", "- ")
