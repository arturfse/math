from fractions import Fraction as Fr
def solve(rows, rhs):
    """Solve sum_j rows[i][j] x_j = rhs[i] over Q. rows: list of dict{col:val}. Returns (x, free) or None."""
    M = [(dict(r), Fr(b)) for r, b in zip(rows, rhs)]
    piv = {}
    for r, b in M:
        r = {k: Fr(v) for k, v in r.items() if v != 0}
        while r:
            k = min(r)
            if k in piv:
                pr, pb = piv[k]; f = r[k]
                for kk, v in pr.items():
                    nv = r.get(kk, 0) - f*v
                    if nv == 0: r.pop(kk, None)
                    else: r[kk] = nv
                b -= f*pb
            else:
                f = r[k]; piv[k] = ({kk: v/f for kk, v in r.items()}, b/f); break
        else:
            if b != 0: return None
    x = {}
    for k in sorted(piv, reverse=True):
        pr, pb = piv[k]
        x[k] = pb - sum(v*x.get(kk, 0) for kk, v in pr.items() if kk != k)
    return x
