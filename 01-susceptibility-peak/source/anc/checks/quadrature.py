"""Independent quadrature calculation with python-flint 0.9.0.
Integrate in u=sqrt(x), then enclose each real parameter interval
directly at the positive Gauss nodes. The error estimates are in the verification notes.
"""
import flint
from flint import arb as A, arb_poly, ctx
from fractions import Fraction as Q

ctx.prec = 224
J = 840
PANELS = 64
ORDER = 64
ONE = A(1)

def need(ok, what):
    if not ok:
        raise ArithmeticError(what)

def weights():
    # Unscaled K. All w[j] obtained directly using the gamma function.
    K = [-ONE / 2]
    w = [ONE]
    for j in range(1, J + 1):
        K.append(K[-1] * (3*j - 4) / 4 +
                 sum(K[i] * K[j-i] for i in range(1, j)))
        w.append(4 * A.pi().sqrt() * K[j] /
                 (A(2).sqrt()**j * (A(3*j-1)/2).gamma()))
        need(w[j] > 0, 'weight')
    # Explicit envelope b_m for w_m, proved independently by induction.
    # The majorant has Khat_2 = 3/16, hence bhat_2 = 1/2.
    B = [ONE, (A.pi()/8).sqrt(), ONE/2]
    for m in range(1, J - 1):
        B.append(B[m] * (3*(m+2)) / (4*(9*m*m-1)))
    need(B[2] == ONE/2 and all(B[j] > w[j] for j in range(2, J+1)),
         'majorant cross-check')
    need(all(B[i] < 1 for i in range(1, 6)), 'envelope')
    need(64**2 < 6*(J-3), 'two-step geometric estimate')
    return arb_poly(w), B[J-1], B[J]

def certified_rule():
    # The library root is only an initial guess. Verify disjoint brackets
    # by a sign change, then evaluate the exact weight formula.
    def leg(z):
        a,b = A(1),z
        for n in range(2, ORDER+1):
            a,b = b,((2*n-1)*z*b-(n-1)*a)/n
        return a,b
    rule = []
    orig = ctx.prec
    ctx.prec = 448
    for i in range(ORDER):
        center = A.legendre_p_root(ORDER,i).mid()
        width = A(2)**-330
        l,r = center-width, center+width
        need(leg(l)[1]*leg(r)[1] < 0, 'bracket sign')
        z = center + A(0,width)
        if i:
            need(z < rule[-1][0], 'disjoint nodes')
        # (1-z^2) P_n'(z) = n P_(n-1)(z) at a zero of P_n.
        w = 2*(1-z*z)/(ORDER*leg(z)[0])**2
        rule.append((z,w))
    ctx.prec = orig
    return rule

def scalar_bounds():
    # Check all numeric inequalities for the Cauchy and real tail estimates.
    u = Q(33,8)
    need(Q(21,8)*u**4/64 + 9*u**2/64 + Q(9,128) +
         Q(3,2)/8**4 + Q(5,24)/8**6 < 15, 'complex exponent')
    need(6*(1+u**15)<2**35 and u**2<19, 'complex amplitude')
    need(Q(19**2,2)+3*19<240 and 240**3+3*19*240<2**24, 'derivatives')
    need(2**(35+24)*3**15<2**84, 'disk majorant')
    need(8*2**84*Q(1,4)**128*Q(4,3)<Q(1,2**168), 'Gauss remainder')
    need(6*(1+4**15)<2**33 and 176**3+3*16*176<2**23, 'real amplitude')
    need(4*2**56*Q(3,8)**200/1173<Q(1,2**220), 'space tail')
    need(Q(1,2**168)+Q(1,2**220)<Q(1,2**166),'combined radius')

def nodes():
    need((PANELS,ORDER)==(64,64), 'quadrature bound')
    p,b1,b2 = weights()
    rule = certified_rule()
    need(all(-1 < z and z < 1 and w > 0 for z,w in rule), 'nodes')
    need(sum(w for z,w in rule).contains(2), 'mass')
    fac = (2/A.pi()).sqrt() / 32
    out = []
    for i in range(PANELS):
        for z,w in rule:
            u = (2*i+1+z) / 32
            x, t = u*u, u**3
            need(0 < t and t < 64, 'node range')
            tail = t**(J-1)*(b1+t*b2)
            v = p(t) + A(0,tail)
            need(v > 0, 'mgf')
            out.append((x, x/2, fac*w*v*(-t*t/6).exp()))
    return out

# Uniform absolute error from complex-disk estimate and the omitted domain.
ERROR = A(0,ONE/2**166)
def direct(data, lam):
    f = a = b = c = A(0)
    for x,half,mass in data:
        q = x*(half-lam)
        u = mass*((x-lam)*half*lam).exp()
        q2 = q*q
        uq = u*q
        f += u
        a += uq
        b += u*(q2-x)
        c += uq*(q2-3*x)
    f,a,b,c = (v+ERROR for v in (f,a,b,c))
    return f,a,f*b-a*a,f*c-a*b

def cover(data, a, b, mode):
    # Dyadic recursive cover. Store exact endpoints as numerators over 2^k.
    todo = [(a,b,3)]
    passed = []
    while todo:
        l,r,k = todo.pop()
        den = 2**(k+1)
        lam = A(l+r)/den + A(0,A(r-l)/den)
        _,_,h,d = direct(data,lam)
        low = (h,-d,-h)[mode].lower()
        if low > 0:
            passed.append((l,r,k,low))
        else:
            need(k < 26, 'cover depth')
            todo.extend(((2*l,l+r,k+1),(l+r,2*r,k+1)))
    pos = Q(a,8)
    for l,r,k,low in sorted(passed,key=lambda row: Q(row[0],2**row[2])):
        need(Q(l,2**k)==pos and l<r, 'gap')
        pos = Q(r,2**k)
    need(pos==Q(b,8),'endpoint')
    low = min(row[-1] for row in passed)
    print('cover',Q(a,8),Q(b,8), ('H_f','-H_f_prime','-H_f')[mode],
          'leaves',len(passed),'lower bound x 10^10, floor', (low*10**10).floor().unique_fmpz(),flush=True)

def compare_table(values):
    from pathlib import Path
    import re
    source = (Path(__file__).resolve().parents[2]/'paper.tex').read_text()
    table = re.findall(r'&([0-9]+)&([0-9]+)&([0-9]+)\\\\',source)
    need(len(table)==len(values)==4,'table format')
    for y,row in zip(values,table):
        d,l,r = map(int,row)
        need(l < y*10**d and y*10**d < r,'table enclosure')
    print('All four balls strictly inside typeset Table 1',flush=True)

def compare_figure(data):
    from pathlib import Path
    import re
    source = (Path(__file__).resolve().parents[2]/'paper.tex').read_text()
    def g(z):
        f,a,_,_ = direct(data,z)
        return a/f
    g1 = g(ONE)
    for tag,num in [('profile',97),('detail',65)]:
        chunk = source.split('% BEGIN '+tag)[1].split('% END '+tag)[0]
        pts = re.findall(r'\(([-0-9.]+),([-0-9.]+)\)',chunk)
        need(len(pts)==num,'figure length')
        for s,t in pts:
            v = g(A(s)-3) if tag=='profile' else 10**5*(g(1+A(s)/1000)-g1)
            need(abs(v-A(t))*2*10**6 < 1,'figure rounding')
        print('Figure 1',tag,'rounded ordinates OK',len(pts),flush=True)


def main():
    scalar_bounds()
    print('python-flint',flint.__version__,'FLINT',flint.__FLINT_VERSION__,
          'bits',ctx.prec,'panels',PANELS,'order',ORDER,'J',J,flush=True)
    data = nodes()
    print('values of f, g, g_prime',flush=True)
    for z in [-3,0,1,3]:
        f,a,h,_ = direct(data,A(z))
        print(z,f.str(42),(a/f).str(42),(h/f**2).str(42),flush=True)
        if z==3:
            need(f>35 and (2*A.pi()).sqrt()*f>88,'right normalization')
    # Start with endpoints independent of any proposed decimal digits.
    l,r = A(0),A(2)
    need(direct(data,l)[2]>0 and direct(data,r)[2]<0,'bracket')
    for _ in range(135):
        mid = (l+r)/2
        h = direct(data,mid)[2]
        if h>0: l=mid
        elif h<0: r=mid
        else: raise ArithmeticError('indeterminate midpoint')
    root = (l+r)/2 + A(0,(r-l)/2)
    f,a,h,d = direct(data,root)
    need(f>0 and h.contains(0) and d<0, 'stationary point')
    g,curv = a/f,-d/f**2
    for name,value in [('lambda',root),('f',f),('g',g),('c',curv)]:
        print(name, value.str(42), 'floor x 10^35',end=' ')
        digit = (value*10**35).floor().unique_fmpz()
        need(digit is not None, 'integer rounding')
        print(digit,flush=True)
    compare_table([root,g,f,curv])
    compare_figure(data)
    for a,b,mode in [(-24,8,0),(7,9,1),(9,24,2)]:
        cover(data,a,b,mode)
    print('PASS direct Gauss-Legendre',flush=True)
if __name__ == '__main__':
    main()
