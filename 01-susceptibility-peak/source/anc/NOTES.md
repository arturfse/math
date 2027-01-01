# Error bounds for the two supplementary calculations

[translated.py](checks/translated.py) and [quadrature.py](checks/quadrature.py)
both start from the recurrence in Section 3. A coarser estimate suffices
for these calculations, so they can dispense with the sharp ratio lemma.

## A bound for the excursion series

For $j\ge1$ put $M_j=(3/4)^{j-1}j!/8$. To prove $K_j\le M_j$ by induction,
divide the recurrence by $M_j$. For $j\ge2$ the linear term contributes at
most $1-4/(3j)$. The convolution contributes at most

$$
\frac16\sum_{i=1}^{j-1}\binom ji^{-1}\le\frac{2}{3j}.
$$

Check $j=2$ directly. For $j\ge3$ the two ends of the sum contribute
$2/j$ before multiplication by $1/6$, and the remaining terms together
contribute at most $2(j-3)/(j(j-1))$.

Replacing $K_j$ by $M_j$ in (3.2) gives $b_1=\sqrt{\pi/8}$, $b_2=1/2$ and

$$
\frac{b_{j+2}}{b_j}=\frac{3(j+2)}{4(9j^2-1)}
\le\frac1{12(j-2)}\quad(j\ge3).
$$

The first five positive majorants are below one. Summing the even and odd
tails starting at 4 and 5 gives $|\Psi(t)|\le6(1+|t|^5)e^{|t|^2/24}$.

## Taylor expansion and translation

The calculation uses 1,152 bits, $N=472$ and $L=1700$.
In the moments of Section 6 the two-step ratio for the majorants is
at most $(4N+1+3j)/(12(j-2))<1/2$ for $j\ge L-1$. Direct expansion gives

$$
[z^n]f=\sum_{0\le k\le n/2}
\frac{(-1)^k f_{2+2n-3k}(0)}{2^{n-k}(n-2k)!\,k!}.
$$

On $|z|=6$ use $-x^3/16+18x\le167-x^3/32$. For $x>1$ bound
$x^{-1/2}(1+x^{15/2})$ by $2x^8$. Thus
$\sup |f|\le6(4+4\cdot32^3/3)e^{167}<2^{270}$.
Cauchy's estimate through the third derivative gives
$\rho=3\cdot2^{270}(N+1)^3 2^{-N-1}<2^{-170}$. The weighted norm $B$
from Section 5.3 is below $2^{24}$ and $4B\rho+2\rho^2<2^{-144}$.

On each interval, translate the signed determinant polynomial to
$\sum c_j t^j$ with $-1\le t\le1$. If $c_0-\sum_{j>0}|c_j|$ does
not exceed the error, bisect the interval. This took 7, 1 and 4 pieces
for the three signs. Root bisection starts at $[0,2]$ and takes 128 steps.

## Gauss-Legendre quadrature

Substitute $u=\sqrt x$ in (2.2). The prefactor is $\sqrt{2/\pi}$,
the argument of $\Psi$ is $t=u^3$ and the weight is $e^{-F(u^2,\lambda)}$.
At the nodes, add $t^{839}(b_{839}+t b_{840})$ to the error radius after
degree 840. Here $t\le64$, and the ratio in each tail is below $1/2$.

For $u=4v$ and $v\ge1$, the spatial tail through three derivatives is
bounded by integrating $4\cdot2^{56}v^{27}e^{-200v^6}$. This gives
$4\cdot2^{56}e^{-200}/(1200-27)<2^{-220}$.

Divide $[0,4]$ into 64 panels with 64 nodes each. The library supplies
starting guesses. The Legendre recurrence isolates 64 disjoint sign
changes at 448 bits. The weights follow from
$2(1-z^2)/(64P_{63}(z))^2$. Subsequent calculations use 224 bits.

On the complex disk of radius $1/8$ about each panel centre, put
$u=y+is$. Including the excursion bound, the real exponent satisfies

$$
-\frac{y^2(y^2-2\lambda)^2}{8}
+s^2\left(\frac{21}8 y^4-3\lambda y^2+\frac{\lambda^2}2\right)
+s^4\left(-\frac{19}8 y^2+\frac{\lambda}2\right)
+\frac5{24}s^6 <15.
$$

Here $|u|\le33/8$, $|s|\le1/8$ and $|\lambda|\le3$. The amplitude
is at most $2^{35}$ and the derivative multipliers at most $2^{24}$.
Hence $M=2^{84}$ suffices on these disks. The ratio of the panel
half-length to the radius is $1/4$. Exactness through degree 127 and
positive weights bound the combined integration and quadrature error by
$8M4^{-128}/(1-1/4)<2^{-168}$. The program adds $2^{-166}$ for this
and the spatial tail.

The program checks that neighbouring intervals share an endpoint.
It took 475, 68 and 771 intervals to cover the three ranges and 135
bisections of $[0,2]$ to locate the root. This calculation uses $H_f$,
so the conversion for comparison with Section 5 is $H_\Phi=(\pi/32)H_f$.
