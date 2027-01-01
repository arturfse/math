# Checking the susceptibility peak

The first line of the [expected output](source/anc/expected/exact.txt) is

```text
Bernstein H 1 -24 8 8 766 100000000 98266
```

The endpoints are $-24/8$ and $8/8$. The program has bounded the
degree 766 polynomial $H_p$ below by $98266/10^8$ on that whole interval.
The error bound in (5.4) is less than $2^{-110}$, so $H_\Phi$ is
positive there too.

The next two lines give lower bounds for $-H_p'$ and $-H_p$.
The middle test makes $H_\Phi$ strictly decreasing in a neighbourhood
of the crossing. The last two rational evaluations in `isolate` place
the crossing between the two decimals in Table 1.

## Repeating the calculation

Run these commands from the directory containing [paper.pdf](paper.pdf).
The first needs only the Python standard library.

```sh
python3 -BO source/anc/checks/verify.py
```

Along with the arithmetic, the script checks that the code printed in
Appendix A matches [exact.py](source/anc/checks/exact.py) byte for byte
once the four blocks are joined. It compares all table rows, checks the
plot coordinates and tries deliberately corrupted inputs. For example,
reversing a sign in the Bernstein table must cause a failure.

The full run uses Python 3.12 and `python-flint` 0.9.0. With
[uv](https://docs.astral.sh/uv/) installed, run

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 python -BO source/anc/checks/verify.py --full
```

In the [saved run](source/anc/verification.txt), the verifier rejected
6,581 changes to the inputs and intermediate calculations. Another
13 tests checked whether it would catch incorrect bounds before rounding.
The number of tests can change even after a prose edit because the script
mutates individual numbers and operators in the TeX source.

[Section 6 of the paper](paper.pdf#page=10) explains the calculation with
Arb. The [additional error estimates](source/anc/NOTES.md) cover a
different Taylor expansion and a direct quadrature. The quadrature checked
the three inequalities on 475, 68 and 771 closed subintervals.

## What Lean proves

The [formal statement](formal/Susceptibility/Graph/Article.lean#L94)
uses the function defined by the integral in (2.2) with the coefficients
in (3.1) and (3.2). Lean proves the sign change, strict maximum,
negative curvature and the open interval in the first row of Table 1.
For the other three numerical rows, use the programs above.

The probabilistic inputs are [listed separately](REFERENCES.md).
In particular, the Lean theorem starts after the identification of the
integral with the limiting susceptibility. It has no graph convergence
hypothesis.

The [Lean build](formal/) audits all 1,727 declarations across 60 modules
and replays the proofs. A separate [Comparator check](formal/comparator/)
compares the exported theorem with the [independent statement](formal/Challenge.lean)
using only Mathlib.
The [standard run](formal/verification/standard.json) records both module
builds and exports. The [six-kernel run](formal/verification/six.json)
marks these steps as skipped because the script supplied both exports
directly.

## Why the two proofs of Lemma 2.1 differ

The proof on page 2 removes a vertex from a finite graph and passes to a limit. Lean
works with the integral directly, so it can also prove the identity
$f_3(z)=2+2zf(z)$ by showing that a certain error vanishes.

Write $H(x)=x^{-1/2}\Psi(x^{3/2})/\sqrt{2\pi}$. This $H$ is unrelated
to the polynomial numerator above. Divide the coefficient of each
power of $x$ by its exponent $(3j-1)/2$ to get the series for
[$C$](formal/Susceptibility/Graph/Companion.lean). Then $xC'(x)=H(x)$.
Put

$$
d(z)=\tfrac12\int_0^\infty C(x)(x-z)^2e^{-F(x,z)}\,dx-z.
$$

[Differentiation and integration by parts](formal/Susceptibility/Graph/Primitive.lean#L172)
give $d'=f_3/2-zf-1$. The [convolution identity](formal/Susceptibility/Graph/KernelProduct.lean#L106)
and an [exchange of integrals](formal/Susceptibility/Graph/Exchange.lean#L128)
give a second expression for the [same derivative](formal/Susceptibility/Graph/MassSlope.lean#L124),

$$
d'(z)=\int_0^\infty d(z-x)H(x)e^{-F(x,z)}\,dx .
$$

By [the decay estimate](formal/Susceptibility/Graph/Decay.lean#L170),
$|d(-r)|\le K/r^2$ for $r\ge1$. Far enough to the left, each use of the
integral equation reduces the constant by a factor of $2/3$. Iterating
forces $d$ to vanish on that half-line. The
[uniqueness argument](formal/Susceptibility/Graph/Volterra.lean#L157)
extends the zero to every finite endpoint. Thus $d'=0$, which is the
desired identity.
