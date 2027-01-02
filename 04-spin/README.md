# A lower bound on spin for pure anticoherent states

[Paper](paper.pdf) · [LaTeX](source/paper.tex) · [Statement index](STATEMENTS.md) · [Verification guide](VERIFICATION.md)

For a positive integer or half-integer spin $j$, let $N=2j$. Suppose
that for a nonzero pure state all spin moments of orders $1$ to $t$ are
independent of the measurement direction, with $t\ge1$. Then

$$
N\ge \left\lfloor \frac{(t+2)^2}{4}\right\rfloor.
$$

Equality occurs exactly at orders $1,2,3,5$, with one orbit of rays
for each order. The number on the right is the Delsarte–Goethals–Seidel
bound for spherical designs on the two-sphere. Individual designs and
anticoherent states need not correspond. The conjecture of Björk and
coauthors about the two maximum orders for each $N$ remains open here.

## Where to start

* [The specification](formal/Challenge.lean) uses the angular momentum matrices
  and ordinary complex vectors. [The proof interface](formal/Solution.lean)
  assembles the eight results.
* [A missing endpoint](formal/AC/Star.lean) reduces the problem to a uniform
  grid. [The grid bound](formal/AC/Bound1D.lean) and
  [the equality argument](formal/AC/Tight1D.lean) lead to
  [the classification](formal/AC/Classify.lean).
* [The spin-eight example](formal/AC/Eight.lean) verifies a witness from
  [Grassl's tables](http://polarization.markus-grassl.de/#psi16). Its
  order five is optimal.
* [Section 8](paper.pdf#page=8) separates the Lean proofs from the
  geometric interpretation, dimension argument and five additional
  exclusions supported by [exact arithmetic](formal/exact/).
  Sections 1–3 and 7 discuss earlier results and the surviving abstract
  of Zixuan He.

## Credits and reuse

The coordinator chose the problem and directed the work. AI assistants
developed the proofs, wrote the paper and Lean code, and ran the checks.
The coordinator has not verified the proofs. There has been no independent
human review. The [project metadata](formal/formalization.yaml) record the
sources and contributions.

[CC BY 4.0](../LICENSES/CC-BY-4.0.txt) covers the paper and documentation.
[Apache 2.0](../LICENSE) covers the code.
