# Counting common zeros of spherical harmonics

[Paper](paper.pdf) | [LaTeX](source/paper.tex) | [Statement index](STATEMENTS.md) | [Verification guide](VERIFICATION.md)

Two real spherical harmonics of the same positive degree $n$ on the
two-sphere can meet at just the two poles. If all their intersections
are transverse, they meet at least $2n$ times. How much should a singular
zero count?

Let $k$ and $l$ be the two orders of vanishing at a common zero. If the
common zero set is finite, summing $\gcd(k,l)$ over its points gives at
least $2n$. This is sharp. The key local observation is that the winding
number around each zero has absolute value at most $\gcd(k,l)$. At orders
12 and 18, for example, the bound is 6. The smaller order would assign
weight 12 and Gichev's product would assign 216.

## Where to start

* [A gcd bound for the local index of a planar map](notes/gcd-index.pdf)
  gives a three-page account of the local lemma in Section 2 and proves
  sharpness for every pair of orders. [LaTeX source](notes/gcd-index.tex).
* [The complete statement](formal/Gichev/Final/FinalGichev.lean) treats
  both finite and infinite intersections. It counts branches using tangent
  lines to smooth arcs with nonzero velocity.
* [The local argument](formal/Gichev/Arcs/EuclidWinding.lean) reduces
  two frequencies by a shear. [The spectrum](formal/Gichev/Three/PairRange.lean)
  describes which indices occur for harmonic germs.
* [The table in Section 4](paper.pdf#page=14) separates the minimum
  over transverse systems from the minimum number of distinct points.
* [The curve criterion](formal/Gichev/Extension/CircleIff.lean) shows
  that degree five is the first degree in which two independent
  harmonics can share a curve that no finite union of circles covers.
  [An explicit quintic pair](formal/Gichev/Final/Conic.lean) gives an example.

## Checking the statements

The [Comparator configuration](formal/comparator.json) selects all
[45 declarations in the 23 rows of Section 6](STATEMENTS.md). The
[standalone specification](formal/Challenge.lean) imports only Mathlib.
The [solution](formal/Solution.lean) imports the proofs separately.
See the [local comparison report](formal/verification/comparator/Challenge.json)
and the [instructions for reproducing the checks](VERIFICATION.md).

[Version 1 of the paper](https://hexagonmath.org/2701.01024v1) reports
the original comparison of twelve declarations. The current configuration
extends that check. The count of 45 includes intermediate results and
two proofs of the same global bound. The proofs share several lemmas.
A local report does not establish registration with Palomar.

## Credits and reuse

The project coordinator selected the problem and has not independently
verified the proofs or code. AI assistants developed most of the arguments
and wrote the paper and Lean proofs. There has been no independent human
peer review. The [project metadata](formal/formalization.yaml) gives the
sources, credits and scope of each formal statement. Priority is unknown.

[CC BY 4.0](../LICENSES/CC-BY-4.0.txt) covers the paper and documentation.
[Apache 2.0](../LICENSE) covers the code. See the [repository license
notice](../README.md#license) for details.
