# Counting common zeros of spherical harmonics

[Paper](paper.pdf) · [LaTeX](source/paper.tex) · [Lean statements](formal/verification/statements.txt) · [Verification guide](VERIFICATION.md)

Two spherical harmonics of degree $n$ on the ordinary sphere can meet at
just the two poles. If all their intersections are transverse, there are
at least $2n$ common zeros. What should each singular zero count for?

At a common zero let $k$ and $l$ be the two orders of vanishing. On a
finite common zero set the sum of $\gcd(k,l)$ is at least $2n$. The
local reason is a bound on winding number. If the orders are 12 and 18,
for instance, the absolute local index is at most 6. The smaller order
would assign 12 and Gichev's product would assign 216.

## Where to start

* [A gcd bound for the local index of a planar map](notes/gcd-index.pdf)
  is a three-page exposition of the local lemma in Section 2, with a
  crossing count that proves sharpness for every pair of orders.
  [LaTeX source](notes/gcd-index.tex).
* [The complete statement](formal/Gichev/Final/FinalGichev.lean) treats
  both the finite and infinite cases. It counts branches using tangent
  lines to smooth arcs with nonzero velocity.
* [The local argument](formal/Gichev/Arcs/EuclidWinding.lean) reduces
  two frequencies by a shear. [The spectrum](formal/Gichev/Three/PairRange.lean)
  describes which indices occur for harmonic germs.
* [The table in Section 4](paper.pdf#page=14) separates the minimum
  over transverse systems from the minimum number of distinct points.
* [The curve criterion](formal/Gichev/Extension/CircleIff.lean) locates
  the first degree at which a common curve can escape every finite
  union of circles. [An explicit quintic pair](formal/Gichev/Final/Conic.lean)
  realizes that degree.

## Checking the statements

All [45 declarations in the 23 rows of Section 6](STATEMENTS.md) now
have a separate Comparator check. The [extended report](formal/verification/comparator-full/FullChallenge.json)
covers the same proof sources as the paper. Its four negative controls
test a tangent condition, the divisor criterion, the degree threshold
and the minimum on the sphere. See the [reproduction guide](VERIFICATION.md).

The [original specification](formal/Challenge.lean) for Palomar still
selects twelve declarations. The paper describes that earlier check.
The extended check is local. The two global proofs share several lemmas.

## Credits and reuse

The author selected the problem and coordinated the work. AI assistants
produced most of the proofs, code and text. There has been no independent
human peer review. The references in the paper describe earlier results
and methods. They do not establish priority.

[CC BY 4.0](../LICENSES/CC-BY-4.0.txt) covers the paper and documentation.
[Apache 2.0](../LICENSE) covers the code. See the [repository license
notice](../README.md#license) for scope.
