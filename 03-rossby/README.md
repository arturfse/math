# Equatorial reflection and rearrangements of degree-two Rossby–Haurwitz waves

[Paper](paper.pdf) · [LaTeX](source/paper.tex) · [Statement index](STATEMENTS.md) · [Verification guide](VERIFICATION.md)

How much of a degree-two Rossby–Haurwitz wave can be recovered from
the distribution of its absolute vorticity? Fix a nonzero coefficient
$\alpha$ of the height $z$ on the unit sphere. Up to orthogonal maps
fixing both poles, the only ambiguity is the pair

$$
\alpha(z+W),\qquad \alpha(z-W),\qquad
W=\tfrac12(3z^2-1)+\sqrt{2}(x_1^2-x_2^2).
$$

Reflection across the equator takes one velocity field to the other.
On absolute vorticity the reflection acts with an extra minus sign.
This resolves the question in [Remark 6.3 of Cao, Wang and Zuo](https://arxiv.org/abs/2305.03279v4).
Their stability theorem is unaffected. Adding signed reflection gives the
classification for the fixed linear term. A signed step preserves a law
exactly when that law is symmetric about zero.

## Where to start

* [The specification](formal/Challenge.lean) encodes the five coefficients
  of a harmonic, area of strict superlevel sets, and the polar action.
* [The counterexample](formal/EulerSphere/Counterexample.lean) uses
  [a moment recurrence](formal/EulerSphere/Recurrence.lean).
  [The classification](formal/EulerSphere/Classification.lean) rules out
  other pairs. [The example at order eight](formal/EulerSphere/Sharp.lean)
  makes the ninth-moment cutoff sharp.
* [Signed reflection](formal/EulerSphere/Mirror.lean) relates the two
  velocity fields and also gives an example where a signed reflection
  changes the law. [The stationary identities](formal/EulerSphere/Steady.lean)
  are in polynomial coordinates.
* [Section 7](paper.pdf#page=7) distinguishes the 28 comparison targets,
  the supporting Lean lemmas and the geometric interpretation on paper.

## Credits and reuse

The coordinator chose the problem and directed the work. AI assistants
developed the proofs, wrote the paper and Lean code, and ran the checks.
The coordinator has not verified the proofs. There has been no independent
human review. The [project metadata](formal/formalization.yaml) record the
sources and contributions.

[CC BY 4.0](../LICENSES/CC-BY-4.0.txt) covers the paper and documentation.
[Apache 2.0](../LICENSE) covers the code.
