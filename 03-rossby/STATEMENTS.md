# Statements and proofs

All names in the table are in the `EulerSphere` namespace. The stationary flow statements use the nested `Steady` namespace. Each statement links to the separate [specification](formal/Challenge.lean) and to its proof in the [Lean project](formal/). The [paper](paper.pdf) gives the notation and arguments.

The comparison covers 28 statements on distributions, polar orbits, moments, signed equatorial reflection and stationary polynomial identities. The underlying moment recurrence and elimination arguments are internal Lean results.

| Paper | Specification | Lean | Content |
| --- | --- | --- | --- |
| Sections 1–2 | [`conjecture_false`](formal/Challenge.lean#L123) | [Proof](formal/EulerSphere/Counterexample.lean#L132) | The conjecture of Cao, Wang and Zuo, Remark 6.3 in arXiv:2305.03279v4, is false. |
| Sections 2–3 | [`special_rearrangement`](formal/Challenge.lean#L125) | [Proof](formal/EulerSphere/Counterexample.lean#L50) | For every real α the profiles α(z + W) and α(z − W) have equal area distributions. |
| Theorem 2.1 | [`special_not_congruent`](formal/Challenge.lean#L128) | [Proof](formal/EulerSphere/Counterexample.lean#L102) | For nonzero α no unsigned orthogonal substitution, even one moving the poles, takes one representative to the other. |
| Section 3 | [`special_rearrangement_pure`](formal/Challenge.lean#L131) | [Proof](formal/EulerSphere/Pure.lean#L89) | The function z + W and the pure harmonic 2(x₁² − x₂²) have the same area distribution. |
| Theorem 2.1 | [`classification`](formal/Challenge.lean#L134) | [Proof](formal/EulerSphere/Classification.lean#L119) | For fixed nonzero α two waves have equal laws precisely in the same polar orbit or in opposite exceptional orbits. |
| Theorem 2.1 | [`conjecture_holds_otherwise`](formal/Challenge.lean#L140) | [Proof](formal/EulerSphere/Classification.lean#L138) | Away from both exceptional orbits, equimeasurability in the affine family is equivalent to polar congruence. |
| Theorem 2.1, Sections 4–5 | [`nine_moments_suffice`](formal/Challenge.lean#L145) | [Proof](formal/EulerSphere/Classification.lean#L73) | For fixed nonzero α agreement of area moments of orders 2 through 9 implies the alternatives in the classification. |
| Theorem 2.1 | [`exceptional_fibre`](formal/Challenge.lean#L151) | [Proof](formal/EulerSphere/Sharp.lean#L18) | Each wave with the law of α(z + W) belongs to one of the two exceptional polar orbits, and conversely. |
| Theorem 2.1 | [`exceptional_orbits_disjoint`](formal/Challenge.lean#L156) | [Proof](formal/EulerSphere/Sharp.lean#L33) | The two exceptional polar orbits for nonzero α have no common element. |
| Theorem 2.1, Section 5 | [`eight_moments_do_not_suffice`](formal/Challenge.lean#L160) | [Proof](formal/EulerSphere/Sharp.lean#L71) | At α = 1 two explicit waves agree through order eight and differ at order nine. |
| Section 6 | [`scalar_identity`](formal/Challenge.lean#L166) | [Proof](formal/EulerSphere/Steady.lean#L17) | For every real ω and s the polynomial absolute vorticity of the displayed streamfunction is −6 times the streamfunction. |
| Section 6 | [`stationary`](formal/Challenge.lean#L168) | [Proof](formal/EulerSphere/Steady.lean#L29) | The polynomial transport of absolute vorticity vanishes for all ω and s. |
| Section 6 | [`stream_value`](formal/Challenge.lean#L170) | [Proof](formal/EulerSphere/Steady.lean#L36) | On the unit sphere the streamfunction is −ω(z + sW)/2. |
| Section 6 | [`vort_value`](formal/Challenge.lean#L173) | [Proof](formal/EulerSphere/Steady.lean#L41) | On the unit sphere the absolute vorticity is 3ω(z + sW). |
| Section 6 | [`antipodal_velocity`](formal/Challenge.lean#L176) | [Proof](formal/EulerSphere/Steady.lean#L50) | For s = ±1 the two velocity fields are related by central inversion and the corresponding vector transformation. |
| Section 6 | [`energy_eq`](formal/Challenge.lean#L180) | [Proof](formal/EulerSphere/Steady.lean#L58) | The stationary pair has equal kinetic energies. |
| Section 6 | [`modes_eq`](formal/Challenge.lean#L182) | [Proof](formal/EulerSphere/Steady.lean#L73) | The three degree-one spherical moments of the two absolute vorticities agree. |
| Section 6 | [`identical_laws`](formal/Challenge.lean#L185) | [Proof](formal/EulerSphere/Steady.lean#L84) | The pushforwards of area by the two absolute vorticities coincide. |
| Section 6 | [`casimirs`](formal/Challenge.lean#L188) | [Proof](formal/EulerSphere/Steady.lean#L98) | The integrals of every measurable real function of the two absolute vorticities agree, with Lean’s Bochner integral convention. |
| Section 6 | [`scalar_separation`](formal/Challenge.lean#L192) | [Proof](formal/EulerSphere/Steady.lean#L105) | For nonzero ω neither the streamfunctions nor the two absolute vorticities are related by unsigned orthogonal composition. |
| Section 1 | [`signed_involution`](formal/Challenge.lean#L198) | [Proof](formal/EulerSphere/Mirror.lean#L22) | Signed reflection S applied twice fixes every scalar function. |
| Section 1 | [`signed_wave`](formal/Challenge.lean#L200) | [Proof](formal/EulerSphere/Mirror.lean#L26) | The signed reflection fixes α and transforms (a,b,c,d,e) to (−a,b,c,−d,−e). |
| Sections 1–2 | [`signed_special`](formal/Challenge.lean#L203) | [Proof](formal/EulerSphere/Mirror.lean#L32) | The signed reflection interchanges αz + tW and αz − tW for all real α and t. |
| Theorem 1.1 | [`signed_law`](formal/Challenge.lean#L206) | [Proof](formal/EulerSphere/Mirror.lean#L37) | For a continuous function, signed reflection preserves the area distribution exactly when the distribution is symmetric about zero. |
| Theorem 1.1 | [`signed_classification`](formal/Challenge.lean#L209) | [Proof](formal/EulerSphere/Mirror.lean#L58) | For fixed nonzero α the rearrangements in the affine family form the polar orbit and, precisely for a symmetric law, also its signed mirror orbit. The two orbits may coincide. |
| Section 1 | [`mirror_obstruction`](formal/Challenge.lean#L215) | [Proof](formal/EulerSphere/Mirror.lean#L77) | The wave z + 3z² − 1 has a different law from its signed mirror. |
| Section 6 | [`mirror_scalars`](formal/Challenge.lean#L220) | [Proof](formal/EulerSphere/Mirror.lean#L88) | For every ω and s the signed equatorial reflection takes both scalar fields for s to those for −s. |
| Section 6 | [`mirror_velocity`](formal/Challenge.lean#L224) | [Proof](formal/EulerSphere/Mirror.lean#L97) | For every ω and s, v₋ₛ(x) = R vₛ(Rx) componentwise, where R reverses the third coordinate. |

## Scope

The harmonic model uses five real coefficients. Rearrangement compares areas of strict superlevel sets, and polar congruence uses unsigned composition by orthogonal maps fixing the north pole. Signed reflection is separate. The order-eight example is compared at α = 1. Scaling it to other nonzero α, identifying the polynomial operators with their geometric counterparts and the time-dependent interpretation remain on paper. No stability assertion is challenged.

[Verification](VERIFICATION.md) · [Project](README.md)
