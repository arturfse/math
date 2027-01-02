# From the paper to Lean

All 45 declarations in the 23 rows of [Section 6](paper.pdf#page=22) are
direct targets of the [current configuration](formal/comparator.json).
Each row links to the proof source, the type printed by Lean and the
corresponding part of the [standalone Challenge](formal/Challenge.lean).
The last column marks the twelve declarations compared in
[version 1](https://hexagonmath.org/2701.01024v1) using the
[original configuration](https://github.com/arturfse/math/blob/e46a18632ff3db34705f386844839fe2a6de5a14/02-gichev/formal/comparator.json).

For the hypotheses and scope of each claim, see the
[statement descriptions](formal/formalization.yaml) and
[verification guide](VERIFICATION.md).

| Row | Paper | Lean proof | Type | Challenge | Original 12 |
| --- | --- | --- | --- | --- | --- |
| 1 | 2.2 and 2.4 · Local bound and sharpness | [`winding_gcd`](formal/Gichev/Arcs/EuclidWinding.lean#L110) | [View](formal/verification/statements.txt#L561-L564) | [View](formal/Challenge.lean#L370-L372) | Yes |
|  |  | [`sharp_orders`](formal/Gichev/Arcs/SharpSphere.lean#L125) | [View](formal/verification/statements.txt#L565-L575) | [View](formal/Challenge.lean#L375-L378) | Yes |
| 2 | 2.6 · Prescribed leading harmonics | [`Spectrum.shared_spectrum`](formal/Gichev/Three/PairRange.lean#L54) | [View](formal/verification/statements.txt#L576-L578) | [View](formal/Challenge.lean#L761-L763) | Yes |
|  |  | [`Spectrum.separate_restriction`](formal/Gichev/Three/PairRange.lean#L72) | [View](formal/verification/statements.txt#L579-L580) | [View](formal/Challenge.lean#L764-L766) | Yes |
|  |  | [`Spectrum.separate_unique`](formal/Gichev/Three/FixedForms.lean#L55) | [View](formal/verification/statements.txt#L581-L582) | [View](formal/Challenge.lean#L767-L768) | Yes |
| 3 | 2.6 · Fixed orders, variable leading forms | [`Spectrum.all_planar_indices`](formal/Gichev/Three/PairRange.lean#L91) | [View](formal/verification/statements.txt#L583-L584) | [View](formal/Challenge.lean#L769-L771) | Yes |
| 4 | 1.1 · Two proofs of the gcd bound | [`sphere_gcd`](formal/Gichev/Arcs/SphereGCD.lean#L40) | [View](formal/verification/statements.txt#L34-L39) | [View](formal/Challenge.lean#L396-L399) | Yes |
|  |  | [`sphere_gcd_signature`](formal/Gichev/Arcs/SignatureSphere.lean#L41) | [View](formal/verification/statements.txt#L40-L45) | [View](formal/Challenge.lean#L400-L403) | Yes |
| 5 | 1.1 and 1.2 · Equality and coprime orders | [`sphere_gcd_sharp`](formal/Gichev/Arcs/Rigidity.lean#L168) | [View](formal/verification/statements.txt#L585-L591) | [View](formal/Challenge.lean#L413-L416) | Yes |
|  |  | [`sphere_coprime_count`](formal/Gichev/Arcs/SphereGCD.lean#L66) | [View](formal/verification/statements.txt#L592-L598) | [View](formal/Challenge.lean#L404-L408) | Yes |
| 6 | 1.1 · Complete statement of Gichev’s bound | [`gichev_complete`](formal/Gichev/Final/FinalGichev.lean#L23) | [View](formal/verification/statements.txt#L21-L33) | [View](formal/Challenge.lean#L380-L395) | Yes |
| 7 | 2.1 · Tangents and orders | [`line_count`](formal/Gichev/Arcs/GichevAudit.lean#L169) | [View](formal/verification/statements.txt#L17-L18) | [View](formal/Challenge.lean#L361-L362) | — |
|  |  | [`branches_order`](formal/ForgetDB/Harmonics/Gichev/Geometry.lean#L107) | [View](formal/verification/statements.txt#L19-L20) | [View](formal/Challenge.lean#L354-L355) | — |
| 8 | 3.2 and 3.4 · Minimum weight and signed count | [`sphere_minimum`](formal/Gichev/Arcs/Minimum.lean#L37) | [View](formal/verification/statements.txt#L599-L604) | [View](formal/Challenge.lean#L409-L412) | — |
|  |  | [`signed_bound`](formal/ForgetDB/Harmonics/Gichev/SignedBound.lean#L24) | [View](formal/verification/statements.txt#L605-L606) | [View](formal/Challenge.lean#L309-L310) | — |
| 9 | 3.5 · Signature at the central fibre | [`ELK.elk_formula`](formal/Gichev/Arcs/ELKFormula.lean#L18) | [View](formal/verification/statements.txt#L607-L620) | [View](formal/Challenge.lean#L506-L512) | — |
|  |  | [`ELK.moment_signature`](formal/Gichev/Arcs/SignatureBound.lean#L15) | [View](formal/verification/statements.txt#L621-L635) | [View](formal/Challenge.lean#L513-L520) | — |
| 10 | 3.8 · Exactly two points | [`two_zeros_iff`](formal/Gichev/Arcs/Rigidity.lean#L143) | [View](formal/verification/statements.txt#L55-L65) | [View](formal/Challenge.lean#L417-L420) | — |
|  |  | [`sphere_two_distinct`](formal/Gichev/Final/ReviewCheck.lean#L12) | [View](formal/verification/statements.txt#L636-L639) | [View](formal/Challenge.lean#L523-L525) | — |
| 11 | 4.1 · Sphere minima | [`SplitRoots.sphere_table`](formal/Gichev/Three/Table.lean#L94) | [View](formal/verification/statements.txt#L344-L351) | [View](formal/Challenge.lean#L587-L591) | — |
|  |  | [`Extremal.sphere_min`](formal/Gichev/Three/Extrema.lean#L80) | [View](formal/verification/statements.txt#L431-L440) | [View](formal/Challenge.lean#L553-L557) | — |
|  |  | [`OddZero.odd_zero`](formal/Gichev/Three/Odd.lean#L94) | [View](formal/verification/statements.txt#L640-L641) | [View](formal/Challenge.lean#L528-L529) | — |
| 12 | 5.1 · Explicit quintic counterexample | [`Conic.not_circles`](formal/Gichev/Final/Conic.lean#L204) | [View](formal/verification/statements.txt#L642-L653) | [View](formal/Challenge.lean#L655-L659) | Yes |
| 13 | 2.3 · Crossings and polynomial remainders | [`Spectrum.crossing`](formal/Gichev/Extension/SignedCrossing.lean#L16) | [View](formal/verification/statements.txt#L319-L323) | [View](formal/Challenge.lean#L748-L750) | — |
|  |  | [`Spectrum.Prescribe.all_intermediate`](formal/Gichev/Extension/Intermediate.lean#L68) | [View](formal/verification/statements.txt#L326-L335) | [View](formal/Challenge.lean#L783-L788) | — |
| 14 | 3.7 · Consequences of equality | [`equality_signs`](formal/Gichev/Extension/Saturation.lean#L34) | [View](formal/verification/statements.txt#L46-L54) | [View](formal/Challenge.lean#L421-L427) | — |
| 15 | 5.1 · Degree threshold and isolated points | [`Conic.circles_iff`](formal/Gichev/Extension/CircleIff.lean#L27) | [View](formal/verification/statements.txt#L453-L458) | [View](formal/Challenge.lean#L665-L667) | — |
|  |  | [`Conic.quintic_isolated`](formal/Gichev/Extension/Isolated.lean#L83) | [View](formal/verification/statements.txt#L459-L467) | [View](formal/Challenge.lean#L660-L664) | — |
| 16 | 5.3 · Two quadratic cones | [`Conic.Five.necessary`](formal/Gichev/Extension/TwoCones.lean#L37) | [View](formal/verification/statements.txt#L482-L498) | [View](formal/Challenge.lean#L699-L704) | — |
|  |  | [`Conic.Five.basis`](formal/Gichev/Extension/TwoCones.lean#L51) | [View](formal/verification/statements.txt#L499-L515) | [View](formal/Challenge.lean#L705-L712) | — |
|  |  | [`Conic.Five.distinct`](formal/Gichev/Extension/Inequivalent.lean#L46) | [View](formal/verification/statements.txt#L516-L520) | [View](formal/Challenge.lean#L713-L714) | — |
| 17 | 2.6 and 2.7 · Sign and one angular mode | [`Spectrum.separated_sign`](formal/Gichev/Extension/GermSign.lean#L14) | [View](formal/verification/statements.txt#L301-L314) | [View](formal/Challenge.lean#L751-L758) | — |
|  |  | [`Spectrum.AngularMode.mode_spectrum`](formal/Gichev/Extension/SingleMode.lean#L57) | [View](formal/verification/statements.txt#L135-L140) | [View](formal/Challenge.lean#L815-L817) | — |
| 18 | 2.1 · Elliptic equations and eigenfunctions | [`Spectrum.Surface.elliptic_jet_index`](formal/Gichev/Extension/SurfIsothermal.lean#L16) | [View](formal/verification/statements.txt#L207-L220) | [View](formal/Challenge.lean#L863-L870) | — |
|  |  | [`Spectrum.Surface.Chart.eigen_index`](formal/Gichev/Extension/SurfChart.lean#L96) | [View](formal/verification/statements.txt#L221-L232) | [View](formal/Challenge.lean#L934-L938) | — |
| 19 | 2.6 · Surface germs in a given chart | [`Spectrum.Surface.Chart.surface_shared`](formal/Gichev/Extension/SurfSpectrum.lean#L26) | [View](formal/verification/statements.txt#L254-L257) | [View](formal/Challenge.lean#L957-L959) | — |
|  |  | [`Spectrum.Surface.Chart.surface_separated`](formal/Gichev/Extension/SurfSpectrum.lean#L31) | [View](formal/verification/statements.txt#L258-L266) | [View](formal/Challenge.lean#L960-L963) | — |
|  |  | [`Spectrum.Surface.Chart.surface_polynomials`](formal/Gichev/Extension/SurfSpectrum.lean#L38) | [View](formal/verification/statements.txt#L267-L279) | [View](formal/Challenge.lean#L964-L968) | — |
| 20 | 3.7 · Even degree on the projective plane | [`Projective.projective_gcd`](formal/Gichev/Extension/ProjectiveGCD.lean#L28) | [View](formal/verification/statements.txt#L76-L80) | [View](formal/Challenge.lean#L438-L439) | — |
|  |  | [`Projective.one_iff`](formal/Gichev/Extension/ProjectiveGCD.lean#L48) | [View](formal/verification/statements.txt#L81-L92) | [View](formal/Challenge.lean#L440-L443) | — |
| 21 | 2.3 · Gcd six and different operators | [`Spectrum.gcd_six_example`](formal/Gichev/Extension/ExampleTwelve.lean#L44) | [View](formal/verification/statements.txt#L158-L161) | [View](formal/Challenge.lean#L772-L775) | — |
|  |  | [`Spectrum.EllipticExample.two_indices`](formal/Gichev/Extension/MetricIndex.lean#L16) | [View](formal/verification/statements.txt#L295-L297) | [View](formal/Challenge.lean#L798-L799) | — |
| 22 | 4.3 · Simultaneous minima | [`SplitRoots.Joint.full_list`](formal/Gichev/Extension/FullList.lean#L40) | [View](formal/verification/statements.txt#L356-L367) | [View](formal/Challenge.lean#L612-L619) | — |
| 23 | 4.2 · Complex finiteness | [`SplitRoots.Joint.sphere_table_complex`](formal/Gichev/Extension/CxTable.lean#L47) | [View](formal/verification/statements.txt#L373-L385) | [View](formal/Challenge.lean#L606-L611) | — |
|  |  | [`Extremal.Cx.sphere_min_complex`](formal/Gichev/Extension/CxHigher.lean#L61) | [View](formal/verification/statements.txt#L396-L412) | [View](formal/Challenge.lean#L572-L579) | — |
