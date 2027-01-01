#!/usr/bin/env bash
# From the project root, build and check every proof module in this checkout.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1
lean --version
sources=(ForgetDB.lean Gichev.lean Solution.lean)
while IFS= read -r p; do sources+=("$p"); done < <(find ForgetDB Gichev -name '*.lean' -type f | LC_ALL=C sort)
mathlib=$(awk '
  $1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}
  $2 == "import" && $3 ~ /^Mathlib[.]/ {print $3}
' "${sources[@]}" Challenge.lean | LC_ALL=C sort -u)
for m in $mathlib; do
  if [[ ! -s ".lake/packages/mathlib/.lake/build/lib/lean/${m//.//}.olean" ]]; then
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $mathlib
    break
  fi
done
if [[ ${1:-} == --cache-only ]]; then exit 0; fi

logs=.lake/checks
mkdir -p "$logs"
lake build Gichev Solution Audit
failed() {
  tail -n 25 "$1" >&2
  exit 1
}

# These stdin drivers load private declarations and theorem bodies.
lake env lean -j1 --stdin > "$logs/axioms.txt" 2>&1 <<'LEAN' || failed "$logs/axioms.txt"
import Audit
import Gichev
import Solution
set_option maxHeartbeats 0 in
run_cmd auditGichev
LEAN
grep -E "^Axiom check passed .* in ${#sources[@]} modules[.]$" "$logs/axioms.txt" || failed "$logs/axioms.txt"
lake env lean -j1 --stdin > "$logs/routes.txt" 2>&1 <<'LEAN' || failed "$logs/routes.txt"
import Lean
import Gichev.Arcs.ArticleResults

/- Check the two proof terms and follow references in the linked project.
Axioms are checked separately by leanchecker and the Comparator. -/
open Lean
open ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev

private def proofDependencies (env : Environment) (root : Name) : Lean.Elab.Command.CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  let kernel := env.checked.get
  while ht : 0 < todo.size do
    let x := todo.back
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some info := kernel.find? x | throwError "Constant missing: {x}"
    for d in info.getUsedConstantsAsSet do
      if !seen.contains d then todo := todo.push d
  return seen

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let pathA := ``sphere_gcd_signature
  let pathB := ``sphere_gcd
  unless (← getConstInfo pathA).type == (← getConstInfo pathB).type do
    throwError "The targets differ"
  let common := #[``degree_gcd, ``winding_gcd, ``nearby, ``descend, ``harmonic_coprime]
  let first := #[pathA, ``ELK.via_signature, ``ELK.moment_signature,
    ``ELK.elk_formula, ``ELK.signature_lower, ``ELK.bound_central,
    ``ELK.frobenius, ``ELK.partner, ``ELK.regular_plane]
  let second := #[pathB, ``theorem_six, ``signed_lower, ``Nearby.lower,
    ``Interpolation.lower_changing, ``signed_of_changing_fibers, ``inertia]
  for (target, must, exclude) in [(pathA,first,second.push ``signed_bound),(pathB,second,first)] do
    let seen ← proofDependencies env target
    for d in common ++ must do
      unless seen.contains d do throwError "Missing dependency {d} of {target}"
    for d in exclude do
      if seen.contains d then throwError "Unexpected dependency {d} of {target}"
    IO.println s!"{target}\n  uses {must}\n  excludes {exclude}"
  IO.println s!"Shared: {common}"
  IO.println "PASS. Identical types. Both dependency checks passed."
LEAN
grep -F 'Both dependency checks passed' "$logs/routes.txt" || failed "$logs/routes.txt"
lake env lean -j1 --stdin > "$logs/statements.txt" 2>&1 <<'LEAN' || failed "$logs/statements.txt"
import Gichev
open ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Signed.Gichev

set_option pp.maxSteps 20000
#print Sphere
#print Harmonic
#print value
#print SphereZero
#print nodalLines
#check @line_count
#check @branches_order
#check @gichev_complete
#check @sphere_gcd
#check @sphere_gcd_signature
#check @equality_signs
#check @two_zeros_iff
#print Projective.point
#print Projective.Zeros
#print Projective.weight
#check @Projective.same_lines
#check @Projective.projective_gcd
#check @Projective.one_iff
#check @Jordan.inertia
#check @Jordan.nonreal
#print Spectrum.LocalDegree
#print Spectrum.Leading
#print Spectrum.AngularMode.Occurs
#print Spectrum.AngularMode.Lead
#print Spectrum.AngularMode.Degree
#print Spectrum.PairRange
#check @Spectrum.AngularMode.mode_spectrum
#check @Spectrum.AngularMode.sharp_finite
#check @Spectrum.gcd_six_example
#print Spectrum.Surface.JetOrder
#print Spectrum.Surface.Chart
#print Spectrum.Surface.Chart.IsothermalFor
#print Spectrum.Surface.Chart.RangeAt
#print Spectrum.Surface.Chart.Initial
#print Spectrum.Surface.Chart.Index
#print Spectrum.Surface.MetricData.Eigen
#check @Spectrum.Surface.elliptic_jet_index
#check @Spectrum.Surface.Chart.eigen_index
#check @Spectrum.Surface.Chart.surface_point
#check @Spectrum.Surface.Chart.surface_shared
#check @Spectrum.Surface.Chart.surface_separated
#check @Spectrum.Surface.Chart.surface_polynomials
#check @Spectrum.Surface.Chart.surface_signed
#check @Spectrum.EllipticExample.two_indices
#check @Spectrum.EllipticExample.orders
#check @Spectrum.separated_sign
#print Spectrum.Planar
#check @Spectrum.planar_spectrum
#check @Spectrum.crossing
#print Spectrum.Prescribe.corrected
#check @Spectrum.Prescribe.all_intermediate
#print SplitRoots.minimum
#print SplitRoots.Achieves
#check @SplitRoots.sphere_table
#print SplitRoots.Joint.RegularNodal
#print SplitRoots.Joint.GoodPair
#check @SplitRoots.Joint.full_list
#print complexPair
#check @SplitRoots.Joint.sphere_table_complex
#check @SplitRoots.Joint.distinct_complex_independent
#print Extremal.Cx.quadric
#check @Extremal.Cx.sphere_min_complex
#check @Extremal.Cx.regular_perturbation
#print Extremal.Harm
#print Extremal.Roots
#check @Extremal.sphere_min
#print Conic.Sections
#print Conic.Circular
#print Conic.zeroSet
#print Conic.isolated
#check @Conic.circles_iff
#check @Conic.quintic_isolated
#print Conic.Simple
#print Conic.Five.Ratio
#check @Conic.Five.necessary
#check @Conic.Five.basis
#check @Conic.Five.distinct
#check @Niven.all_degrees
#print axioms gichev_complete
#print axioms Spectrum.AngularMode.mode_spectrum
#print axioms Spectrum.separated_sign
#print axioms Conic.circles_iff
#print axioms Spectrum.Prescribe.all_intermediate
#print axioms SplitRoots.Joint.full_list
#print axioms SplitRoots.Joint.sphere_table_complex
#print axioms Extremal.Cx.sphere_min_complex
#print axioms Spectrum.Surface.Chart.surface_point
#print axioms Spectrum.Surface.Chart.surface_polynomials
#print axioms Spectrum.Surface.Chart.eigen_index
#print axioms Spectrum.Surface.elliptic_jet_index
#print axioms Projective.projective_gcd
#print axioms Jordan.inertia
#check @winding_gcd
#check @sharp_orders
#check @Spectrum.shared_spectrum
#check @Spectrum.separate_restriction
#check @Spectrum.separate_unique
#check @Spectrum.all_planar_indices
#check @sphere_gcd_sharp
#check @sphere_coprime_count
#check @sphere_minimum
#check @signed_bound
#check @ELK.elk_formula
#check @ELK.moment_signature
#check @sphere_two_distinct
#check @OddZero.odd_zero
#check @Conic.not_circles
#print axioms winding_gcd
#print axioms sharp_orders
#print axioms Spectrum.shared_spectrum
#print axioms Spectrum.separate_restriction
#print axioms Spectrum.separate_unique
#print axioms Spectrum.all_planar_indices
#print axioms sphere_gcd
#print axioms sphere_gcd_signature
#print axioms sphere_gcd_sharp
#print axioms sphere_coprime_count
#print axioms line_count
#print axioms branches_order
#print axioms sphere_minimum
#print axioms signed_bound
#print axioms ELK.elk_formula
#print axioms ELK.moment_signature
#print axioms two_zeros_iff
#print axioms sphere_two_distinct
#print axioms SplitRoots.sphere_table
#print axioms Extremal.sphere_min
#print axioms OddZero.odd_zero
#print axioms Conic.not_circles
#print axioms Spectrum.crossing
#print axioms equality_signs
#print axioms Conic.quintic_isolated
#print axioms Conic.Five.necessary
#print axioms Conic.Five.basis
#print axioms Conic.Five.distinct
#print axioms Spectrum.Surface.Chart.surface_shared
#print axioms Spectrum.Surface.Chart.surface_separated
#print axioms Projective.one_iff
#print axioms Spectrum.gcd_six_example
#print axioms Spectrum.EllipticExample.two_indices
LEAN
if grep -q 'sorryAx' "$logs/statements.txt"; then failed "$logs/statements.txt"; fi

echo "Replaying all modules with the Lean kernel."
LEAN_NUM_THREADS=1 lake env leanchecker -v ForgetDB Gichev Solution > "$logs/replay.txt" 2>&1 || failed "$logs/replay.txt"
for path in "${sources[@]}"; do
  mod=${path%.lean}
  grep -Fxq "replaying ${mod//\//.}" "$logs/replay.txt" || {
    echo "Missing replay for $path" >&2
    exit 1
  }
done
echo "Kernel replay passed for ${#sources[@]} modules including the two import roots."
echo "Reports are in $logs."
