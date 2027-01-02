#!/usr/bin/env bash
# From the project root, build and check every proof module in this checkout.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1
case "${1:---build}" in
  --reports) exec python3 -B comparator/check.py --check-saved ;;
  --exact) exec python3 -B exact/run.py ;;
  --build|--trusted-local|--cache-only) ;;
  *) echo "Use --build, --reports, --exact, --cache-only or --trusted-local" >&2; exit 2 ;;
esac
lean --version
sources=(EulerSphere.lean Solution.lean)
while IFS= read -r p; do sources+=("$p"); done < <(find EulerSphere -name '*.lean' -type f | LC_ALL=C sort)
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
lake build EulerSphere Solution Challenge Audit
failed() {
  tail -n 25 "$1" >&2
  exit 1
}

# These stdin drivers load private declarations and theorem bodies.
lake env lean -j1 --stdin > "$logs/axioms.txt" 2>&1 <<'LEAN' || failed "$logs/axioms.txt"
import Audit
import EulerSphere
import Solution
set_option maxHeartbeats 0 in
run_cmd auditProject
LEAN
grep -E "^Axiom check passed .* in ${#sources[@]} modules[.]$" "$logs/axioms.txt" || failed "$logs/axioms.txt"
lake env lean -j1 --stdin > "$logs/statements.txt" 2>&1 <<'LEAN' || failed "$logs/statements.txt"
import Solution
#check @EulerSphere.conjecture_false
#print axioms EulerSphere.conjecture_false
#check @EulerSphere.special_rearrangement
#print axioms EulerSphere.special_rearrangement
#check @EulerSphere.special_not_congruent
#print axioms EulerSphere.special_not_congruent
#check @EulerSphere.special_rearrangement_pure
#print axioms EulerSphere.special_rearrangement_pure
#check @EulerSphere.classification
#print axioms EulerSphere.classification
#check @EulerSphere.conjecture_holds_otherwise
#print axioms EulerSphere.conjecture_holds_otherwise
#check @EulerSphere.nine_moments_suffice
#print axioms EulerSphere.nine_moments_suffice
#check @EulerSphere.exceptional_fibre
#print axioms EulerSphere.exceptional_fibre
#check @EulerSphere.exceptional_orbits_disjoint
#print axioms EulerSphere.exceptional_orbits_disjoint
#check @EulerSphere.eight_moments_do_not_suffice
#print axioms EulerSphere.eight_moments_do_not_suffice
#check @EulerSphere.Steady.scalar_identity
#print axioms EulerSphere.Steady.scalar_identity
#check @EulerSphere.Steady.stationary
#print axioms EulerSphere.Steady.stationary
#check @EulerSphere.Steady.stream_value
#print axioms EulerSphere.Steady.stream_value
#check @EulerSphere.Steady.vort_value
#print axioms EulerSphere.Steady.vort_value
#check @EulerSphere.Steady.antipodal_velocity
#print axioms EulerSphere.Steady.antipodal_velocity
#check @EulerSphere.Steady.energy_eq
#print axioms EulerSphere.Steady.energy_eq
#check @EulerSphere.Steady.modes_eq
#print axioms EulerSphere.Steady.modes_eq
#check @EulerSphere.Steady.identical_laws
#print axioms EulerSphere.Steady.identical_laws
#check @EulerSphere.Steady.casimirs
#print axioms EulerSphere.Steady.casimirs
#check @EulerSphere.Steady.scalar_separation
#print axioms EulerSphere.Steady.scalar_separation
#check @EulerSphere.signed_involution
#print axioms EulerSphere.signed_involution
#check @EulerSphere.signed_wave
#print axioms EulerSphere.signed_wave
#check @EulerSphere.signed_special
#print axioms EulerSphere.signed_special
#check @EulerSphere.signed_law
#print axioms EulerSphere.signed_law
#check @EulerSphere.signed_classification
#print axioms EulerSphere.signed_classification
#check @EulerSphere.mirror_obstruction
#print axioms EulerSphere.mirror_obstruction
#check @EulerSphere.Steady.mirror_scalars
#print axioms EulerSphere.Steady.mirror_scalars
#check @EulerSphere.Steady.mirror_velocity
#print axioms EulerSphere.Steady.mirror_velocity
LEAN
if grep -q 'sorryAx' "$logs/statements.txt"; then failed "$logs/statements.txt"; fi
test "$(grep -c 'depends on axioms' "$logs/statements.txt")" -eq 28
echo "Replaying all modules with the Lean kernel."
LEAN_NUM_THREADS=1 lake env leanchecker -v EulerSphere Solution > "$logs/replay.txt" 2>&1 || failed "$logs/replay.txt"
for path in "${sources[@]}"; do
  mod=${path%.lean}
  grep -Fxq "replaying ${mod//\//.}" "$logs/replay.txt" || {
    echo "Missing replay for $path" >&2
    exit 1
  }
done
echo "Kernel replay passed for ${#sources[@]} modules including the two import roots."
python3 -B exact/run.py > "$logs/exact.txt"
echo "The arithmetic checks passed. Fresh logs are in $logs."
if [[ ${1:-} == --trusted-local ]]; then
  python3 -B comparator/check.py --six
fi
