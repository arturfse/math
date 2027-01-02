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
sources=(AC.lean Solution.lean)
while IFS= read -r p; do sources+=("$p"); done < <(find AC -name '*.lean' -type f | LC_ALL=C sort)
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
lake build AC Solution Challenge Audit
failed() {
  tail -n 25 "$1" >&2
  exit 1
}

# These stdin drivers load private declarations and theorem bodies.
lake env lean -j1 --stdin > "$logs/axioms.txt" 2>&1 <<'LEAN' || failed "$logs/axioms.txt"
import Audit
import AC
import Solution
set_option maxHeartbeats 0 in
run_cmd auditProject
LEAN
grep -E "^Axiom check passed .* in ${#sources[@]} modules[.]$" "$logs/axioms.txt" || failed "$logs/axioms.txt"
lake env lean -j1 --stdin > "$logs/statements.txt" 2>&1 <<'LEAN' || failed "$logs/statements.txt"
import Solution
#check @spin_bound
#print axioms spin_bound
#check @spin_bound_attained_iff
#print axioms spin_bound_attained_iff
#check @spin_tight_state
#print axioms spin_tight_state
#check @spin_order_half
#print axioms spin_order_half
#check @spin_relations
#print axioms spin_relations
#check @spin_order_limit
#print axioms spin_order_limit
#check @spin_floor
#print axioms spin_floor
#check @spin_eight_max
#print axioms spin_eight_max
LEAN
if grep -q 'sorryAx' "$logs/statements.txt"; then failed "$logs/statements.txt"; fi
test "$(grep -c 'depends on axioms' "$logs/statements.txt")" -eq 8
echo "Replaying all modules with the Lean kernel."
LEAN_NUM_THREADS=1 lake env leanchecker -v AC Solution > "$logs/replay.txt" 2>&1 || failed "$logs/replay.txt"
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
