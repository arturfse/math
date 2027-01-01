#!/usr/bin/env bash
# Build and audit each module, then replay the proofs in the Lean kernel.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
if [[ $# -gt 1 || ( $# == 1 && "$1" != --cache-only ) ]]; then
  echo 'Usage: bash check-graph.sh [--cache-only]' >&2
  exit 2
fi

# Fetch only the Mathlib imports used in the proof and the challenge.
sources=(Susceptibility.lean Susceptibility/Graph/*.lean)
imports=("${sources[@]}" Challenge.lean)
mathlib=$(awk '
  $1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}
  $2 == "import" && $3 ~ /^Mathlib[.]/ {print $3}
' "${imports[@]}" | sort -u)
for mod in $mathlib; do
  if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${mod//.//}.olean" ]]; then
    # Mathlib module names contain no whitespace.
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $mathlib
    break
  fi
done
if [[ ${1:-} == --cache-only ]]; then exit 0; fi

logs=.lake/graph
mkdir -p "$logs"
modules=$(printf '%s\n' "${sources[@]}" | sed -e 's/\.lean$//' -e 's,/,.,g')
targets=$(printf '%s\n' "$modules" | sed 's/^/+/')
lake build $targets +Audit

failed() {
  printf 'Check failed. See %s for the full output.\n' "$1" >&2
  tail -n 25 "$1" >&2
  exit 1
}

# A plain Lean driver imports full proof bodies, including private declarations.
lake env lean --stdin > "$logs/axioms.log" 2>&1 <<'LEAN' || failed "$logs/axioms.log"
import Audit
import Susceptibility
run_cmd auditSusceptibility
LEAN
grep -E '^Axiom check passed for [0-9]+ declarations in [0-9]+ modules\.$' "$logs/axioms.log" ||
  failed "$logs/axioms.log"
awk '$1 == "theorem" && $2 == "Susceptibility.Graph.theorem11" {ok=1} END {exit !ok}' \
  "$logs/axioms.log" || failed "$logs/axioms.log"

cat > "$logs/statement.lean" <<'LEAN'
import Susceptibility.Graph.Wright

open Set Susceptibility.Graph
#print Susceptibility.Graph.Peak
#print Susceptibility.Graph.lower
#print Susceptibility.Graph.upper
#print Susceptibility.Graph.tightL
#print Susceptibility.Graph.tightU
#check Susceptibility.Graph.theorem11
#print axioms Susceptibility.Graph.theorem11
#check Susceptibility.Graph.Wright.answer
#print axioms Susceptibility.Graph.Wright.answer

example : ∃ z, Peak (deriv (Real.log ∘ profile)) z ∧ z ∈ Ioo tightL tightU := theorem11
LEAN
lake env lean --stdin < "$logs/statement.lean" > "$logs/statement.log" 2>&1 ||
  failed "$logs/statement.log"
cat "$logs/statement.log"

printf 'Replaying the graph modules (%s/replay.log)\n' "$logs"
lake env leanchecker -v Susceptibility > "$logs/replay.log" 2>&1 || failed "$logs/replay.log"
awk '
  FNR == NR && $1 == "replaying" { seen[$2] = 1 }
  /^Susceptibility([.]| )/ && !seen[$1] { print "Missing replay for", $1; exit 1 }
' "$logs/replay.log" "$logs/axioms.log" || failed "$logs/replay.log"
printf 'Theorem 1.1 passed the statement, axiom and kernel checks.\n'
