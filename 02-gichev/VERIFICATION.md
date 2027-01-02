# Verifying the results

The [statement index](STATEMENTS.md) maps the 23 rows of
[Section 6](paper.pdf#page=22) to 45 Lean declarations. Each row links to
the proof, the type printed by Lean and the corresponding lines of the
[standalone specification](formal/Challenge.lean). The
[metadata](formal/formalization.yaml) explains each claim in English.

## Inspect the saved comparison

From the directory containing this guide, use Python 3.10 or later.

```sh
cd formal
python3 comparator/check.py --check-saved
```

This command reads the saved results. To run the checks yourself, use
the following commands from `formal/` in a trusted checkout. The
[toolchain](formal/lean-toolchain) and [Lake manifest](formal/lake-manifest.json)
pin Lean and Mathlib to v4.37.1.

## Check the proofs

```sh
bash check.sh
```

The [script](formal/check.sh) downloads missing dependencies, builds the
library, audits axiom dependencies, checks which arguments the two proofs
use, prints statements and replays the compiled declarations with
`leanchecker`. It writes fresh logs to `.lake/checks/`. The saved logs
cover [axioms](formal/verification/axioms.txt),
[proof dependencies](formal/verification/routes.txt),
[statements](formal/verification/statements.txt) and
[kernel replay](formal/verification/replay.txt).

The paper counts 304 proof modules. The audit also covers the import
roots [Gichev](formal/Gichev.lean) and [Solution](formal/Solution.lean).
It permits only `propext`, `Classical.choice` and `Quot.sound`.
The counts include compiler-generated declarations.

## Compare the 45 statements

```sh
python3 comparator/check.py --six
```

The [driver](formal/comparator/check.py) runs Comparator without a sandbox.
It builds the modules, exports the two environments separately and passes
the exports to Comparator. This is why the [local report](formal/verification/comparator/Challenge.json)
marks the internal build and export stages as skipped. The
[export hashes](formal/verification/comparator/exports.json) identify the
inputs. Fresh reports go to `.lake/comparison/`.

The main comparison uses six kernel checks with `--six` (Lean default,
Lean paranoid, lean4lean, nanoda, con-leche and con-ron). Omit `--six`
for a shorter run with the default Lean checker. The
[configuration](formal/comparator.json) lists the targets and permitted
axioms.

The [Challenge](formal/Challenge.lean) imports only Mathlib and contains
one intentional proof placeholder for each target. The
[Solution](formal/Solution.lean) imports the proofs. The
[proof audit](formal/Audit.lean) rejects an import of the Challenge on the
proof side. Comparator checks the statements, their referenced definitions
and the permitted axioms. The specification was prepared from the same
Lean sources as the proofs. An error in translating an informal claim
could therefore be present on both sides.

### Deliberate errors

Each control changes a temporary copy of the Challenge and compares it
with the same proof export. Each test requires a rejection at the
expected declaration. A compilation error does not count as a rejection.

| Change to the specification | Expected mismatch | Local report |
| --- | --- | --- |
| Require zero tangent velocity | `nodalLines` | [ZeroVelocity](formal/verification/comparator/ZeroVelocity.json) |
| Replace divisibility by an inequality | `Spectrum.shared_spectrum` | [WrongDivisor](formal/verification/comparator/WrongDivisor.json) |
| Raise the circle threshold from 4 to 5 | `Conic.circles_iff` | [WrongThreshold](formal/verification/comparator/WrongThreshold.json) |
| Raise the equal-degree minimum from 2n to 2n + 1 | `SplitRoots.minimum` | [WrongMinimum](formal/verification/comparator/WrongMinimum.json) |

## Scope and history

The count of 45 includes auxiliary statements and both proofs of the
global gcd estimate. The two proof terms have the same type and share
lemmas. The [dependency log](formal/verification/routes.txt) records
the exclusions checked. In `gichev_complete` the common zero set may
be infinite. In the finite case, each unoriented tangent line contributes
one branch, even when the same arc is traversed in both directions.

The general perturbation argument after Theorem 3.8, the local-algebra
steps of the alternative proof of Proposition 3.2 and the additive-weight
remark in Section 4 remain on paper. The classification of harmonic
germs on a surface assumes an oriented isothermal chart. The checks
do not establish priority or replace human review.

[Version 1](https://hexagonmath.org/2701.01024v1) reports the
[original twelve-target comparison](https://github.com/arturfse/math/tree/e46a18632ff3db34705f386844839fe2a6de5a14/02-gichev/formal).
The [first local check of all 45 declarations](https://github.com/arturfse/math/tree/63dbe326dbe9bdeb1eea8feaa72ba1300f51160f/02-gichev/formal)
used several reference modules. The current configuration collects
those targets in one file under the
[Palomar Challenge rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
These reports describe local checks. An earlier submission stays tied
to its original commit.

## Reproduce the supplementary calculation

From the paper directory with SymPy installed, run

```sh
python3 source/polynomial_check.py
```

Compare the result with [the saved output](formal/verification/polynomial.txt).
The calculation checks polynomial identities and rational interval
bounds for the example in Section 5. The Lean proof does not read it.
