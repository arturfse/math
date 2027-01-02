# Verifying the results

Start with [Section 6](paper.pdf#page=22) and the [statement index](STATEMENTS.md).
The index links the 45 entries in the 23 rows of the table to their proofs
and to the corresponding output from Lean.

## Reproduce the proof checks

Use Lean and Mathlib v4.37.1. The [toolchain](formal/lean-toolchain)
and [Lake manifest](formal/lake-manifest.json) pin the versions. From
this directory, with Lean, Lake, Git, Bash and Python 3 installed, run

```sh
cd formal
bash check.sh
python3 comparator/check.py --check-saved
```

The first run downloads missing dependencies. The shell script builds the
library, audits axiom dependencies, checks which arguments the two proofs
use, prints statements and replays the compiled declarations with
`leanchecker`. Fresh logs go to `.lake/checks/`. The saved logs are
[axioms](formal/verification/axioms.txt), [proof dependencies](formal/verification/routes.txt),
[statements](formal/verification/statements.txt) and [kernel replay](formal/verification/replay.txt).

The paper counts 304 proof modules. This checkout also audits two import
roots, [Gichev](formal/Gichev.lean) and [Solution](formal/Solution.lean).
The proof audit permits only `propext`, `Classical.choice` and `Quot.sound`.
Compiler-generated declarations are included in the counts.

## Compare all 45 statements

This supplement follows [the published version](https://hexagonmath.org/2701.01024v1).
The original proof files and the twelve-target Palomar configuration remain
unchanged. The expanded check selects every declaration listed in the
[statement index](STATEMENTS.md) as a direct target, including both proofs
of the global bound. Multiple declarations may concern the same theorem.

From `formal/`, inspect the saved reports and the SHA-256 hashes of the local
sources with Python 3.10 or later.

```sh
python3 comparator/check_full.py --check-saved
```

To rebuild and repeat the comparison, use a trusted checkout. The command
uses the local Comparator without a sandbox and writes fresh reports under
`.lake/comparison-full/`.

```sh
bash check.sh --cache-only
python3 comparator/check_full.py --six
```

Omit `--six` for a shorter run with the default Lean checker. The full run
checks the theorem statements, their referenced definitions and the
permitted axioms. The six programs are Lean default, Lean paranoid,
lean4lean, nanoda, con-leche and con-ron. The [report](formal/verification/comparator-full/FullChallenge.json)
marks building and exporting as skipped inside Comparator because the
[driver](formal/comparator/check_full.py) performs both steps first and
passes the two exports to Comparator. The reference and proof exports
have [separate hashes](formal/verification/comparator-full/exports.json).

### What the check compares

* [FullSolution](formal/FullSolution.lean) imports the original proofs.
  The driver checks where Lean found each theorem and audits its axiom
  dependencies. No reference module enters this import tree.
* [FullChallenge](formal/FullChallenge.lean) imports a separate set of
  [reference modules](formal/Reference) built on Mathlib. Each target has
  an intentional `sorry` on this side only. Helper proofs used in the
  definitions are included. No proof module enters the reference tree.
  Both sets of module names are in the [origin log](formal/verification/comparator-full/origins.json).
* The reference transcribes the existing Lean definitions and theorem
  statements with their proofs removed. It was prepared from the same
  sources as the solution. A shared error in the original interpretation
  can survive this comparison. Read the mathematical hypotheses and the
  definitions on both sides when evaluating the claims.

The [45-target configuration](formal/comparator/full.json) is a local
supplement. Its reference uses project modules, which the
[Palomar challenge rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
exclude. The [Palomar configuration](formal/comparator.json) uses the
original standalone challenge. Neither a new registration nor a change
to the paper is implied by these reports.

### Deliberate errors

Each control compiles a temporary copy of a reference module and asks
Comparator to check the affected target against the same proof export.
A build error or a failure at any other declaration fails the test.

| Change to the reference | Expected mismatch | Report |
| --- | --- | --- |
| Allow only zero tangent velocity | `nodalLines` | [Rejected](formal/verification/comparator-full/ZeroVelocity.json) |
| Replace divisibility by an inequality | `Spectrum.shared_spectrum` | [Rejected](formal/verification/comparator-full/WrongDivisor.json) |
| Raise the circle threshold from 4 to 5 | `Conic.circles_iff` | [Rejected](formal/verification/comparator-full/WrongThreshold.json) |
| Change the equal-degree minimum from 2n to 2n + 1 | `SplitRoots.minimum` | [Rejected](formal/verification/comparator-full/WrongMinimum.json) |

## Reproduce the original twelve-target comparison

The Python command above checks **saved reports**. To rerun the comparison
on a trusted checkout, stay in `formal/` and run

```sh
python3 comparator/check.py --six
```

The script uses the local Comparator without a sandbox. Run it only on
sources you trust. It exports [Solution](formal/Solution.lean) separately
from [Challenge](formal/Challenge.lean). The latter contains twelve
intentional proof placeholders and imports no proof module. The proof
library never imports the challenge. [Audit](formal/Audit.lean) checks
that separation.

The [positive report](formal/verification/comparator/Challenge.json)
records six kernel checks. Both negative controls must fail for the
specified reason. [ZeroVelocity](formal/verification/comparator/ZeroVelocity.json)
requires a zero tangent vector. [WrongDivisor](formal/verification/comparator/WrongDivisor.json)
changes divisibility to an inequality. The script changes temporary
copies and keeps fresh reports in `.lake/comparison/`.

## Scope

Read the definitions in the challenge before interpreting a successful
comparison. A regular arc supplies a line, so reversing the arc does
not count a second branch. Finiteness is an alternative in
`gichev_complete`. The two proofs of the gcd bound agree in type and
share several lemmas. The [dependency log](formal/verification/routes.txt)
lists shared declarations and the exclusions actually checked.

The original twelve targets include the explicit quintic. The extended
check also covers Theorems 3.8, 4.1 and 4.3, the degree threshold for
curves and the other declarations in Section 6. The general perturbation
argument after Theorem 3.8, the local-algebra argument for the minimum
weight and the additive-weight remark after Theorem 4.1 remain on paper.
The surface results use a supplied chart where one is required. Neither
check establishes priority or replaces a human review of the statements.

## Reproduce the supplementary calculation

From the paper directory with SymPy installed, run

```sh
python3 source/polynomial_check.py
```

Compare the result with [the saved output](formal/verification/polynomial.txt).
The calculation checks polynomial identities and rational interval
bounds for the example in Section 5. The Lean proof does not read it.
