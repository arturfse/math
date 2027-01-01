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

## Compare the twelve selected statements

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

The twelve targets include the explicit quintic. Other results,
including Theorems 3.8, 4.1 and 4.3 and the full degree threshold for
curves, have Lean proofs without separate Comparator specifications.
Section 6 lists arguments confined to the paper. Neither the kernel nor
Comparator decides whether the formal statements capture the intended
historical questions.

## Reproduce the supplementary calculation

From the paper directory with SymPy installed, run

```sh
python3 source/polynomial_check.py
```

Compare the result with [the saved output](formal/verification/polynomial.txt).
The calculation checks polynomial identities and rational interval
bounds for the example in Section 5. The Lean proof does not read it.
