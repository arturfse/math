# Comparing the statements

A proof of the wrong formula can pass Lean. Suppose someone copied
the term $x^3/6$ in equation (2.1) as $x^3/7$. Would the checker notice?

The [configuration](../comparator.json) pairs two Lean modules.

- [Challenge](../Challenge.lean) defines the integral using only Mathlib and
  gives the statement of Theorem 1.1. The proof placeholder is intentional.
- [Susceptibility.Graph.Article](../Susceptibility/Graph/Article.lean#L94)
  proves the theorem without importing the challenge.

Run the following commands from `formal/`. After the [ordinary build](../),
on Linux with Bubblewrap available, the standard check is

```sh
lake comparator --config=comparator.json
```

The [local report](../verification/standard.json) records the build and
export of both modules, the statement comparison, the axiom check and
the default Lean kernel check. We ran it on macOS with
`--inadvisably-no-sandbox --json`. The warning about `sorry` comes from
the statement in `Challenge.lean`. The proof is in the other module.

Palomar uses the same configuration and selects its own kernel checkers.
The [metadata](../formalization.yaml) records the scope of the comparison.

## Local checks and a negative control

On macOS or Linux with Python 3.10 or later, the following commands run
without a process sandbox. Use them only with trusted sources and dependencies.

```sh
python3 -B comparator/check.py --six
```

Omit `--six` to run only the default kernel. The script exports the proof
once. It first substitutes $x^3/7$ in a temporary copy of the challenge.
Comparator must report a mismatch at `Susceptibility.Graph.kernel`.
The unmodified challenge must then pass. The [control](../verification/control-inputs.json)
and [successful run](../verification/six-inputs.json) record the same
`solution.ndjson` digest.

The [six local checkers](kernels.json) run in sequence. Con-leche and
con-ron run in verified mode with one worker each. The [report](../verification/six.json)
marks the build steps as skipped because the script built and exported
the two modules before calling Comparator. The reports go into
`.lake/comparison/` by default. Use `--out PATH` for a fresh directory.
