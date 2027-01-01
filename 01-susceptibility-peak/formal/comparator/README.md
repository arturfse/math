# Comparing the statements

A proof of the wrong formula can pass Lean. For instance, suppose
someone copied the term $x^3/6$ in equation (2.1) as $x^3/7$.

[Expected.lean.in](Expected.lean.in) spells out the problem using only Mathlib.
The [comparison script](check.py) makes just this change in a temporary
copy. The [control run](../verification/control.json) must fail at
`Susceptibility.Graph.kernel`. The script then restores the 6 and
checks the same proof against the original question.

Run the [ordinary build](../) first. From the `formal` directory use
Python 3.10 or later on macOS or Linux. These commands run without a
process sandbox. Use them only with sources and dependencies you trust.

```sh
python3 -B comparator/check.py
```

To include all [six checkers](six.json), run this instead.

```sh
python3 -B comparator/check.py --six
```

The temporary question has `sorry` in place of a proof. Expect a warning
when Lean exports it. The solution is built separately.
The [audit](../Audit.lean) allows only `propext`, `Quot.sound` and
`Classical.choice`. It also checks private declarations and rejects
new axioms and partial or unsafe declarations.

The checkers run one at a time. Con-leche and con-ron run in verified mode
with one worker each. The script removes the large temporary exports.
It keeps the reports in `.lake/comparison/` unless you specify a fresh
directory with `--out PATH`.

In the [saved report](../verification/six.json), `compare_statements`,
`check_axioms` and all six entries in `kernel_reports` succeeded.
Compare the `solution.ndjson` hashes of the [control](../verification/control-inputs.json)
and [original](../verification/six-inputs.json) to check that both
runs used the same proof.

The comparison covers `Susceptibility.Graph.theorem11`. The ordinary
Lean build also checks `Wright.answer`. To compare either statement with
the paper, read [the definitions Lean printed](../verification/statement.txt).
