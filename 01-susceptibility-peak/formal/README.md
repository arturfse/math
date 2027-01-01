# Theorem 1.1 in Lean 4.37.1

```sh
bash check-graph.sh
```

Requires [Elan](https://lean-lang.org/install/), Git and Bash.
The first build needs several GB for Lean and Mathlib.
[Our run](verification/audit.txt) ended with

```text
Axiom check passed for 1730 declarations in 60 modules.
Theorem 1.1 passed the statement, axiom and kernel checks.
```

## [Article.lean, line 94](Susceptibility/Graph/Article.lean#L94)

```lean
theorem theorem11 :
    ∃ z, Peak (deriv (Real.log ∘ profile)) z ∧ z ∈ Ioo tightL tightU
```

| In the paper | In Lean |
| --- | --- |
| The integral $f$ in (2.2) | [`profile`](Susceptibility/Graph/Excursion.lean#L77-L85) |
| Uniqueness, derivative signs and curvature | [`Peak`](Susceptibility/Graph/Shape.lean#L31) |
| Endpoints in Table 1, first row | [`tightL` and `tightU`](verification/statement.txt#L19-L22) |
| The question after Janson and Warnke's Theorem 1.3 | [`Wright.answer`](Susceptibility/Graph/Wright.lean#L151) |

The proof starts from the integral. Section 2 cites the probability
results that identify it with the random graph limit.

The [build script](check-graph.sh) runs the [axiom audit](Audit.lean) and
[replays each module](verification/replayed.txt). For a separate comparison
against a second statement of the problem, see [Comparator](comparator/).
