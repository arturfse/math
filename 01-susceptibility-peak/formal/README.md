# Theorem 1.1 in Lean 4.37.1

[Challenge.lean](Challenge.lean) states the theorem, starting
from the recurrence for the coefficients and the integral for the limiting
susceptibility. [Article.lean](Susceptibility/Graph/Article.lean#L94) proves it.

Let $f$ denote the integral in (2.2) of the [paper](../submission/hexagon.pdf)
and put $g = (\log f)'$. The theorem gives a unique zero $z$ of $g'$.
To the left of $z$ the derivative is positive and to the right it is
negative. The maximum is strict and $g''(z) < 0$. The first row of Table 1
locates it more precisely than the statement on page 1.

$$
1.008817680289224291912063856 < z < 1.008817680289224291912063857.
$$

```lean
theorem theorem11 :
    ∃ z, Peak (deriv (Real.log ∘ profile)) z ∧ z ∈ Ioo tightL tightU
```

| In the paper | In Lean |
| --- | --- |
| The function $f$ in (2.2) | [`profile`](Susceptibility/Graph/Excursion.lean#L78-L86) |
| The bracket on page 1, derivative signs, uniqueness and curvature | [`Peak`](Susceptibility/Graph/Shape.lean#L31) |
| Endpoints in Table 1, first row | [`tightL` and `tightU`](verification/statement.txt#L19-L22) |
| The question after Janson and Warnke's Theorem 1.3 | [`Wright.answer`](Susceptibility/Graph/Wright.lean#L151) |

## Scope

[Janson and Warnke](https://arxiv.org/pdf/1611.08549v1#page=3) asked whether
the logarithmic derivative is unimodal and has a unique maximum. They
conjectured that the maximizer exceeds one. Both endpoints above exceed
one. The [Wright module](Susceptibility/Graph/Wright.lean) also proves
that the second moment integral in their notation agrees with `profile`
and derives strict monotonicity on the two half-lines.

Lean starts from the analytic definitions. The random graph limit and
the interpretation of the coefficients as excursion moments come from
the [cited literature](../REFERENCES.md). In Lemma 2.1 the paper removes
a vertex from a finite graph. Lean obtains the same identity from an
[integral equation](Susceptibility/Graph/Identity.lean). The remaining
three rows of Table 1 have [separate numerical checks](../VERIFICATION.md).

## Reproduce the checks

From this directory, with [Elan](https://lean-lang.org/install/), Git
and Bash installed, run

```sh
bash check-graph.sh
```

The first build needs several GB for Lean and Mathlib. The script audits
the [axioms](Audit.lean) and [replays the proof modules](verification/replayed.txt).
The [saved audit](verification/audit.txt) covers private declarations as well.

[Comparator](comparator/) checks `Susceptibility.Graph.theorem11` against
the statement in [Challenge.lean](Challenge.lean). That file deliberately
leaves the proof blank with `by sorry`. The solution is built separately.
Its only axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Palomar

The [configuration](comparator.json) selects one theorem,
`Susceptibility.Graph.theorem11`. The [project record](formalization.yaml)
describes the statement and its sources. For a submission, use the full
commit SHA and the repository path
`01-susceptibility-peak/formal/comparator.json`.

The [Palomar preflight](../../.github/workflows/palomar.yml) runs only
when started manually from GitHub Actions. It runs the mechanical checks
on the selected revision in Linux. It does not submit or register the work.
The run log is public.

## Provenance

Artur Arslanov chose the question and coordinated the work. AI assistants
developed the argument and wrote the paper, code and formal proof.
The [project record](formalization.yaml) describes the sources, the use of
AI and the extent of human review. The earlier GitHub version belongs to
the same development. We make no claim of priority.

The Lean and Python code is licensed under [Apache 2.0](../../LICENSE).
The article, figures and documentation are licensed under
[CC BY 4.0](../../LICENSES/CC-BY-4.0.txt).
