# The susceptibility peak

[Read the paper](paper.pdf) or open the [LaTeX source](source/paper.tex).

In the critical window, let $f$ be the rescaled limiting susceptibility.
The question is how fast it grows relative to its current value, so
the quantity to plot is $g=f'/f$.

At $\lambda=1$ the curve is still rising. From there to its maximum
it gains about 0.0000155044, just one part in 73,000 of its height.
The right panel of Figure 1 on page 2 shows the difference.

Theorem 1.1 puts the only stationary point of $g$ in the open interval

$$
1.008817680289224291912063856
<\lambda_*<
1.008817680289224291912063857.
$$

The derivative is positive to the left and negative to the right,
with $g''(\lambda_*)<0$. These statements concern the limiting curve.
They give no threshold for the size of a finite graph.

## Where to start checking

For the mathematical argument, read the [question after Theorem 1.3](https://arxiv.org/pdf/1611.08549v1#page=3)
and compare the definitions in Section 2. Pages 5 and 6 handle the two
tails, and the proof on the remaining interval ends on page 10.

To reproduce the three sign bounds on page 9, run the program printed
in Appendix A from this directory. Python 3.8 or later suffices.

```sh
python3 -BO source/anc/checks/exact.py
```

The [verification notes](VERIFICATION.md) explain the output, and the
[Lean instructions](formal/) give a separate check of the theorem.
[Challenge.lean](formal/Challenge.lean) states exactly what Comparator
checks, using only definitions built on Mathlib.

For Lemma 2.1 the paper removes a vertex from a finite graph. The Lean
proof gets the same identity directly from an integral equation.

## Hexagon

The [submission ZIP](submission/hexagon-source.zip) contains a single
`paper.tex` file. Its [11-page PDF](submission/hexagon.pdf) has the same
proof and figures as the [15-page version](paper.pdf). The four extra
pages in the latter print the Python verifier.

Hexagon applies one license to the whole upload. The submitted text
links to the [Lean project](formal/) and the [verification programs](source/anc/checks/),
which have a separate license. The [submission notes](submission/metadata.md)
include instructions for rebuilding both versions.

## License

[CC BY 4.0](../LICENSES/CC-BY-4.0.txt) covers the paper, figures and documentation.
[Apache 2.0](../LICENSE) covers the code, including the Lean
proofs and the Python listing in Appendix A.
