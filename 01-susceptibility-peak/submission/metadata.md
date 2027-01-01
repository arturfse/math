# Hexagon submission draft

Strict unimodality of the logarithmic derivative of susceptibility in the critical random graph

[Abstract](abstract.txt)

[Source archive](hexagon-source.zip)

[PDF built from the ZIP](hexagon.pdf)

## Classification and license

The primary subject is Probability (math.PR), with Combinatorics
(math.CO) as a cross-list. The MSC 2020 codes are 05C80 (random graphs)
and 60C05 (combinatorial probability).

Use [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt) for the upload. The ZIP
contains the paper and figures. The Lean project and Python programs
remain on GitHub under [Apache 2.0](../../LICENSES/Apache-2.0.txt).

## Version comment

11 pages. The Lean 4 proof of Theorem 1.1 starts from the integral in (2.2).
The [project repository](https://github.com/arturfse/math/tree/main/01-susceptibility-peak)
contains the formal proof, the numerical checks and the verification logs.

## Contributions

Artur Arslanov chose the research direction and coordinated the work.
AI assistants, including OpenAI Codex, developed the proof, searched the
literature, drafted and edited the paper, wrote the verification programs
and formalized the result in Lean. Later AI reviews led to revisions of the
argument and the checks. The manuscript has had no independent human review.

The formalization proves Theorem 1.1 for the integral in (2.2).
The identification with a random graph limit and the interpretation
of the coefficients as excursion moments rely on published work.
The [verification notes](../VERIFICATION.md) describe the checks.

For corrections, use the email address in Section 6 or
[GitHub Issues](https://github.com/arturfse/math/issues).

## Rebuilding the files

From the paper directory, run the following command with Python 3 and
pdfLaTeX on your path.

```sh
python3 -B submission/build.py
```

The [build script](build.py) compiles the full [paper](../paper.pdf)
and separately typesets the contents of the [upload ZIP](hexagon-source.zip).
The upload has one entry point, `paper.tex`. Section 6 links to the code
and the instructions for checking it.

## Before deposit

Use the spelling in Section 6 for the submitting contributor. The text
is primarily AI-generated. In the provenance statement, describe what
you personally checked and understood. State any limits on that review.
Confirm that you can distribute the work under the selected license.

[Hexagon deposit information](https://hexagonmath.org/about) and
[submission guidelines](https://hexagonmath.org/guidelines).
