# Statements and proofs

Each statement links to the separate [specification](formal/Challenge.lean) and to its proof in the [Lean project](formal/). The [paper](paper.pdf) gives the notation and arguments.

Eight targets cover the bound, equality orders, necessary rotated forms, angular momentum identities, consequences for integer and half-integer spin and the maximum order at spin eight. The grid argument and explicit examples are internal Lean results.

| Paper | Specification | Lean | Content |
| --- | --- | --- | --- |
| Theorem 1.1 | [`spin_bound`](formal/Challenge.lean#L22) | [Proof](formal/Solution.lean#L17) | For N ≥ 1 and t ≥ 1 a nonzero pure state with direction-independent moments of orders 1 through t requires N ≥ ⌊(t + 2)²/4⌋. |
| Theorem 1.1 | [`spin_bound_attained_iff`](formal/Challenge.lean#L35) | [Proof](formal/Solution.lean#L33) | At the lower bound such a state exists exactly for t = 1, 2, 3 or 5. |
| Theorem 1.1, Section 4 | [`spin_tight_state`](formal/Challenge.lean#L50) | [Proof](formal/Solution.lean#L55) | Every equality vector has the corresponding explicit homogeneous polynomial form up to nonzero scale and an SU(2) substitution. |
| Section 3 | [`spin_order_half`](formal/Challenge.lean#L68) | [Proof](formal/Solution.lean#L77) | When N = 2t and t ≥ 1, order t is possible precisely for t = 1, 2 or 3. |
| Sections 1–2 | [`spin_relations`](formal/Challenge.lean#L80) | [Proof](formal/Solution.lean#L96) | The specified diagonal and raising matrices satisfy [Jz, J₊] = J₊ and [J₊, J₋] = 2Jz. |
| Sections 1 and 3 | [`spin_order_limit`](formal/Challenge.lean#L88) | [Proof](formal/Solution.lean#L106) | Under the hypotheses of the main bound, t ≤ √(4N + 1) − 2. |
| Section 3 | [`spin_floor`](formal/Challenge.lean#L100) | [Proof](formal/Solution.lean#L128) | For N = 2t + 1 and t ≥ 1, existence of an order-t state implies t ≤ 3. |
| Section 4 | [`spin_eight_max`](formal/Challenge.lean#L112) | [Proof](formal/Solution.lean#L143) | At N = 16 a state with isotropic moments up to order t exists exactly when t ≤ 5, including the vacuous order zero. |

## Scope

The matrix test omits the constant positive squared norm in the denominator. The equality result gives polynomial forms under SU(2) substitutions. Geometric identification of their roots, comparisons with designs, the subspace argument and five extra exclusions are outside Lean. Separate exact arithmetic supports the exclusions. The all-size conjecture of Björk and coauthors remains open here.

[Verification](VERIFICATION.md) · [Project](README.md)
