# Analytic order seven

[`Nonclassical.analytic_seven`](AnalyticSeven.lean#L16) proves simultaneous classicality for three pairwise orthogonal quantum Latin squares of order seven, using the original `IsFamily`. [`analytic_seven_deletion`](SevenByDeletion.lean#L49) proves the same statement with a different treatment of a single full ray and a unitary-matrix argument. These proofs establish **sec:seven** without enumeration. The [strict bound](STRICT.md) then gives the combined conclusion for all \(n\ge7\).

```lean
import Nonclassical.StrictSets
open Nonclassical

example {n : ℕ} (size : 7 ≤ n) {v : Family (n-4) n} (h : IsFamily v) :
    ∀ i, IsClassical (v i) :=
  h.classical_labels_iff.mp (four_deficit_exact size h)
```

## Exact scope

| Declaration | Assumptions and conclusion |
|---|---|
| `analytic_seven`, `analytic_seven_deletion` | `IsFamily v → HasClassicalLabels v` for `v : Family 3 7` |
| `seven_upper` | At order seven, any indexed family with a nonclassical output has \(t\le2\). This is the upper bound \(M(7)\le2\). |
| `four_deficit`, `four_deficit_exact` | \(7\le n\) and \(n-4\le t\), or exactly \(t=n-4\), imply simultaneous classical labels. |
| `five_gap` | \(7\le n\) and one nonclassical output imply \(t+5\le n\). |
| `seven_encard`, `four_deficit_encard` | Arbitrary sets of pairwise orthogonal squares. The size is taken in the extended naturals, including infinity. |
| `IsSquare.classical_count`, `IsSquare.nonclassical_count` | For a square the number of distinct complex rays is \(n\) exactly in the classical case, and exceeds \(n\) exactly in the nonclassical case. |

The simultaneous conclusion gives **one unitary per output**, constant over its entire grid, and one modulus-one factor per cell. The symbols in each row and column are permutations. For any two different outputs the ordered symbol pairs run through the product exactly once. [`Checks.four_deficit_check`](SevenChecks.lean#L53) expands this statement in terms of actual linear isometries of complex Euclidean spaces. The basis inputs are the [orthonormality and full-span conditions](Checks.lean), including the tensor condition for each pair.

To pass to an arbitrary number \(t\ge3\) of outputs, `IsFamily.retaining` keeps a chosen nonclassical output in the selected three. [`finite_of_nonclassical`](StrictSets.lean#L60) handles infinite-set concerns directly. An infinite family with that witness would have an \((n+1)\)-element subset containing it, contrary to the earlier gap bound. Thus the natural cardinality used by `strict_cardinality` is legitimate. In [SevenChecks](SevenChecks.lean) the set statement `SetConditions` is equivalent to the two hypotheses on squares and pairs. `strict_set_check`, `four_deficit_set_check` and `seven_set_check` need no separate finiteness assumption.

## The local argument

Here `Seven` means `Nonclassical.Seven`. In an output \(s\), `support s (r,a) p` consists of the columns \(b\) with \(\langle s_{r,a},s_{p,b}\rangle\ne0\). Its cardinality is the row weight of the transition. A full ray occurs seven times. The earlier **p:mult** gives multiplicities one and seven at these parameters. A nonclassical output has at most two full rays.

1. [SevenBlock](SevenBlock.lean) proves `Seven.forbidden_block`. In an isolated full three-by-three block, a point overlapping one chosen center must overlap at least four of the six centers. Indeed, if it hits just one letter of one triple, every letter of the opposite triple is forced, since a single nonzero term cannot sum to zero. Use the squared overlap with the chosen center as weight. `hits_bound` gives at most \(3+4p(x,y)\) total weight hitting a center \(y\). Summing separately over the two triples gives at most \(13+13\), whereas the lower bound is \(4\cdot7=28\). This is the paper's weighted contradiction written in terms of hits and competing mass. It avoids choosing a separate basis of a three-dimensional subspace.
2. [SevenTransitions](SevenTransitions.lean) retains the full unitary transition matrix and the two sets of undeleted indices, `kept`. The [`Window`](DuplicateTriples.lean) conditions record support containment on both sides, weights three or four, no one-letter column intersections and no isolated full block. The ordinary row and column bounds come from the angle and disjointness estimates. This representation avoids arbitrary renumbering of the two remaining bases.
3. [DuplicateTriples](DuplicateTriples.lean) uses row elimination on two unitary rows with the same triple. A row meeting just two letters would force too small a column. The remaining possibilities force a closed block. [MixedRows](MixedRows.lean) shows that each different row meeting a triple has two letters in it and two outside it. Thus the retained triples are disjoint and there are at most two. [TripleExclusion](TripleExclusion.lean) rules out even one triple at size seven. Each of the three internal pairs must occur in a mixed row. The outside pairs must be disjoint, demanding six letters among four.
4. With two full rays, each retained row has weight exactly three by the budget for the six other grid rows. The earlier `IsSquare.no_five` excludes the resulting five-by-five pattern. With one full ray, each transition on six retained indices needs at least \(22\) nonzeros as at most two rows can be triples. Averaging over the six other grid rows would require \(6\cdot22\le6\cdot21\). This proves `Seven.not_one`.
5. [SevenDeletion](SevenDeletion.lean) instead checks the paper's **local** deletion argument. It identifies the original row coordinate through `outsideIndex`. A full point of the second row has four allowed points in the first. At least three are retained. For each of these the deleted second-row point is an available position where the coefficient is zero. Its remaining weight is therefore exactly three. `deletion_triples` and `no_one_by_deletion` give the contradiction in each transition separately.
6. [SevenRectangles](SevenRectangles.lean) gives intersection size two, the second row through each letter pair, and equality of opposite moduli by both orthogonality equations. [`design_equal`](SevenDesign.lean) propagates these equalities around the paper's four rectangles. [SevenModuli](SevenModuli.lean) uses the unit row norm to deduce modulus \(1/2\) for each nonzero coefficient.
7. At this point **p:reduce** supplies classical companions, and the original vectors form bases on every line of an orthogonal array with four coordinates. `Strict.of_cap` shows that every noncollinear pair attains modulus \(1/2\). The direct deletion route uses **p:reduce** already at step 5. [`Checks.flat_seven_check`](SevenLocalChecks.lean) states the resulting array condition before importing the final contradiction.
8. [SevenLines](SevenLines.lean) proves `Seven.no_flat` for **any** such array and completion. There is an adjacent pair. Its eleven common neighbors split on each direction as one triple and four pairs on the five missing lines. The two summands in each pair equal half the endpoint inner product. The exceptional line in another direction meets the triple in at most one point. Removing that point, or any point if the lines miss inside the triple, leaves two forced summands and makes the third zero. This contradicts its membership in the common set. [`Checks.no_flat_seven_check`](SevenChecks.lean#L13) states all array assumptions directly.

## A separate unitary result

[SevenUnitary](SevenUnitary.lean) applies the retained-index proof to an entire unitary. [`Checks.UnitaryData`](SevenMatrixChecks.lean) asks for \(MM^*=I\), all row and column weights between three and four, and absence of an isolated full three-by-three block. `Checks.window_check` proves equivalence to the all-indices case of `Window`. At size six there are at most two triples on each side. At size seven every weight equals four and every nonzero entry has modulus \(1/2\).

[SevenControl](SevenControl.lean) verifies a concrete order-seven example for these local hypotheses. Take the circulant with coefficients \((-1,1,1,0,1,0,0)/2\). Lean checks the small integer dot products and counts using ordinary kernel reduction, then proves unitarity over \(\mathbb C\). The example concerns one transition only. It supplies no lower bound for \(M(7)\).

## Audit boundary

Both order-seven routes share the forbidden-block proof, the support lemmas, the design argument and the eleven-point contradiction. The order-seven argument gives an upper bound. It makes no order-seven lower-bound claim, order-nine exclusion, finite coverage claim or classification count. The optional [exact result at order eight](STRICT.md#optional-connection-to-the-earlier-construction) uses a previously proved construction. See the [build and trust notes](STRICT.md#verification) for the scope of the checks and the replay instructions.
