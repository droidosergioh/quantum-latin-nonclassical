# Plane and multiplicity results

This extension to the Lean 4.37.0 angle project covers **l:plane**, **l:mult** and **p:mult**, through the end of `rep.tex`. The original project files are unchanged. Import `Nonclassical.Multiplicity` for all results below, or `Nonclassical.Plane` for the plane results alone. Names below omit the namespace `Nonclassical`.

## Statements

- [`plane`](Nonclassical/Plane.lean#L219) takes a complex subspace of dimension two containing three entries of one output. Two are orthogonal and the third represents a different ray from each. Then \(2(t+1)\le n\). Selecting an output already implies \(t>0\).
- [`no_two_expansion`](Nonclassical/Plane.lean#L266) excludes exactly two nonzero coefficients when \(n<2(t+1)\), for a basis **of entries of that output**. `no_two_row` and `no_two_col` specialize this to grid lines. `no_two_mass` excludes positive squared overlaps summing to one on any orthogonal pair of entries.
- [`l_mult`](Nonclassical/Moments.lean#L230) gives the lower bound, both upper bounds, and the equality conditions for \(0<m<n\). The selected cell ensures \(m>0\). The lower bound needs only a uniform estimate on missing rows of the selected output. The upper bounds are proved independently of this estimate.
- [`p_mult`](Nonclassical/Multiplicity.lean#L171) gives the following conclusions for **each** output. The multiplicity alternative includes classical outputs. The cap counts distinct complex lines in the selected nonclassical output. [`basis_table`](Nonclassical/Occurrences.lean#L231) supplies \(w\) for any basis of entries missing the chosen ray.

| Order \(n\) | Outputs \(t\) | Lower bound \(w\) | Multiplicities of occurring rays | Cap on full rays if nonclassical |
|---:|---:|---:|---|---:|
| 7 | 3 | 3 | 1 or 7 | 2 |
| 8 | 4 | 4 | 1 or 8 | 0 |
| 9 | 4 | 3 | 1 or 9 | 3 |

`plane_set`, `no_two_expansion_set` and `p_mult_set` take a member of a literal set of \(t\) squares. All results are implications from the basis hypotheses. They make no existence claim.

## Notation and proof

| Paper | Lean |
|---|---|
| Output \(X\), coordinates including grid labels, competitors \(D\) | `v i`, `coord v`, `competitors i` |
| Occurrence set \(S\), multiplicity \(m\) | `occ (v i) x`, `mult (v i) x` |
| \(q_j(z),r_z,R,\Omega\setminus(S\cup R)\) | `q v i x j z`, `rMass v i x z`, `free v i x`, `active v i x` |
| \(F\) and its support | `crossTerm`, `shared` |
| Distinct full lines and the cells they cover | `fullRays`, `fullCells` |

Write \(d=t+1\) and \(r_z=\sum_{j\in D}q_j(z)\). For the plane argument, if \(v_z=a v_x+b v_y\), Lean uses \(u=\bar b v_x-\bar a v_y\). It proves \(\|u\|=1\) and \(u\perp v_z\), then sums the three weighted competing masses to obtain \(3d\le n+d\).

[Coordinates](Nonclassical/Coordinates.lean) proves the product basis and Parseval identities for the two added labels as well as the outputs. [`IsFamily.q_eq_projection`](Nonclassical/Occurrences.lean#L145) identifies the finite overlap sum with the squared norm of the orthogonal projection. For \(K=n-t-1+tm\), the proof of [the moment bounds](Nonclassical/Moments.lean) sums
\[
  ((n-1)r_z-K)^2+(n-1)^2\sum_{j\in D}q_j(z)(1-q_j(z))
\]
outside \(S\cup R\). The sum equals \(K^2\) times the gap in the first upper bound. At equality every \(q_j(z)\) belongs to \(\{0,1\}\), and \(r_z=K/(n-1)\) outside \(S\cup R\). Finite induction proves the second bound by inclusion-exclusion.

To rule out multiplicity three at order nine, [`Nine.no_three`](Nonclassical/Exceptional.lean#L205) first finds one orthogonal partner with \(F\ne0\) by expanding a witness from a missing row. [Weighted zero sums](Nonclassical/ZeroSum.lean) force at least ten support cells. Three competitors need at least nine more disjoint cells in \(R\), which has only eighteen.

Each [full transversal](Nonclassical/Full.lean) contributes \(n-d\) to the sum of \(1-a_x(z)\) over \(z\ne x\) for a singleton \(x\). Four full rays at order nine would leave five row vectors with expansions of weight three in both directions. [`IsSquare.no_five`](Nonclassical/Multiplicity.lean#L65) fixes one support and counts its intersections with all five, including itself. The lower bound is \(5\cdot2\) and the upper bound is \(3\cdot3\).

## Checks and reproducibility

[MultiplicityChecks.lean](Nonclassical/MultiplicityChecks.lean) uses [the original explicit Hilbert-space conditions](Nonclassical/Checks.lean#L28) on rows, columns and cellwise tensor products. Its four checks restate the results using complex spans, ordinary coordinate coefficients, mathlib orthogonal projections on an exact occurrence set, and the extended cardinality of the set of full lines. The proof modules are independent of these checks.

The [clean build](../verification/build.log) used the cached Lean and mathlib 4.37.0 toolchain. All 33 new axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](../verification/replay.log) covered these 15 modules along with the later extensions against their compiled imports. It used Lean's own kernel and the existing mathlib cache.

Run the commands in [README.md](README.md) to check these results together with the general bound. The [axiom log](../verification/axioms.log) covers both sets of declarations.
