# Reduction to at most one nonclassical output

Import `Nonclassical.Reduction` for **p:reduce** and `Nonclassical.TwoAsymptotic` for all parts of **p:two**. For the finite bounds alone, `Nonclassical.TwoOutputs` suffices. Both proofs use the [multiplicity estimates](../MULTIPLICITY.md). Names below omit the namespace `Nonclassical`.

## What is proved

[`p_reduce`](Reduction.lean#L77) proves Proposition **p:reduce** of the [paper](../../paper/rigidity.pdf). For **any** `v : Family t n` satisfying `IsFamily v`, if two outputs are nonclassical, their indices are equal. The parameter pairs are exactly \((n,t)=(7,3),(8,4),(9,4)\). There is no assumption that a nonclassical output exists or that the other outputs are classical.

```lean
import Nonclassical.Reduction

open Nonclassical

example {v : Family 4 9} (h : IsFamily v) :
    {i | IsNonclassical (v i)}.Subsingleton :=
  at_most_one (by decide) h
```

- [`at_most_one`](Reduction.lean#L85) gives the subsingleton statement, which allows the empty set. [`p_reduce_set`](Reduction.lean#L97) takes a literal set of \(t\) pairwise orthogonal squares.
- [`others_classical`](Reduction.lean#L91) gives a basis, ordinary Latin arrangement and unit phases for each other output once a nonclassical one is specified.
- [`p_reduce_labels`](Reduction.lean#L121) designates a possible exceptional index even in the all-classical case. [`LabelsOutside`](RemainingLabels.lean#L41) uses a single labeling per remaining output, alongside the actual row and column indices. Every pair of these \(t+1\) labels gives a bijection from cells to ordered pairs. [`LabelsOutside.line_basis`](RemainingLabels.lean#L79) proves the designated output is an orthonormal basis along each such label class. Its own placeholder label is unused.

The small-order result stops at **at most one**. The subsequent finite enumeration is outside this proof.

## Proof map

**The cost bound (eq:cost).** [`IsFamily.singleton_cost`](SingletonCost.lean#L71) proves \(t+a(w-1)\le n-1\) for \(n>1\), where \(a\) counts the singleton outputs at a fixed cell. The lower bound \(w\) is needed only for rows missing the chosen ray. The assumption \(n>1\) ensures a second row exists. [`IsFamily.tight_packing`](SingletonCost.lean#L84) gives individual support sizes and unique coverage of all other columns in the equality case. Together with the [multiplicity results](Multiplicity.lean#L171) this settles orders seven and eight.

**The matrix lemmas (l:three and l:3regular).** The [transition matrix](Transition.lean#L113) has entries \(\langle v(r,a),v(q,b)\rangle\). Lean proves membership in mathlib's complex unitary group by expanding on the second row basis.

- [`Transition.three`](Three.lean#L147) works in any finite dimension. If each column has at least three nonzero entries, no column meets four rows of weight three. Two different weight-three supports through a fixed column meet in two positions, so their union has size four. Any further support adding a fifth position must meet both in the same pair. Restriction to this pair would give three nonzero mutually orthogonal vectors in a complex plane. Summing squared moduli then shows that four such rows would fill the available columns. These rows have twelve incidences, but a common column of weight four and three other columns of weight at least three require thirteen.
- For a unitary of order nine with every row and column of weight three, [`Transition.regular_blocks`](Regular.lean#L136) produces independent row and column reindexings by \(\mathrm{Fin}\,3\times\mathrm{Fin}\,3\). Nonzero entries are precisely those with equal first indices. Lean uses transitivity of nonempty intersection of row supports. Two subsets of size at least two of the same three-element support must intersect. Counting incidences gives components of size three or four, and nine forces three components of size three.

**Two selected outputs at order nine (p:reduce).** The proof takes any two distinct nonclassical outputs \(X,Y\). This handles the cases of three and four nonclassical outputs at the same time. [`Nine.simultaneous`](Simultaneous.lean#L85) proves that a simultaneous singleton has support sizes \(3,3,1,1\) on every other row. A one-position expansion forces equality of rays. Hence each remaining output can account for at most one matching position on a given row, even before classicality is known.

Write \(s_X,s_Y\le3\) for the numbers of full rays. If \(Y\) has one, choose a cell \(y\) on a full transversal, also full in \(X\) when possible by [`IsFamily.full_intersection`](Simultaneous.lean#L32). In another row remove the full positions of both outputs, the column of \(y\), and the positions matching \(y\) in the two remaining outputs. [`Nine.positions_many`](Simultaneous.lean#L170) finds a row with at least \(4-s_X\) positions left. For \(s_Y\ge2\), use a second full transversal of \(Y\) to ensure that the column of \(y\) was already removed.

Each remaining position has [nonzero overlap with \(y\) in \(X\)](Simultaneous.lean#L112) because its overlap in \(Y\) vanishes. If \(s_X>0\), even one such meeting contradicts orthogonality to the full ray of \(y\). If \(s_X=0\), four weight-three rows meet at one column and every column has weight at least three, contradicting **l:three**.

[ReductionCounts.lean](ReductionCounts.lean#L63) independently checks the global calculation in **p:reduce**. The full cells common to two outputs are in bijection with pairs of full lines. The simultaneous singleton count is therefore \((9-s_X)(9-s_Y)\ge36\). A cell full in both would force all these singletons to share one of its four other coordinate rays, allowing at most \(4\cdot8=32\) cells. This calculation is separate from the row argument.

**All singletons (p:reduce).** [`Nine.one_block`](GridBlocks.lean#L84) uses the support form of the three-block decomposition. A third-row vector meeting two blocks would need at least two positions in each. Indeed, one position in a block forces all three partner positions in the other basis, leaving none for the second block. If the same grid column occurs in two supports of a fixed cell on two other rows, expansion through one row and the single-block property force two entries in that column to be nonorthogonal. Thus the eight supports are pairwise disjoint and would [require 24 columns](GridBlocks.lean#L114).

## General two-output bound (p:two)

[`p_two`](TwoOutputs.lean#L149) assumes two **distinct** nonclassical output indices and allows any number of further nonclassical outputs. With \(b=n-t\) it gives \(t+2<n\) and
\[
  2t^2\le (b+1)(b-2)^2.
\]
[`p_two_set`](TwoOutputs.lean#L171) uses a literal set with extended cardinality \(t\).

For \(n<2(t+1)\), [`IsFamily.partial_half`](TwoOutputs.lean#L67) gives \(2tm\le(b-1)(n-3)\) and \(2m+3\le n\) at every ray of multiplicity \(m<n\). The transversal count supplies a cell where both rays have multiplicity below \(n\). [`IsFamily.common_missing_rows`](TwoOutputs.lean#L91) finds at least three rows missing both rays there. The cell need not be a singleton in either output.

[`p_two_width`](TwoOutputs.lean#L112) applies the extended cost inequality to those two outputs. Under the two-output hypothesis and \(n<2(t+1)\), any real common lower bound \(w\) on support in missing rows satisfies \(2w\le b+1\). Using \(w=3\) gives \(t+5\le n\), yielding [a second proof](TwoOutputs.lean#L195) for orders seven and eight. Using \(w=t^2/(b-2)^2\) gives the finite inequality. At and beyond \(n=2(t+1)\) the finite inequality follows directly from \(t\le b-2\). The proof establishes the strict gap before division or casting natural subtractions.

[`deficit`](TwoAsymptotic.lean#L165) proves Corollary **c:deficit** from a family with at least one or two nonclassical outputs. It uses [`deficit_numeric`](TwoAsymptotic.lean#L101) to pass from the cubic inequality to the explicit bound with constant term minus one.

The project also records a weaker estimate. [`p_two_sqrt`](TwoAsymptotic.lean#L22) bounds the cubic by a shifted cube. [`p_two_explicit`](TwoAsymptotic.lean#L61) proves
\[
 t<n-2^{1/3}n^{2/3}+2\cdot2^{1/6}n^{1/3}.
\]
[`p_two_asymptotic`](TwoAsymptotic.lean#L202) chooses one error function \(E(n)=O(n^{1/3})\) before quantifying over the order, number of outputs and family. The upper estimate is one-sided and requires no sequence of families at every order.

## Verification

The independent [reduction statements](ReductionChecks.lean) and [two-output statements](TwoChecks.lean) use the underlying line and product bases. Run the [checker](../check.py) in a clean formal project to build all of them. The [axiom report](../../verification/axioms.log) and [kernel replay](../../verification/replay.log) include the preceding results. These results do not depend mathematically on an external catalogue.
