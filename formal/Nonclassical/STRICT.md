# Rounding and strictness

The Lean 4.37.0 extension proves **t:strict** in **sec:strict**, including the order-eight case. [Order seven and the combined consequences](SEVEN.md) use the same Hilbert-space predicates. All upper bounds in these two guides are unconditional.

## Entry points

```lean
import Nonclassical.StrictNumeric
open Nonclassical

example {n t : ℕ} {v : Family t n} (h : IsFamily v) (one : ∃ i, IsNonclassical (v i)) :
    t+2 < n ∧ t^2 < (n-t)*(n-t-2)^2 :=
  strict_upper h one
```

For \(b=n-t\), \(q=\lfloor\sqrt b\rfloor\), both [`t_strict`](Strict.lean#L30) and [`t_strict_spectral`](StrictSpectral.lean#L23) prove
\[
 t+2<n,\qquad
 \frac{t}{b-2}\le\max\{q,(b-1)/q-1\},\qquad
 t^2<b(b-2)^2 .
\]
They share the rounding proof, the reduction at equality and several operator and incidence calculations. Their last steps differ. The first uses a trace divisibility obstruction and three omitted positions at order eight. The second uses the actual eigenspace multiplicity and binary rank.

| Need | Declaration in `Nonclassical` |
|---|---|
| Rounding alone, before excluding equality | [`rounding_nat` and `rounding`](Rounding.lean) |
| The strict inequality from two nonzero projections | [`strict_of_two_projections`](Strict.lean#L48) |
| Literal floor, real strict ratio, strict improvement at nonsquares | [`strict_real` and `Strict.max_lt_sqrt`](StrictNumeric.lean) |
| Evaluable integer cap | [`integer_bound`](StrictNumeric.lean#L48) |
| Order eight with four outputs | [`strict_eight`](StrictEight.lean) or [`strict_eight_binary`](BinaryEight.lean) |
| Arbitrary sets and the ray-count formulation | [`strict_cardinality`](StrictSets.lean#L75) |

A family `v` assigns one vector in `EuclideanSpace ℂ (Fin n)` to each cell of each output indexed by `Fin t`. [`IsFamily`](Family.lean) requires an orthonormal basis on every row and column, and a basis of the actual mathlib complex tensor product for the cellwise products of every distinct pair of outputs. [`Checks.Conditions`](Checks.lean) expands the three basis conditions into orthonormality and full span. A nonclassical witness means two rows in one output have unequal sets of complex one-dimensional spans. It already gives \(t>0\). Other outputs are unrestricted. The assumption of just one possible nonclassical output is derived only where needed.

`Nat.sqrt` is the integer square root. [`Checks.strict_check`](StrictChecks.lean#L62) and [`Checks.strict_spectral_check`](EightChecks.lean) use the natural floor of `Real.sqrt`. The preliminary gap makes every natural subtraction in the bound ordinary integer subtraction and both real denominators positive. The natural disjunction is
\[
 t\le q(b-2)\quad\text{or}\quad q(n-2)\le(b-1)(b-2).
\]
`roundedCap b` uses \(q(b-2)-1\) at a square. Elsewhere it takes the larger of \(q(b-2)\) and \(\lfloor (b-1-q)(b-2)/q\rfloor\). For example it excludes \(t=11,n=18\) by rounding and \(t=21,n=30\) by strictness.

## Proof map

1. **Common positions.** [`IsFamily.common_bound`](SharedCounts.lean) proves **eq:common** for distinct cells with nonzero inner product. Equal rays are allowed. The set `common` excludes the two endpoints and requires zero competing mass at both. `Strict.point` uses Bessel's inequality if the same competing coordinate is active, and the product estimate for two different coordinates. It adds \(t\) at each endpoint when summing over the entire grid. `IsFamily.shared_bound` includes the two endpoints in the bound for the nonzero products.
2. **Rounding.** In the large branch \(t>q(b-2)\), [`Strict.one_or_full`](RoundingRows.lean) uses the earlier `IsFamily.partial_half` and the two-occurrence count. A nonfull multiplicity \(m\ge2\) would satisfy \(2m+3\le n\) and \((q^2+1)(n-m)+m\le n+(b-1)(b-2)\). `Strict.few` excludes these together, including \(q=2\). This replaces the paper's intermediate \(m<4\). The maximal positive overlap of distinct rays must then come from singletons. Each of the other rows contributes at least \(q+1\) terms. [`Strict.round_second`](Rounding.lean) combines the counts. `Strict.enough` handles \(b=3\) and `Strict.equality_parameters` gives \(b=q^2,\ q\ge2,\ t=q(q^2-2)\) at equality.
3. **Equality structure.** [`Strict.all_single`](TightArray.lean) uses the earlier partial and full multiplicity estimates. `Strict.companions` applies **p:two** to exclude a second nonclassical output. This saves the separate zero-or-one argument for every competing coordinate. `tight_of_equality` constructs a single orthogonal array with \(d=t+1\) coordinates, using the earlier `IsFamily.array_of_others`. The original vectors form bases on all its fibers. The sum of squared overlaps saturates the angle cap on the allowed positions. [`Checks.equality_structure_check`](FlatChecks.lean#L54) checks the injectivity on rays, classical companions and array together before either contradiction is imported.
4. **Arrays.** In `Nonclassical.Incidence`, `far A x` is \(D_x\), and `B A x y` is \(D_x\cap D_y\). [`Flat A s q`](ParallelLines.lean) requires an orthogonal array, a completion, \(d\ge2\) and modulus \(1/q\) on all allowed pairs for positive \(q\). [`Tight A s q`](TightArray.lean) adds precisely \(q\ge2,\ n=t+q^2,\ t+2q=q^3\). `Checks.flat_data_check` and `Checks.extremal_check` verify the correspondence with explicit projections, basis conditions and moduli. Neither predicate contains a phase rule or frame identity.
5. **Triangles.** The adjacent count gives \(q(n-2)\) common neighbors. The frame sum over them is \((n-2)\langle s_x,s_y\rangle\). Equality in the triangle inequality gives [`Tight.triangle`](TriangleRule.lean), the exact complex identity \(q\langle s_x,s_z\rangle\langle s_z,s_y\rangle=\langle s_x,s_y\rangle\). `Tight.terms_exact` gives \(q\) terms on each line missing the pair.
6. **Frame identities.** [`proj u` and `frame s S`](FrameOperators.lean) are the linear operators \(v\mapsto\langle u,v\rangle u\) and their finite sum \(M(S)\). `proj` is a projector when \(u\) is unit. [`Completion.neighbours` and `Tight.adjacent`](NeighbourFrame.lean) give **eq:adjacent**. For a distinct orthogonal pair, the common set has size \(b(b-1)\) and each induced degree equals \(t\). Hence \(\operatorname{tr} M(B)^2=n(b-1)\). [`Tight.ortho`](OrthogonalFrame.lean) proves **eq:ortho** by taking the trace of the square of the self-adjoint difference with \((q-1)I+(b-q)(R_x+R_y)\). This yields equality of operators on the whole space. [SpectrumChecks](SpectrumChecks.lean) restates both identities on arbitrary vectors with the sums expanded.

## The obstruction for large \(q\)

For \(w\in D_x\) write \(H=M(B_{xw})\), \(u=s_x-\langle s_w,s_x\rangle s_w\) and \(K=M(D_x\setminus(\{w\}\cup D_w))\). [DifferenceFrame](DifferenceFrame.lean) compares sums on the triple intersection, with the factor for arbitrary input phases. Set
\[
 P=K-q(b-q)uu^*.
\]
[TraceObstruction](TraceObstruction.lean) shows \(P^2=(b-q)P\) and \(\operatorname{tr}P=(t+1)(b-1)-(q-1)(b-1)\). The trace of the resulting idempotent is its range dimension, an integer. Substitution gives \(q\mid 2\). `Tight.parameter_two` produces an adjacent pair from the degree count.

The spectral route also identifies the paper's actual subspace. [`Tight.aligned`](AdjacentSpectrum.lean) explicitly rephases one endpoint and proves the difference and sum eigenvector formulas. On \(E=s_x^\perp\cap s_w^\perp\) the operator \((b-q)(I-R_w)-P\) equals \(H-(q-1)I\). [`Tight.high_projection`](PairMultiplicity.lean) shows that dividing by \(b-q\) projects onto \(E\cap\ker(H-(b-1)I)\). [`Tight.split_perpendicular`](PairSpectrum.lean) splits every vector in \(E\) into orthogonal summands with eigenvalues \(q-1\) and \(b-1\), allowing zero summands. For the latter eigenspace the dimension \(m\) satisfies \(qm+2=q^2\). `Tight.real_multiplicity` gives \(m=q-2/q\) over the reals. [`Checks.eigen_multiplicity_check`](SpectrumChecks.lean#L78) states the formula using mathlib's `Module.End.eigenspace`, two kernels and `Module.finrank`. This calculation does not use the prior divisibility conclusion.

## Order eight

Both arguments for \(q=2\) take place in `Nonclassical.Incidence.Four`. Here \(n=8,t=4,d=5\). On a fixed line \(L\) the support \(S_x=D_x\cap L\) of each external point has size four.

- [TransverseEight](TransverseEight.lean) counts intersections on a transverse line. The crossing is absent from both supports, so a pair has nonempty intersection. A single term would contradict orthogonality. The total \(16\) includes the self-intersection of size four, forcing the other six to have size two. For points on different parallels the intersection is also two, by the transverse count or the triangle identity.
- [ParallelEight](ParallelEight.lean) sums \(|S_x\cap S_y|\) over the 28 points whose supports contain a fixed \(a\in S_x\). The sum is \(28+3\cdot12=64\). The 24 points off the parallel through \(x\) each contribute two. The other four contribute four each and have support \(S_x\). This gives `rectangle`, where three zero corners force the fourth. [`Four.blocks`](EightBlocks.lean) spells out the two equal-sized parts on each line and the adjacency criterion between them.
- [StrictEight](StrictEight.lean) uses two points on a transversal and their column mates on \(L\). Choose the second mate to be a missing letter other than the crossing and the first mate. The rectangle property makes all three letters missing from both supports. The intersection count allows only two common omissions.
- [DiagonalLabels](DiagonalLabels.lean) aligns the seven noncentral points on both lines by a third coordinate. [BinaryEight](BinaryEight.lean) constructs the \(7\times7\) binary matrix obtained by deleting the zero row and column. Its rows are distinct, the diagonal vanishes, and it is symmetric with zero Gram matrix. [AlternatingSeven](AlternatingSeven.lean) proves its rank is at most three. Vanishing four-by-four principal determinants then expresses every row in terms of just two bits after fixing one nonzero entry. At most four rows are possible. This proves the required case of the alternating-rank obstruction without a general even-rank theorem.

Additional checks follow the longer order-eight calculations. [EightPhases](EightPhases.lean) proves that the two opposite values occur six times each, with equality of values equivalent to having a common neighbor inside \(B\). [EightSupports](EightSupports.lean) proves even intersections, complementarity, fourteen supports and four occurrences of each. [EightSigns](EightSigns.lean) independently proves the bound of fourteen for **any** collection of four-subsets of an eight-set with even pairwise intersections. Split by one letter and adjoin the constant sign vector to each class. Its Gram matrix is \(8I\), so the class has size at most seven. These extra counts are checked separately from the contradiction.

## Independent statements

The statement checks import the proofs and give separately typed statements. Equivalent predicates are checked both ways where used. They share the original mathematics. The separate routes above also share preliminary lemmas.

| File | What is checked |
|---|---|
| [FlatChecks](FlatChecks.lean) | Raw array and Hilbert-space conditions, equality structure |
| [StrictChecks](StrictChecks.lean) | Endpoint counts, rounding branches, literal floor, ratio, integer and two-projection versions |
| [SpectrumChecks](SpectrumChecks.lean) | Triangle, vector sums, degree, splitting and exact multiplicity |
| [EightLocalChecks](EightLocalChecks.lean) | Opposite phases, supports, parallel blocks and the general sign bound |
| [EightChecks](EightChecks.lean) | Binary matrix construction and obstruction, second strict proof |
| [SevenMatrixChecks](SevenMatrixChecks.lean), [SevenControl](SevenControl.lean) | Unitary bounds in orders six and seven, explicit nonvacuity example |
| [SevenLocalChecks](SevenLocalChecks.lean), [SevenChecks](SevenChecks.lean) | Local transition and modulus statements, actual families and arbitrary sets |

## Optional connection to the earlier construction

[EightMaximum](EightMaximum.lean) imports `StrictSets` and the existing `EightWitness`. [`eight_sizes`](EightMaximum.lean#L71) proves
\[
 t\in\mathtt{nonclassicalSizes}\ 8\quad\Longleftrightarrow\quad 0<t\le3.
\]
`eight_maximum` expresses \(M(8)=3\) as `IsGreatest (nonclassicalSizes 8) 3`. The upper bound uses strictness at \(q=2\). The lower bound uses the previous explicit `Incidence.Eight.attainable`, then restricts the three-output example while keeping a nonclassical output. This argument needs no certificate or species count.

For \(n\ge2\), `IsFamily.separation` finds two positions having nonzero inner product in one specified output and zero inner product in another. Hence two different indices cannot give identical functions or even functions related by one unitary and cellwise factors on the same grid. `sizes_iff_set` uses this injectivity and the nonclassical witness to identify the attainable sizes of indexed families with those of sets. [`Checks.eight_maximum_check`](EightMaximumChecks.lean#L37) restates the greatest size using the extended cardinality of a set, the tensor-product conditions and the total number of distinct rays. No identification under permutations of the grid is involved.

## Verification

Run the [formal checker](../check.py) as described in the [build guide](../README.md). The [axiom list](../../verification/axioms.log) and [kernel replay](../../verification/replay.log) cover these modules along with the earlier results.
