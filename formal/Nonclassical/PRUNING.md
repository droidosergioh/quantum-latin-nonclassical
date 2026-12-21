# Kernel pruning and changes of basis

This is the optional **sec:sw** extension of the [incidence proof](INCIDENCE.md). Names below are in `Nonclassical.Incidence` unless a different namespace is given.

## What follows without a catalogue

- [`Eight.Example.completion`](EightWitness.lean) constructs completions with \(8+2j\) rays for each \(0\le j\le4\), on **one and the same** four-coordinate array. [`Eight.attainable`](EightWitness.lean#L150) proves the four positive cases with genuine Hilbert-space families of size three, any specified index nonclassical and the other two classical.
- For any sparse completion with \(n\le2d\), [`changes_of_basis`](SwitchBases.lean#L145) exhibits two simultaneous orthonormal bases, a transversal partition, and a binary choice at each point. Both bases agree on the untouched axes. The transition matrix has exactly its diagonal and the paired off-diagonal entries as support. Each point has its own unit phase.
- For each order-eight input satisfying the explicit hypothesis `Eight.Certified A`, [`Eight.spectrum`](SwitchCriterion.lean#L144) proves the equivalence
\[
  \exists\,s\text{ completing }A\text{ with }q\text{ rays}
  \quad\Longleftrightarrow\quad
  \exists\,j,\ q=8+2j\ \land\ \texttt{HasMatching}(A,j).
\]
  [`Eight.admits_iff`](SwitchCriterion.lean) reduces a nonclassical completion to one disconnected pair of transversal classes. For an original tuple of squares, [`Nonclassical.fixed_spectrum` and `Nonclassical.fixed_nonclassical`](FixedCompanions.lean#L101) keep the prescribed companions, their bases and phases fixed. They assume their ordinary labels and the grid form an array. They do not assume there is already a completion.

There is **no claim of universal certification**. In particular, the number of admitting species, the per-input nullities, triangle counts and matching tables are unevaluated. No representative index is assigned to the explicit witness.

## Pruning in detail

For a fixed point \(z\) and collinear \(x,y\), `Possible K A z x y` requires \(z\in B(x,y)\) and a kernel vector over \(K\) nonzero in its column. [`live_iff_rank`](KernelColumns.lean) proves equivalence to deleting that column without lowering rank. `possible_rat_iff` proves equality of the rational and complex tests. `Sound A C` allows a proposed test to overestimate complex possibilities **on collinear pairs**.

[Pruning.lean](Pruning.lean) represents unordered pairs by `Sym2`. `Eligible A C E z x` requires a witness \(y\ne x\) for each line through \(x\), with \(\{z,y\}\in E\) and \(C_z(x,y)\). Failure in either orientation allows deletion. `Run` permits any finite sequence of these deletions. `core` iterates simultaneous rounds at most the initial number of pairs. `terminal_eq_core` and `run_core` prove agreement of the two procedures. Every stable subset survives the process.

The [geometric proof](KernelSupport.lean) uses the pairs of different, nonorthogonal rays as such a stable subset. A nonzero component at \(x\) must have a second component on every line through \(x\) if the two rays differ. This second component also gives a different ray. The proof allows other pairs of proportional vectors. Any support of size at least two is a clique of surviving vertices. Thus `sparse_of_run` needs only a triangle-free stage, even before stabilization. `based_of_empty` gives classicality when the core is empty and a line is given.

The modulus matters. Modulo two or five, injectivity alone certifies a zero complex kernel. A nonzero modular kernel may give inaccurate information about particular columns. For the deletion test the following stronger result is proved.

1. [`maximal_minor`](RankMinors.lean) selects independent rows and then independent columns on those rows. [`SmallMinors.live_iff`](IntegerMinors.lean) compares full and deleted ranks across coefficient fields.
2. [`det_sq_bound`](ColumnBound.lean) bounds the determinant squared by arithmetic-geometric mean on the nonnegative eigenvalues of the real Gram matrix. Each incidence column has squared norm \(d\), which can only decrease after row restriction.
3. [`Eight.minor_bound`](IncidenceMinors.lean) gives \(4^{10}\) for the twenty-column case. `Eight.prime` proves primality of \(10\,000\,019\) in Lean. `Eight.exact_ranks`, `Eight.position` and `Eight.same_core` then prove exact agreement with the complex ranks, the possible positions, and the final surviving set.

[`Eight.Certified`](SparseCertificates.lean) allows either the two-modulus shortcut on one line or the triangle-free core from the large-prime rank test. [`Nonclassical.sparse_eight`](SparseCertificates.lean) assumes a family of size **three** with two classical companions. In the incidence argument at order eight the threshold size is **four**, with five array coordinates.

## From support to basis changes

[`matching_iff_sparse`](LineBlocks.lean#L195) connects the two routes. If all line supports have size at most two, a two-term expansion is part of a complete two-by-two transition block. Two pairs from different lines sharing just one reference coordinate would force a third component. Conversely, if the used pairs on one fixed line form a matching, their actual complex spans split the space into orthogonal axes and planes. `Matching.slice_span` and `Matching.slice_card` prove that each line supplies the full span and exactly the right number of vectors in each block. This proves the shortcut on a single line.

The proof of the switch description uses a counting variant of the manuscript's graph argument.

- [PlaneRays.lean](PlaneRays.lean) shows each ray in a plane occurs at least \(d\) times. Take a perpendicular neighbor. The other point on each of the \(d\) lines through that neighbor must have the original ray. The plane has \(2n\) points. At \(n\le2d\) this gives at most four rays in the plane, including its two reference rays.
- [SupportCodes.lean](SupportCodes.lean) injects the rays with a specified support into its set of coordinates. Equal labels on a line would force equal rays. [PlanOfSparse.lean](PlanOfSparse.lean) extracts a labeling \(L\), a partner involution \(m\), and a flag \(b\) for use of both coordinates. `Encodes` asserts that two actual rays coincide exactly when both their label and flag agree. `Uses` states the precise support in the reference line.
- [TransversalCuts.lean](TransversalCuts.lean) proves that a plan is equivalent, given a line, to a transversal partition with a matching of eligible pairs. Fixed points of \(m\) are the unused labels. Each selected pair has a nontrivial cut with no collinear edge across it. Each cut visits both labels on each side. [CutGraph.lean](CutGraph.lean) proves that when \(n=2d\), each side of the cut has \(d\) points of each label, and two opposite labels are collinear exactly when their flags agree. This gives two copies of \(K_{4,4}\) at order eight.
- [SwitchVectors.lean](SwitchVectors.lean) constructs the converse explicitly. On a paired plane use the symmetric unitary with diagonal \((1+\mathrm i)/2\) and off-diagonal \((1-\mathrm i)/2\). The choice avoids orienting each pair. The condition on cuts preserves the basis on every line. [`Pairing.trim`](TransversalCuts.lean) lets any smaller number of pairs be chosen.
- [EightWitness.lean](EightWitness.lean) instantiates the construction with three-bit coordinates from **p:lower**. The four linear maps implement multiplication by \(0,1,X,1+X\) modulo \(X^3+X+1\). Their differences are injective, checked by ordinary kernel reduction on eight elements. The pairing toggles the constant bit of the first point coordinate and the flag uses the last bit of the second. Realization uses the symmetric complex unitary above.

## What remains finite

[`Eight.Evidence R`](SwitchCatalogue.lean) bundles four assumptions for a list \(R\) of length \(k\). They are legality, distinct signatures, an external species bound, and `Eight.Certified` for each entry.

| Result with evidence | Remaining data or conclusion |
|---|---|
| `Eight.Evidence.count` | The number of admitting species equals the number of indices with `HasMatching (R i) 1`. This is a cardinal equality of finite types. |
| `Eight.Evidence.spectrum` | The spectrum across families with two classical companions is the union of the representative matching spectra. |
| `Eight.Evidence.all_counts` | The upper inclusion uses universal sparsity from the evidence. The lower inclusion comes from the explicit example. No numerical matching table is required. |

The [pruning checks](PruningChecks.lean) use total kernel functions, subsets and the expanded Hilbert-space conditions. The [switch checks](SwitchChecks.lean) formulate a transversal by unique existence on every line. They define disconnection by a nonempty proper subset of the two classes with no edge leaving it. `Checks.matching_check` counts twice the number of pairs by counting moved labels. `Checks.bases_check`, `Checks.fixed_spectrum_check`, `Checks.family_spectrum_check`, `Checks.witness_check` and `Checks.attainable_check` make the analytic and combinatorial conclusions explicit.

The [build instructions and verification records](INCIDENCE.md#reproduction-and-trust) cover all three groups. No software for reading catalogue files, running elimination, or enumerating partitions is trusted by these proofs.
