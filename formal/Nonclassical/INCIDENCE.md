# Incidence tests for the last square

This extension of the Lean 4.37.0 angle project proves **l:inc**, the counts leading to **eq:sizeB**, the change of coefficient field, and the reduction in **sec:rank**. It also checks the abstract pruning and switching arguments of **sec:sw** in [a separate group of modules](PRUNING.md).

**The upper bounds via incidence remain conditional.** The proof supplies no catalogue, species count, or evaluated list of successful tests. It takes the finite data as hypotheses and proves the precise implication to the Hilbert-space conclusion.

## Using the result

Import `Nonclassical.CatalogueReduction` for the complete incidence argument, or `Nonclassical.RankReduction` for the direct version without a list of representatives. Most array definitions live in `Nonclassical.Incidence`. Family theorems live in `Nonclassical`. The separate check declarations live in `Nonclassical.Checks`.

```lean
import Nonclassical.CatalogueReduction
open Nonclassical Nonclassical.Incidence

example {v : Family 4 9} (h : IsFamily v) (finite : RankTest 5 5 9) :
    HasClassicalLabels v := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact rank_reduction (by decide) h finite
```

[`rank_reduction`](RankReduction.lean#L54) takes any one of the following parameter pairs, a genuine family, and the indicated finite hypothesis. Any prime modulus works in its statement.

| Order \(n\) | Threshold \(t\) | Array coordinates \(d=t+1\) | Mod-five hypothesis | Matrix dimensions |
|---|---|---|---|---|
| 7 | 3 | 4 | `RankTest 5 4 7` | \(28\times12\) |
| 8 | 4 | 5 | `RankTest 5 5 8` | \(40\times12\) |
| 9 | 4 | 5 | `RankTest 5 5 9` | \(45\times20\) |

[`rank_reduction_ge`](RankReduction.lean#L94) distinguishes the threshold \(t\) from the actual size \(u\ge t\). It selects a subfamily retaining any designated output. `rank_reduction_set` uses a set of pairwise orthogonal squares. `small_of_three_tests` packages the three hypotheses in one statement. The conclusion `HasClassicalLabels` gives a single orthonormal basis per output, a Latin labeling, and unit cell phases. The labels of any two outputs give a bijection. The formulation with explicit unitaries is [`Checks.rank_reduction_check`](IncidenceChecks.lean#L151).

## What the finite condition says

For every table \(A\) of \(d\) coordinates on \(n^2\) points, if every pair of distinct coordinates is bijective, **there exists one line** such that every unordered pair of distinct points on it passes the rank test. The line can depend on the input. All pairs on this line share the same choice of line. For each pair, the matrix still has **all** \(dn\) lines as rows. Passing in either orientation suffices.

| Manuscript | Lean |
|---|---|
| Points, coordinates and lines | `Cell n = Fin n × Fin n`, `Table d n = Fin d → Cell n → Fin n`, `Line d n = Fin d × Fin n` |
| A line fixing coordinate \(j\) to \(a\) | `line A (j,a)` as a finite set and `Fiber A (j,a)` as a type |
| Orthogonal array | `IsOA A` |
| Completion | `Completion A s` requires unit vectors and an orthonormal basis on every fiber |
| \(D(x)\), \(B(x,y)\) | `far A x`, `B A x y` |
| Integer matrix, matrix over \(K\) | `incidence A x y`, `over K A x y` |
| A zero kernel | `FullRank K A x y` means injectivity of matrix-vector multiplication |
| One specified line, some line, all inputs | `OnLine`, `Pass p A`, `RankTest p d n` |

[`Checks.rank_test_check`](IncidenceChecks.lean#L123) proves equivalence to a second formulation. This uses all **ordered** distinct pairs on the chosen line. A function over the residue field on the entire point set, supported where every coordinate avoids both labels and summing to zero on every line, must vanish. `rankTestDecidable` provides a logical decision procedure for the finite predicate for nonzero modulus. Exhaustive evaluation is unnecessary for the implication.

## Why this follows from the actual family

1. [`others_classical`](Reduction.lean#L91) from **p:reduce** applies to any hypothesized nonclassical output \(i\). [`LabelsOutside.array`](RankReduction.lean) indexes the competing coordinates by `Fin (t+1)`. The grid rows, columns, and the \(t-1\) other outputs all participate. The placeholder symbol of \(i\) is excluded. Pairwise orthogonality has its original mathlib tensor-product meaning.
2. [`l_inc`](Incidence.lean#L117) proves both support and the complex kernel equation for \(F(z)=\langle s_x,s_z\rangle\langle s_z,s_y\rangle\). A nonzero product excludes equality to either endpoint and excludes shared coordinates with either endpoint. Matrix multiplication equals the sum over a line by zero extension. Parseval gives \(\langle s_x,s_y\rangle=0\) on every line.
3. [`l_inc_based`](OneLine.lean#L53) excludes two nonzero components in a single reference basis. The sum of squared moduli is one, so each unit vector lies on a reference ray. [`Completion.realize`](LineSupport.lean) gives one symbol per point with bijective labels on every fiber and arbitrary unit phases. `based_iff_classical` converts this back on a square.
4. [`rank_obstruction`](RankReduction.lean#L65) makes the contrapositive explicit. A counterexample yields one array and a completion where **every** line has a distinct failing pair. [`completion_iff_family`](CompletionGrid.lean#L127) also checks the converse construction for any order and positive family size. The optional [`update_iff_completion`](FixedCompanions.lean#L84) fixes all other Hilbert-space entries throughout.

[`IsOA.far_card` and `IsOA.sizeB`](IncidenceSize.lean) need \(d\ge2\). The first gives \((n-1)(n+1-d)\). For collinear distinct endpoints the second gives \((n-d)(n-d+1)\). These use finite disjoint unions of the lines through a point, restricted to sets omitting that point. All subtractions are in the natural numbers.

## Integer certificates and coverage

The proof never reduces a complex vector modulo a prime. [`complex_injective_of_mod`](ModularLift.lean#L68) lifts a modular left inverse entry by entry to an integer matrix \(T\). The determinant of \(TM\) is one modulo \(p\). Hence \(TM\) is injective over \(\mathbb C\), and so is \(M\). [`complex_via_minor`](RankMinors.lean#L126) independently follows the paper's pivot argument. [`fullRank_iff_pivots`](CatalogueReduction.lean#L28) uses a list of distinct rows whose integer determinant is indivisible by \(p\). `fullRank_iff_left_inverse` gives the alternative certificate \(LM=I\) in the residue field. Both cover rectangular matrices, including matrices with no columns.

[`catalogue_reduction`](CatalogueReduction.lean#L58) accepts a list \(R\) indexed by `Fin k`, a specified line, and four hypotheses.

- Every representative passes all two-coordinate projection tests.
- The [nested records](SpeciesRecords.lean) distinguish the \(k\) representatives. Nested multisets implement equality of sorted lists, including multiplicities. Only unordered distinct pairs are used.
- An external upper bound `Nat.card (Species d n) ≤ k` holds. [`Species`](Species.lean) is the quotient of all legal inputs by arbitrary point reorderings, coordinate permutations, and independent label permutations. The upper bound and the injection into this finite quotient imply coverage.
- Every representative passes the modular tests on the specified line. With normalized inputs this can be `(0,0)`. The more general `Covers.rankTest` allows differing lines.

[`Relabel.pass`](ArrayTransport.lean) transports the test by actual row and column equivalences. `Relabel.pull` transports the orthonormal bases. The invariant is needed only to prove inequivalence within the proposed list. No converse to invariance is assumed. The precise split between maximal and extendible inputs never enters.

## Reproduction and trust

The extension contains three cumulative groups. The incidence argument can be used on its own. The separate check files import the proofs and restate key statements using direct sums, ordinary sets and the [expanded Hilbert-space conditions](Checks.lean). These checks use the proved results under separately stated hypotheses and conclusions.

| Modules in build order | Proof entry points | Independent declarations |
|---|---|---|
| 13 incidence modules | `CatalogueReduction` | [IncidenceChecks](IncidenceChecks.lean) |
| 10 pruning modules | `SparseCertificates` | [PruningChecks](PruningChecks.lean) |
| 14 structural and test modules | `FixedCompanions`, `EightWitness` | [SwitchChecks](SwitchChecks.lean), [IncidenceControls](IncidenceControls.lean) |

These 37 modules are included in the [clean build](../../verification/build.log), [axiom report](../../verification/axioms.log) and [kernel replay](../../verification/replay.log). The four check files contain 37 separate statements and 200 distinct axiom queries. Of those, 197 report `propext`, `Classical.choice` and `Quot.sound`, two report `propext` and `Quot.sound`, and one uses no axioms. The proofs use no custom axioms, placeholders or native decision procedures.

[IncidenceControls.lean](IncidenceControls.lean) also checks two boundaries. For \(d=n\ge2\) the columns are empty and the test succeeds. On the explicit four-coordinate order-eight array, every line has a pair failing the test in both orientations for every prime. The pair is chosen before the prime. Its large-prime pruning core is nonempty. This explains the different test for \((n,d)=(8,4)\).

Run `python3 -IB check.py` in the `formal` directory as described in the [verification guide](../README.md). The [computational record](../../verification/COMPUTATIONS.md) explains how the catalogue and finite rank data are tested separately.