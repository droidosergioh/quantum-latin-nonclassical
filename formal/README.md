# Quantitative bound for orthogonal quantum Latin squares

The project uses Lean 4.37.0 and mathlib v4.37.0. Import `Nonclassical` for the main inequality and the answer to Problem 16. The later results have additional imports listed below. All theorem names below are in the `Nonclassical` namespace.

## Statements

- [`upper`](Nonclassical.lean#L86) assumes \(t>0\), a family of \(t\) pairwise orthogonal squares, and **at least one** output with two rows having different ray sets. It proves \(t+2<n\) and \(t^2\le(n-t)(n-t-2)^2\) in natural numbers. The proof establishes strict positivity before converting the subtractions to real numbers.
- [`angle`](Nonclassical/Angle.lean#L169) applies to **any** output \(i\) and cells \(x,y\) in it representing distinct, nonorthogonal rays. It proves \(0<|\langle v_i(x),v_i(y)\rangle|\le(n-t-2)/t\) in the reals. Selecting \(i\in\mathrm{Fin}\ t\) already implies \(t>0\).
- `upper_set` and `angle_set` take a literal set of squares with natural cardinality \(t>0\). `gap_bound` makes the asymptotic estimate explicit as \(n-t\ge n^{2/3}-n^{1/3}\).

## Ball and Simoens, Problem 16

[`problem16`](Nonclassical.lean#L200) proves that for \(n\ge5\) every output of an \(n-3\) family is classical. A nonclassical output would give \(4\le(n-3)^2\le3\). `problem16_three` handles the empty family at \(n=3\). `problem16_set` covers both cases for sets, using extended cardinality so size zero forces emptiness. These statements exclude \(n=4\).

[`classical_iff_rows`](Nonclassical/Classical.lean#L84) and `classical_iff_unitary` identify equal row ray sets with a single unitary per square sending every entry to a coordinate vector times a unit phase. `problem16_labels` gives simultaneous mutually orthogonal Latin labels. [`Checks.problem16_check`](Nonclassical/Checks.lean#L62) spells this out using only mathlib types in the conclusion.

## Constructions and exact maxima

[LowerBounds.lean](Nonclassical/LowerBounds.lean) proves `p_lower` and `prime_power_lower` with the hypothesis `IsPrimePow n` for every integer $n\ge4$. Each construction has $\lfloor n/2\rfloor-1$ outputs. One output realizes the stated number of rays and all others have classical labels.

- [EvenField.lean](Nonclassical/EvenField.lean) takes the kernel of an additive character that is nontrivial at one. Translation by one supplies the matching and the two possible character values give a switch. Every count $n+2j$ for $1\le j\le n/2$ occurs.
- [OddSlopes.lean](Nonclassical/OddSlopes.lean) and [OddField.lean](Nonclassical/OddField.lean) split the frequencies into the nonzero squares and their complement. A difference of squares identity verifies all $n^2$ rays are distinct.
- `seven_maximum` proves $M(7)=2$ and `eight_maximum` proves $M(8)=3$. Both statements are independent of a census. The lower bound `nine_lower` is unconditional. The theorem `nine_maximum_of_catalogue` takes four explicit hypotheses for the upper bound. These are the published upper bound of 371 species, the tests of every pair of coordinates, distinct signatures and modular full rank for every unordered pair on the selected row. The rank hypothesis uses ordered pairs with unequal entries. Reversing them leaves the same incidence test.
- [LowerChecks.lean](Nonclassical/LowerChecks.lean) states the prime-power lower bound, order-seven maximum and order-nine maximum under the stated catalogue hypotheses using actual sets of squares and complex ray counts. It also checks the count formulas with indexed families.

## Notation

| Paper | Lean |
|---|---|
| Cells \(\Omega\), vectors in \(\mathbb C^n\) | `Cell n`, `Space n` |
| \(v_i(x)\) | `v i x` for `v : Family t n` |
| Line bases and cellwise tensor basis | `IsSquare`, `IsOrthogonal`, bundled by `IsFamily` |
| Complex line through \(u\), row ray set | `ray u`, `rowRays s r` |
| \(w^i_u(z),p_i(x,z),a_x(z)\) | `weight (v i) u z`, `mass (v i) x z`, `otherMass v i x z` |
| Nonzero positions in row \(r\) | `support (v i) x r` |

[`nonclassical_iff_two`](Nonclassical/Family.lean#L267) proves equivalence with a cell having two nonzero projections in another row. `upper_of_two_projections` accepts this witness. Repeated rays are allowed in every output.

The angle proof sums over all cells. Off the endpoints, twice the product of the overlaps is bounded by the two remaining masses using \(2ab\le a^2+b^2\). At each endpoint the correction is \(2c-1+tc^2\), where \(c\) is the overlap. This gives the paper's factor \((1-c)(n-t-2-tc)\). The plane and multiplicity results have [separate statements and a guide](MULTIPLICITY.md).

## Reduction and two nonclassical outputs

Import `Nonclassical.Reduction` to use `p_reduce` at orders seven, eight and nine. In each of the three parameter sets there can be at most one nonclassical output. Import `Nonclassical.TwoAsymptotic` for `p_two` and `p_two_asymptotic`. These use any two distinct nonclassical outputs, allowing more. The [reduction guide](Nonclassical/REDUCTION.md) describes the correspondence with the paper, the matrix lemmas and the differences between the formal and written arguments.

## Incidence, pruning and order eight

[Incidence and rank](Nonclassical/INCIDENCE.md) proves the passage from collinear pairs to kernel conditions and the change of coefficient field. It derives the consequences of representative coverage and successful rank tests. [Pruning and switching](Nonclassical/PRUNING.md) proves the abstract classification criterion, its converse and an explicit example realizing 8, 10, 12, 14 and 16 rays in the last square at order eight. The proofs of the census-dependent conclusions require the stated finite hypotheses. Neither the published species counts nor the numerical results of the enumeration have been certified in Lean.

## Rounding, order seven and the exact maximum at eight

[Strictness and rounding](Nonclassical/STRICT.md) proves the sharpened bound in Section 9, including the case of equality at order eight. The proof uses the orthogonality conditions alone. [Order seven](Nonclassical/SEVEN.md) gives two direct proofs that three outputs must all be classical. Together these results establish the corollary for $n-4$ outputs at every $n\ge7$. See [StrictSets](Nonclassical/StrictSets.lean) for the corresponding statements about sets of squares.

[EightMaximum](Nonclassical/EightMaximum.lean) combines the strict bound and a specific witness to prove that the attainable sizes of families containing a nonclassical square at order eight are exactly 1, 2 and 3. The [independent statement check](Nonclassical/EightMaximumChecks.lean) uses sets of functions, tensor-product bases and the number of rays. The argument does not require the census.

### What the spectrum says about a single pair

The [switch statements](Nonclassical/SwitchChecks.lean) distinguish the count over a list from the spectrum of one species. The [array transport](Nonclassical/ArrayTransport.lean) is a permutation of the points, a coordinate permutation and a permutation of the letters in each coordinate.

* `Nonclassical.Checks.bases_check` assumes a valid input, a completion and the two-coefficient bound on every line of that array. `Nonclassical.Checks.representative_bases_check` deduces the same description of the bases for any relabeling using only the support certificate for the original valid array. It pulls a completion back to that representative, proves sparsity there and transports the cardinalities of all line supports. No census bound is involved.
* `Nonclassical.Checks.representative_check` starts with a valid representative R, its support test `Eight.Certified R` and a relabeling to A. The number of rays of a completion of A can be q exactly when q equals 8 + 2j for an eligible matching of size at least j on R.
* `Nonclassical.Checks.species_spectrum_check` assumes in addition a matching of size four on R. For any two prescribed companions realizing the relabeled array, the possible cardinalities of the remaining square are exactly 8, 10, 12, 14 and 16. The proof transports the completed vectors and counts one-dimensional subspaces. No certificate needs to be recomputed after relabeling.
* `Nonclassical.Checks.more_than_eight_check` writes the admitting condition using actual completions and the set of one-dimensional spans. Given legal, distinguishable records and their support tests, `Nonclassical.Checks.record_map_check` sends records with a positive matching to their species. The map is injective without a coverage assumption. Surjectivity follows under the census bound. Evaluating the matchings is a separate numerical check.
* `Nonclassical.Checks.count_check` and `Nonclassical.Checks.family_spectrum_check` use a bound on the number of species and a list of legal and distinguishable representatives passing their support tests. They count the admitting species and determine the union of spectra respectively.

The [computation notes](../verification/COMPUTATIONS.md) identify the external checks on these inputs. The classification depends on the published bound and the finite checks. The unconditional maximum of three squares at order eight does not use this classification.

## Verification

[Checks.lean](Nonclassical/Checks.lean) independently restates the basis conditions via orthonormality and full complex span, with an explicit Hilbert tensor type. The [library build](../verification/build.log) and [axiom checks](../verification/axioms.log) used cached dependencies, with at most the standard three axioms reported. [Kernel replay](../verification/replay.log) covered all 123 local modules. The 738 audited declarations include the general angle and family results, the plane and multiplicity results, the two-output bound, the reduction, the incidence and switching arguments, strictness, the order-seven and order-eight theorems and separate statement checks.

With the pinned dependencies available, run

```sh
python3 -IB check.py
```

The [checker](check.py) lists the exact commands. It builds the main theorem and extension modules, compiles the separate statement checks with implicit parameters disabled and warnings treated as errors, checks the named declarations, reads the dependency revisions and replays all local modules in Lean's kernel.
