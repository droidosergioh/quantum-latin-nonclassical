# Finite checks for the nonclassical family bounds

## What depends on computation

The inequality for arbitrary $n$ and its consequence at $t=n-3$ have direct proofs. The strict inequality also has a direct proof. Together with a construction it gives $M(8)=3$ without enumeration. Section 10 of the paper gives a separate proof for order seven using the supports of unitary matrices. The common proof for $7,8,9$ reduces a hypothetical larger family to one nonclassical output with a classical orthogonal array as its other coordinates. This proof uses the finite incidence tests below. The classification at $(n,d)=(8,4)$ further uses a proof about changes of basis on orthogonal planes. Here $d$ counts all classical coordinates including row and column.

All paths below start in the directory containing [verify.py](../verify.py). Use Python 3.10 or later with the standard library. The additional C++ implementation uses `g++` with GNU C++17 and 128-bit unsigned integers. The reference environment used Python 3.12.3 and GCC 13.3.0 on Linux x86-64. The main driver does not access the network. A run succeeds when the process exits with status zero and prints its final `PASS`.

| Command after `python3 -IB verify.py` | Tests | Reference output |
|---|---|---|
| `rank` | The first three rank cases | [rank.log](rank.log) |
| `examples` | Explicit examples at orders 4, 7, 8, 9 and 16 | [examples.log](examples.log) |
| `classification --cross` | Short order-eight argument and all alternate tests | [classification.log](classification.log) |
| `closure` | Relabeling checks on the two order-eight lists | [closure.log](closure.log) |
| `all --cross` | Rank, examples, full pruning on all 2,165 arrays and the C++ calculation | [full.log](full.log), [resources](full-resources.log) |

Every mode first runs [controls.py](../code/controls.py). The controls include 256 small matrix checks, modular tests, corrupted inputs and a known partition result. Adding `--cross` to any mode runs the alternative check on all four data files. Run times depend on the machine. The [resource log](full-resources.log) gives the elapsed time and peak resident memory reported by GNU time. The compiler command uses `g++ -O3 -std=c++17 -Wall -Wextra -pedantic`. See [the driver](../code/cross.py).

The controls also exercise the shortcut on a positive and a negative example, the detection of disconnection and pruning on synthetic graphs, including a deliberately introduced triangle. For the common-set routine we check the collinearity condition explicitly. For a noncollinear pair, start with the $(n-1)(n+1-d)$ points avoiding the first point. Remove the second point and $n-d$ others from each of its $d$ lines. This leaves $(n-d)^2+d-2$ common avoiders. The result equals the collinear count $(n-d)(n-d+1)$ precisely for $n=2d-2$. In particular both counts are twelve at order eight with five coordinates.

## Directly checkable certificates

The rank command performs the tests of legality and pairwise distinctness of the invariants as well as the one-line rank check. For a separate verification, run `python3 -IB code/minors.py`. This [standalone program](../code/minors.py) reads [the selected minors](../code/certificates/pivots.txt) and the compressed arrays. It recomputes every integer determinant by fraction-free elimination in the given pivot order and checks its nonzero residue modulo five. Each array uses row zero of the normalized grid. The [results](minors.log) include 1,251 deliberately damaged certificates, three for the first pair of each array. We test a duplicate row, an incorrect determinant residue and a list of distinct rows whose determinant is zero. In the last test the final row is the common line of the two points. It vanishes on the selected columns. The checker must reject this case specifically on the computed determinant.

The first three fields in each line are the order, number of coordinates and one-based record index. Each subsequent string refers to one pair of columns of row zero in lexicographic order. Its last digit is the determinant modulo five. Decode the preceding characters in order with the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghi` starting at zero. Divide each decoded number by n with remainder. The quotient selects a coordinate, in order row, column and the remaining square labels. The remainder selects its value. Use the points of the common noncollinear set in row-major order. To regenerate the witnesses, direct the standard output of `python3 -IB code/make_pivots.py` to a new file and compare it with the supplied file. The generator is independent of the integer determinant check.

Run `python3 -IB code/printed.py` to reconstruct the three pairs and their displayed third squares from the typesetting source. This test checks all projections, both connected components of each paired set of transversals, and all 15 choices consisting of the first j pairs for j from 0 to 4. Integer representatives with first nonzero coordinate one suffice for ray counts and orthogonality. See [the log](printed.log).

## Source and coverage

The external mathematical input is the species census in J. Egan and I. M. Wanless, [Enumeration of MOLS of small order](https://doi.org/10.1090/mcom/3010), *Mathematics of Computation* 85 (2016), 799–824. See also [Table 6 in the preprint](https://arxiv.org/pdf/1406.3681#page=17). The counts here are species under permutation of coordinates and relabeling within each coordinate. Both preserve the incidence conditions used in the paper. A species is called maximal in the catalogue if it admits no further classical square. This terminology concerns classical extendibility.

The [Monash catalogue](https://users.monash.edu.au/~iwanless/data/MOLS/) of Egan and Wanless supplies the raw numerical representatives. The table links the exact source files. The [checksums](../code/sources.sha256) identify the source bytes used in the reconstruction. Only normalized numerical certificates are included here.

| $(n,d)$ | Maximal | Nonmaximal | Total | Certificate |
|---|---:|---:|---:|---|
| $(7,4)$ | [5](https://users.monash.edu.au/~iwanless/data/MOLS/maxMOLS7.2.txt) | [2](https://users.monash.edu.au/~iwanless/data/MOLS/nmaxMOLS7.2.txt) | 7 | [7-4.txt](../code/certificates/7-4.txt) |
| $(8,5)$ | [38](https://users.monash.edu.au/~iwanless/data/MOLS/maxMOLS8.3.txt) | [1](https://users.monash.edu.au/~iwanless/data/MOLS/nmaxMOLS8.3.txt) | 39 | [8-5.txt](../code/certificates/8-5.txt) |
| $(9,5)$ | [232](https://users.monash.edu.au/~iwanless/data/MOLS/maxMOLS9.3.txt) | [139](https://users.monash.edu.au/~iwanless/data/MOLS/nmaxMOLS9.3.txt) | 371 | [9-5.txt](../code/certificates/9-5.txt) |
| $(8,4)$ | [2,127](https://users.monash.edu.au/~iwanless/data/MOLS/maxMOLS8.2.txt) | [38](https://users.monash.edu.au/~iwanless/data/MOLS/nmaxMOLS8.2.txt) | 2,165 | [8-4.txt](../code/certificates/8-4.txt) |

To compare against the catalogue, run one of these optional commands. Only the first uses the network. For the second, place the eight files under their original names in a local directory.

```sh
python3 -IB code/rebuild.py --download
python3 -IB code/rebuild.py --local /path/to/catalogue
```

[rebuild.py](../code/rebuild.py) checks source digests, verifies header and row lengths, normalizes labels and compares the result byte for byte with the supplied certificates. Use `--output new-directory` to create separate reconstructed files instead. The expected digests of the normalized records are in [sources.log](sources.log).

For each parameter, the maximal file precedes the nonmaximal file. In each input the chosen first row is the original first row except for the one-based indices 5, 38, 57, 78 and 79 of `maxMOLS9.3.txt`, where it is row six. Give the letters of each square the labels of their columns in this chosen row. Sort all rows together by the new first column of the first square. Each certificate line contains the $d-2$ words formed by reading the middle $n-2$ rows of each square in row order. The first row is $0,1,\ldots,n-1$ and the final row is forced by the missing letter in each column. The choice of reference row has no bearing on the proof beyond the fact that its pairs pass the stated test.

[arrays.py](../code/arrays.py) reconstructs the arrays and checks every two-coordinate projection. To establish inequivalence, consider every pair $x,y$ on a common line. Let $B(x,y)$ be the set of points collinear with neither. Sort the counts of intersections of this set with all lines. Sort these lists over pairs in a line, then over lines in a parallel class, then over classes. All lengths are fixed at each stage. The resulting objects are compared in full. Different signatures imply inequivalence. Since the computed signatures are all distinct for each parameter and the totals match the published census, all species are present. This step relies on the published totals. The original enumeration of the totals is outside this package.

## Incidence ranks

The matrix $A(x,y)$ has rows for all lines and columns for $B(x,y)$, with entries zero or one for incidence. Each column has $d$ ones. [rank.py](../code/rank.py) tests all unordered pairs on the first row. A full column rank modulo five gives a minor nonzero over the integers and therefore full column rank over the complex numbers.

| $(n,d)$ | Matrices | Columns | Result |
|---|---:|---:|---|
| $(7,4)$ | 147 | 12 | All full rank |
| $(8,5)$ | 1,092 | 12 | All full rank |
| $(9,5)$ | 13,356 | 20 | All full rank |

There are $14,595$ tests. The incidence lemma implies that each vector of a completion has at most one nonzero entry in the chosen row basis. The basis property then makes the completion classical.

## Four coordinates at order eight

[switches.py](../code/switches.py) first tries to find a line on which the pairs left after testing ranks modulo two and five form a matching. This suffices for 2,145 inputs. In `all` mode the program also performs the following calculation on all 2,165 inputs.

1. Enumerate all $2165\cdot32\cdot28=1,939,840$ collinear pairs. Full binary rank is conclusive. Otherwise eliminate exactly over the rationals using integer rows divided by their content. Recover all points where some kernel vector has a nonzero coordinate.
2. Keep pairs of points potentially carrying distinct nonorthogonal rays. Delete a pair in either orientation if some line through the second point has no remaining compatible partner, as specified in the paper. Iterate to stability. Check the surviving graphs for triangles. None occur.
3. Independently enumerate all transversals, then all unordered partitions into transversals, branching at the first uncovered point. For each partition compute the maximum matching size in the graph on classes whose union has a disconnected collinearity graph.

The nullity frequencies for 0 through 4 are $1,844,243$, $91,001$, $4,492$, 99 and 5. There are 2,155 empty stable edge sets. The other sizes 64, 128, 448, 576 and 1,120 occur 3, 4, 1, 1 and 1 times. The numbers of partitions with the indicated maximum matching size are as follows.

| Input in `nmaxMOLS8.2.txt`, counted from one | Size 0 | Size 3 | Size 4 | Total |
|---|---:|---:|---:|---:|
| 16 | 0 | 0 | 16 | 16 |
| 18 | 60 | 0 | 764 | 824 |
| 36 | 0 | 8 | 100 | 108 |
| All other inputs | 69 | 0 | 0 | 69 |
| Total | 129 | 8 | 880 | 1,017 |

Both implementations check the maximal and extendible columns by
partitioning the array into transversals. In the full mode Python also checks
each nonempty final edge set against its partition profile. Five such sets
have no partitions. Indices 8 and 15 in the nonmaximal file each have just
one, with no switch. The remaining three are the exceptional cases in the
table. The counts are for partitions with unlabelled classes.

There are no maximum matchings of size 1 or 2 in this table. One or two disjoint switches can still be selected within a larger matching. [examples.py](../code/examples.py) constructs finite-field examples, including the eight-point case corresponding to input 18.

### From external checks to the order-eight statements

For a valid representative R, `Eight.Certified R` means either a one-line shortcut or the full pruning condition in [SparseCertificates.lean](../formal/Nonclassical/SparseCertificates.lean). The [short run](classification.log) uses the shortcut on 2,145 records and prunes the remaining 20. The [full run](full.log) performs the pruning for all 2,165 records and checks the result with a second implementation. The full log reports zero triangles. The support implication also has a [Lean check](../formal/Nonclassical/PruningChecks.lean). Its application to the actual lists uses the external outputs.

The predicate `Eight.Pruned` in [SparseCertificates.lean](../formal/Nonclassical/SparseCertificates.lean) uses `ZMod 10000019`. The full C++ run establishes this test for all 2,165 representatives. The determinant bound below links the prime-field test to rational elimination and justifies the binary shortcut for full column rank. The statements `representative_bases_check` and `representative_check` use the certificate on one representative to recover the basis description and attainable ray counts throughout its species.

The [partition table](../code/certificates/partitions.txt) has one entry for each of the 38 records with a partition. Of these, 35 have only classical completions. The three exceptional records each have a matching of size four. This is the `MatchingTest R 4` input to `species_spectrum_check` in [SwitchChecks.lean](../formal/Nonclassical/SwitchChecks.lean). This theorem also applies to every relabeling of each such array. The remaining 2,127 have no partition and thus no completion. To infer a statement about all species we also use the published census bound.

The timings in the archived logs are about 75 minutes for `all --cross` and 32 minutes for `closure`. The workload and available processor time can change elapsed times substantially.

## Cross-checks by relabeling

[closure.py](../code/closure.py) locates a candidate by its invariant. It then finds actual coordinate and letter permutations by extending a partial assignment. Whenever the images of two nonparallel lines are prescribed, the image of their intersection is forced. The final check maps all 64 words and compares the resulting set to the target. No step assumes that equality of signatures is sufficient for equivalence. The same procedure identifies the finite-field example at nonmaximal index 18 directly. Its four letter permutations are in [examples.log](examples.log).

The 1,017 partitions extend the four-coordinate records to representatives of all 39 five-coordinate species. Deleting each of five coordinates of each of those 39 representatives yields precisely the 38 extendible four-coordinate species. Thus the bound of 39 species at five coordinates and the deletion check suffice to exhaust the classically extendible inputs. A classical extension of any smaller array can be transported to one of the larger representatives and the newly added coordinate deleted there. Ruling out a nonclassical completion on any other input still needs the four-coordinate census bound.

For each pair of letters of one coordinate, join the two classes by agreement in any other coordinate. Swap the letters in one connected component. Each other line contains either both affected cells or neither, so the resulting array is legal. The graph is regular of degree three or four. Each component has at least that many vertices of each class, hence there are at most two components. Exchanging the other component just renames the letters. The program checks every disconnected case. This gives another consistency test. The swaps do not establish completeness.

The [printed switches](../code/printed.py) are also stored in [witnesses.txt](../code/certificates/witnesses.txt) and compared with the TeX source before any reconstruction.

## Alternative computation

[cross.py](../code/cross.py) reconstructs the last row by column sums. It compiles [rank_all.cpp](../code/rank_all.cpp) into a temporary directory. This implementation computes another invariant from intersection counts within one parallel class, grouped by points and lines. It verifies all collinear pairs, tests the stable edge sets and counts the partitions by a separate column-based enumeration. The C++ process reports the per-record outputs. The Python driver compares them to the reported edge sets, matching counts and extension status. Both programs check all 38 extendible records against [partitions.txt](../code/certificates/partitions.txt). Its first column is the one-based index in the nonmaximal file, followed by five counts for matching numbers zero through four. The C++ program accepts one combined file per parameter choice so that distinctness is checked across both source lists. The Python driver uses the normalized records and checks that the program rejects three damaged files and a call with two input files. The C++ triangle counter is tested on selected vertices of a four-clique before and after deleting an edge, using labels on both sides of the 64-bit boundary. The standalone minor checker tests the two-coordinate projections and ranks. The signature checks are separate.

The second rank computation uses binary full rank as a shortcut, followed when necessary by elimination modulo $10,000,019$. The program checks primality by trial division. There are at most 20 columns, each of norm at most $\sqrt{5}$. Hadamard's inequality bounds the absolute value of every square minor by $5^{10}=9,765,625$, strictly less than the prime, even after deleting columns. Hence all the necessary ranks and kernel support tests are exact.

Both implementations share the numerical inputs, the published census and the mathematical reduction. Agreement tests the implementation of those arguments. A common error in an external theorem or the reduction would require a separate mathematical review.
