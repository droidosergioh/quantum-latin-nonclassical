# Bounds for nonclassical families of orthogonal quantum Latin squares

**Version 1.0, 21 December 2026.** Author: Sergio Hernandez Lopez (Accon Smart, Spain), ORCID [0009-0005-5391-1259](https://orcid.org/0009-0005-5391-1259). [Read the paper](paper/rigidity.pdf) · [LaTeX source](paper/rigidity.tex) · [Lean proof](formal/README.md) · [Computation and data guide](verification/COMPUTATIONS.md)

A quantum Latin square of order $n$ assigns unit vectors in $\mathbb C^n$ to cells of a grid, with an orthonormal basis on every row and column. Two squares are orthogonal when their cellwise tensor products form an orthonormal basis. A square is nonclassical if it contains more than $n$ distinct rays. Define $M(n)$ by maximizing family size subject to **at least one** member being nonclassical, with value zero if none exists. The other members may be classical or nonclassical.

## Findings and scope

- If the family has $t$ members, then $t+2<n$ and
  $$t^2<(n-t)(n-t-2)^2.$$
  This answers [Ball and Simoens, Problem 16](https://arxiv.org/pdf/2607.12933v2#page=7). For $n\ge5$, a family of $n-3$ must be classical. The $n=3$ family is empty. The exception at four is real. The proof uses no enumeration. The [general result](formal/Nonclassical.lean) and [strict bound](formal/Nonclassical/Strict.lean) are certified in Lean.
- [Section 5](formal/Nonclassical/REDUCTION.md) strengthens the deficit if two or more outputs are nonclassical to $2t^2\le(b+1)(b-2)^2$ with $b=n-t$. Section 9 gives a rounded bound and rules out equality in the general inequality. This argument uses no enumeration. Its key steps are a binary rank contradiction at order eight and a spectral obstruction at larger orders. Lean checks both the rounded and strict inequalities in Section 9.
- For $c=1$ or $2$, at least $c$ nonclassical outputs imply the [uniform bound](formal/Nonclassical/TwoAsymptotic.lean#L165) $t<n-c^{1/3}n^{2/3}+\tfrac23c^{2/3}n^{1/3}-1$. The [numerical test](code/boundary.py) verifies the inequality on [20,030 scalar extrema](verification/boundary.log) with integer cube-root enclosures. Violations of stronger trial constants concern the scalar hypotheses alone.
- Without a census, $M(7)=2$, $M(8)=3$ and $3\le M(9)\le4$. Under the published upper bound of 371 species of five-coordinate arrays, $M(9)=3$. The analytic arguments in Sections 9 and 10 together with the constructions already settle orders seven and eight. In particular every family of $n-4$ squares is classical for $n\ge7$, without enumeration. A common proof of all three upper bounds uses a mathematical reduction, the species counts of [Egan and Wanless](https://doi.org/10.1090/mcom/3010) and exact incidence calculations. The package checks all supplied representatives and their inequivalence. It takes the published number of species as input.
- Assuming the published count of 2,165 species of four-coordinate arrays at eight, exactly three species of pairs of orthogonal classical squares admit a nonclassical completion. Such completions have 10, 12, 14 or 16 rays. The paper describes all the allowed changes of basis. The counts are for the discrete choices specified in the paper. There is also continuous freedom of basis.
- The constructions give $M(q)\ge(q-3)/2$ for odd prime powers $q\ge5$ and $M(q)\ge q/2-1$ for powers of two $q\ge4$.

The formal proof also covers the plane and [multiplicity estimates](formal/MULTIPLICITY.md), the two-output inequality and its asymptotic consequence, and the reduction to at most one nonclassical output for the three small-order tests. The [incidence proof](formal/Nonclassical/INCIDENCE.md) and [switching proof](formal/Nonclassical/PRUNING.md) give the implications of the finite tests. The [strictness argument](formal/Nonclassical/STRICT.md) and [two proofs for order seven](formal/Nonclassical/SEVEN.md) are verified as well. In particular Lean proves that an order-seven family with a nonclassical output has at most two members, and proves [the exact maximum at eight](formal/Nonclassical/EightMaximum.lean) without using any census. The [new construction modules](formal/Nonclassical/LowerBounds.lean) prove the prime-power bounds, including the ray counts, and the exact maximum at seven. They prove the exact maximum at nine given the species bound and finite test data. The catalogue counts and the numerical results of the rank and partition tests remain external. Section 2 of the paper reports the role of AI. This work has not undergone independent human peer review.

## Reproduce the calculations

Use a fresh extraction. From this directory run

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py rank
python3 -IB code/printed.py
python3 -IB code/boundary.py
python3 -IB verify.py classification --cross
python3 -IB verify.py all --cross
python3 -IB verify.py closure
```

Python 3.10 or later suffices for the primary checks, without extra packages. The optional `--cross` uses GNU C++17 and checks all four data files. The `all` mode includes the existence examples and runs the full triangle test even on inputs admitting the short matching proof. See the [full run](verification/full.log) for all 2,165 pruning results in aggregate and the [resource log](verification/full-resources.log) for the time and memory used. The verification is offline. The separate optional [reconstruction procedure](verification/COMPUTATIONS.md) can download the eight source files and compare their normalized forms byte for byte with the supplied inputs.

The [selected minors](code/certificates/pivots.txt) can be checked directly with `python3 -IB code/minors.py`. The [standalone checker](code/minors.py) computes every indicated determinant over the integers. The [display checker](code/printed.py) reads the three explicit order-eight pairs and three chosen classical completions from the manuscript. It constructs all five cardinalities for each input and checks their line products. See [the integer checks](verification/minors.log) and [the examples](verification/printed.log).

The [catalogue cross-check](code/closure.py) verifies the two order-eight lists against extensions, deletions and local changes by finding actual relabelings. See the [run log](verification/closure.log). Each of the 1,017 partitions on the four-coordinate list leads to a five-coordinate record. Deleting each coordinate of each five-coordinate record leads back to precisely the 38 extendible inputs. Completeness still uses the published bound on the number of species.

## Verify the general theorem

Use Git and [elan](https://github.com/leanprover/elan) or a local Lean 4.37.0 toolchain. Keep the pinned [dependency versions](formal/lake-manifest.json). The first preparation can require network access and several gigabytes of storage.

```sh
cd formal
lake exe cache get
python3 -IB check.py
```

[check.py](formal/check.py) builds the library, checks the dependency revisions, verifies the statements and their reported axioms, and invokes kernel replay. The general inequalities do not require the classical census. The [Lean guide](formal/README.md) explains the definitions, statement names and logs.

## Build the paper

The source includes the vector figure and bibliography. With pdfLaTeX, Latin Modern and TikZ installed, run the following in the root of a fresh extraction.

```sh
mkdir typeset
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=typeset paper/rigidity.tex || exit 1
done
```

The manuscript was built with TeX Live 2023. Other versions may give different page breaks. [Provenance and attribution](verification/COMPUTATIONS.md) cover the normalized numerical inputs. This supplement carries no blanket licence grant over third-party materials.

## Licence

Code: [MIT](LICENSE). Manuscript: [CC BY 4.0](LICENSE-PAPER). Third-party data keep their own terms; see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md). [How to cite](CITATION.cff).
