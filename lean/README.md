# Reproduce the Ising proofs in Lean

The main result in Section 7 is a statement about the actual sum over spins on a square lattice. For each fixed complex field other than 0, 1 and −1, at every positive matrix size, the construction gives exactly the permanent. The proof source uses Lean 4.36.0 and the matching mathlib release. The toolchain and the Git revisions of its library dependencies are pinned here.

## Run the proofs

Install Git and [elan, the Lean toolchain manager](https://lean-lang.org/install/). In a terminal, run the following commands. The first run needs network access to download Lean and its libraries.

```sh
git clone --branch v4.0.2 --depth 1 https://github.com/richardcharlesclarke/single-row-ising-permanent.git
cd single-row-ising-permanent/lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Frontier/*.lean | sort -u)
lake build
lake env leanchecker Frontier.IsingFieldReplacement
```

The cache command downloads prebuilt mathlib dependencies. The build checks the local proofs, and the last command replays the all-field module with Lean's kernel. Successful commands exit with status zero. The source-comparison proofs read two Python files from the repository's adjacent `ising-second-row/verification` directory. Keep that directory with the Lean project.

## Find the statement you want to check

| Question | Lean source and declarations |
| --- | --- |
| Does the explicit field-2 rectangle have the stated coefficient for every matrix? | [Free rectangle](Frontier/IsingWholeRectangle.lean), `spinRectanglePermanent` and `scaleNonzero` |
| What does padding do to the free spin sum? | [Square padding](Frontier/IsingSquarePadding.lean), `squareFactor` and `squarePermanent` |
| What about other complex fields? | [Field replacement](Frontier/IsingFieldReplacement.lean), `existsCorrection`, `rectangle` and `squarePermanent` |
| Why can the printed gate need two bonds? | [Field replacement](Frontier/IsingFieldReplacement.lean), `appendixRatioFault` and `appendixHadamard` |
| Which parts of the field-2 compiler were checked? | [Source translation](Frontier/IsingExtractorCorrect.lean), [local gate agreement](Frontier/IsingLocalAgreement.lean) and [restricted SymPy zero tests](Frontier/IsingSympyZeros.lean) |
| Which algebra supports the derivative corollary? | [Derivative recovery](Frontier/IsingDerivative.lean), `paddedField` |

The all-field theorem uses the column replacement in Section 7. The original appendix's full field-dependent sequence and its overall coefficient use the manuscript's argument. The Python comparison applies to the released field-2 compiler and the specified symbolic rules. The interpolation and counting-complexity arguments for the derivative corollary are given in the paper.
