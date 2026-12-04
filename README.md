# A boundary-to-interior transition for the Ising partition polynomial

Version 4.0.0 · 4 December 2026 · Statistical mechanics and computational complexity · [Read the preprint on alphaXiv](https://www.alphaxiv.org/abs/2611.single-row-ising-permanent)

On an open square Ising lattice, placing a uniform magnetic field along the outermost row permits an efficient exact calculation. Move the field one row inward and the same lattice can encode the permanent of any matrix. Each matrix entry appears as the weight of a single bond. All spins, including the boundary spins, are summed freely.

The theorem allows independently tunable bonds and classifies every fixed complex field fugacity. The three exceptions are 0, 1 and −1. At field fugacity 2, exact evaluation on the second row is also #P-hard when every bond weight is rational and belongs to any fixed nonempty open interval inside (0,1). This numerical statement uses a polynomial number of nonadaptive evaluations. The core results are independent of the external preprint on circuit lower bounds for the permanent.

**Research direction and correspondence**  
Dr Richard Clarke · [richardcharlesclarke@gmail.com](mailto:richardcharlesclarke@gmail.com)

## Read the paper and reproduce the calculation

- [Run the Lean proofs for Section 7](lean/README.md) · [All-field rectangle and square theorem](lean/Frontier/IsingFieldReplacement.lean)
- [Public paper (PDF)](ising-second-row/ising-line.pdf) · [LaTeX source](ising-second-row/ising-line.tex) · [Normalisation appendix](ising-second-row/normalisation.tex)
- [General two-by-two lattice and reproduction instructions](ising-followup/general-run/README.md) · [Exact coefficients](ising-followup/general-run/absolute-results.json) · [Arbitrary-size normalisation](ising-followup/normalization.md)
- [Ferromagnetic counting supplement with lattice layouts, exact partition values, code and run instructions](ising-second-row/ising-counting-two-by-two.zip)
- [Claude’s signed technical review](review/revised-paper/claude-review.md) · [Signed source and computation addendum](review/revised-paper/addendum-source-correction.md) · [Version reviewed](review/revised-paper/reviewed-manuscript.pdf) · [Changes for publication](ising-second-row/RELEASE-NOTE.md)
- [Research and revision prompts](process/USER-PROMPTS.md) · [How the work was done](process/RESEARCH-PATH.md) · [Circuit precedents](ising-followup/priority-circuits.md) · [Lattice precedents](ising-followup/priority-ising.md)
- [Machine-readable metadata](metadata.json) · [File checksums](SHA256SUMS) · [Versioned release](https://github.com/richardcharlesclarke/single-row-ising-permanent/releases/tag/v4.0.0)

The full two-by-two calculation sums a 25 × 41,640 rectangle with 1,041,000 physical spins. With Python 3.10+, NumPy and SymPy installed, run the following commands from the repository root.

~~~sh
python3 -B ising-followup/general-run/export_general.py
python3 -B ising-followup/general-run/contract_general.py
python3 -B ising-followup/check-normalization.py
~~~

The rectangle gives the predicted nonzero constant times `ad+bc` on all sixteen Boolean inputs. As each input labels one bond, the calculation fixes the entire polynomial. The Lean proof checks the padding factor and the final correction that gives scale one on a square. Claude reran the full exact calculation, and its separate program corroborated nine inputs modulo 65,537.

For the separate ferromagnetic counting reduction at field fugacity 2, Codex tested all sixteen binary matrices after Claude’s review. The general counting construction recovered all sixteen permanents on its 25 × 41,672 rectangle at the native algebraic weights. A separate 8 × 8 square uses the order-two geometry and retains all eight constraint bits. All 112 physical bond weights were rational and strictly between 0.49 and 0.51 at each of 449 interpolation nodes. Interpolation from the resulting 7,184 exact partition values and division by the predicted scale recovered nine zeros, six ones and a two on the all-ones matrix. To reproduce the calculation, extract the [counting supplement](ising-second-row/ising-counting-two-by-two.zip) and follow its README.

## Citation and reuse

*A boundary-to-interior transition for the Ising partition polynomial*. Version 4.0.0, 4 December 2026. Cite the paper by title and version. Questions and corrections are welcome by email or through [repository issues](https://github.com/richardcharlesclarke/single-row-ising-permanent/issues).

The depositor dedicates the manuscript and accompanying material under CC0 1.0 to the extent that he holds the rights. Third-party works retain their own terms. [CC0 1.0 Universal](LICENSE)
