# Manuscript version 4.0.0

Section 7 gives a Lean-checked construction at every positive matrix order for every allowed complex field. It tracks the absolute coefficient of the rectangle and verifies that the padded square has free spin sum exactly equal to the permanent. The field gadget now specifies the two-bond case at h = i. The revision also includes the corollary on exact evaluation of the derivative at h = 2.

The [Lean source and instructions](../lean/README.md) identify the theorems and their scope. The general-field rectangle formalization uses the column replacement described in Section 7. The original appendix's complete field-dependent word and its overall scale are supported by the manuscript argument.

The [previous preprint](https://www.alphaxiv.org/abs/2611.single-row-ising-permanentv3) and the [version 2 release notes](https://github.com/richardcharlesclarke/single-row-ising-permanent/blob/v2.0.0/ising-second-row/RELEASE-NOTE.md) remain available. Build the paper from this directory with `tectonic ising-line.tex`.
