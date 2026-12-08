# Manuscript version 4.0.1

Version 4.0.1 corrects and clarifies wording after an independent review of the version 4 additions. No theorem statement or hypothesis changes.

- The field gadget now states the ratio −1 case exactly: it occurs when h = ±i with root u = −h, and the other root gives ratio 1. Section 7 notes that h = −2 uses the same two-bond step.
- The derivative corollary explains its rounding step, rounds each query before interpolating, uses Π for the denominator product, and notes that the derivative is unnormalized, so nothing follows for the row magnetization. Its attribution now describes the product-rule step and marks the cited proof as an open pull request.
- The comparison with Chang and Suzuki explains why their exact central-row super-exchange model reduces to fields on the two end sites of the row, which the boundary argument covers, and states what was read.
- The Lean description now separates what is formalized (the free square spin sum equals the permanent) from what is not (VNP and #P arguments, and the projection property, which is checked by inspecting the definitions). It also states the trusted base of the source comparison and the h = 2 scope of several checks.

The Lean proof files are unchanged from version 4.0.0. Version 4.0.0 remains available at its [release](https://github.com/richardcharlesclarke/single-row-ising-permanent/releases/tag/v4.0.0). Build the paper from this directory with `tectonic ising-line.tex`.
