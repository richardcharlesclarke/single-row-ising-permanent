# Independent checks of the single-row Ising construction

Verification supplement, 26 November 2026. These are the calculations incorporated in the [release paper](../ising-second-row/ising-line.pdf). The [signed review and addendum](../review/README.md) describe Claude’s checks of both the short and full constructions.

## Does the normalisation hold at every size?

Yes. The [derivation](normalization.md) tracks both free ends of the lattice, every edge replacement and the sums that select one entry in each row and column. This gives an explicit nonzero factor multiplying the permanent for every matrix size and every fixed interior-row fugacity other than 0, 1 and −1. It depends only on the construction, so it can be removed by choosing one spare bond in the padded square. At fugacity 2 the closed formula also matches the frozen compiler’s scale at sizes 1, 2 and 3 modulo two primes. [Check output](check-normalization.log)

## What does the full two-by-two lattice give?

At fugacity 2 the general Fourier construction emits 25 rows and 41,640 columns. An exact contraction of its 1,041,000 physical sites recovered the predicted absolute coefficient on both terms of the permanent. Nine Boolean input matrices gave zero, six gave the coefficient once, and the all-ones matrix gave it twice. Each matrix entry occurs on one bond, so the 16 results determine the polynomial for arbitrary complex entries. The physical contraction covers the rectangle. The arbitrary-size derivation covers the extension to a square. [Run, absolute coefficient and reproduction instructions](general-run/README.md)

## How much of the theorem is already in the literature?

The solvability of boundary fields and the computational role of control on wire two have clear precedents. The closest circuit theorems assume selectable gates, and the closest square-lattice universality constructions use fields throughout the grid. We found no derivation in the checked papers of the exact single-interior-row construction with one bond per matrix entry. We also found no earlier implication of exact counting hardness for this same geometry at fugacity 2 with all bonds in any prescribed open ferromagnetic interval inside (0,1). For Chang and Suzuki’s 2004 paper we could inspect the publisher’s introduction, previews and conclusion. Its exact line-field example uses extra spins inserted into bonds. Full-text access to that paper remains the main named limitation of the comparison. [Circuit papers](priority-circuits.md) · [Lattice and counting papers](priority-ising.md) · [Ferromagnetic interpolation and its bit bounds](physical-evaluation.md)
