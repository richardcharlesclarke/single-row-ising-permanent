# Whole-grid checks for the second-row Ising reduction

Run from this directory with Python 3.10 or later and SymPy. The compiler produces a rectangle with an open boundary, horizontal and vertical Ising bonds, and constant field weights (1,2) at every site of row two. All spins are summed freely. All other sites have weights (1,1).

```sh
python3 check_classification.py
python3 check_normalized.py
python3 check_native.py
```

The short normalized test generates a **5 by 802 rectangle** with weight 1 whenever two neighbours agree. Each permanent variable occurs on one vertical bond as the literal unequal-spin weight. For the variable order a,b,c,d, their zero-based (row, column) positions are (1,56), (1,120), (3,184), (3,248). The exact partition polynomial on the rectangle is

$$
Z = \frac{2^{631}7^{98}}{3^{184}11^6}(ad+bc).
$$

The evaluator sums over the 32 possible physical spin columns using only bond and field weights. It keeps integer real and imaginary parts and an exact common denominator. The program confirms that each symbol occurs literally on one physical bond and evaluates all 16 Boolean inputs. Since the partition polynomial is affine in each variable separately, these evaluations establish the polynomial identity for arbitrary complex matrix entries. The normalization check adds isolated padding spins and one adjusted edge. Summing those added spins analytically gives a projection onto an 804 by 804 square whose partition function equals the permanent exactly.

The auxiliary program checks a 5 by 154 rectangle with the shorter two-weight encoding (scale $2^{73}$) and a 9 by 1086 rectangle with one proposed bit per matrix entry (scale $2^{516}$). It also checks the generic Fourier compilation at matrix order one. These small tests have different sets of constraints and contraction widths.

The [full Fourier-construction check](../../ising-followup/general-run/README.md) at order two uses a 25 × 41,640 rectangle and recovers the absolute coefficient by physical contraction. The [general scale check](../../ising-followup/normalization.md) includes orders 1–3.

## Compilers

`compile_grid.py` builds bare horizontal transfer matrices, vertical spin-coupling matrices and a row-two diagonal weight from columns that all carry the same physical field. `normalized.py` specializes the implementation so every edge has equal-spin weight 1. Its `NormalizedGrid.variable` places a variable on a single physical unequal-spin weight. Its `square_bond` computes the scalar-correcting edge in the isolated padding region.

For general matrix order, call `permanent_general(n, NormalizedGrid)` with positive integer n. It returns an explicit rectangular grid and its input symbols. Logical weights are diagonal in the occupation basis. Two bits can be brought to the second- and third-row ports by fermionic swaps, and the routing signs cancel when those swaps are reversed. To impose the row and column constraints set $m=2^{\lceil\log_2(n+1)\rceil}$ and $\zeta=\exp(2\pi i/m)$. For each row or column, summing an independent binary-coded index $s=0,\ldots,m-1$ supplies

$$
\sum_s \zeta^{s(k-1)}=m\,[k=1],
$$

where k is the number of selected entries in that row or column. Each controlled phase $w^{ab}$ uses two one-bit weights and a parity weight, since $w^{ab}=\eta^a\eta^b\eta^{-(a\mathbin\oplus b)}$ for $\eta^2=w$. Only permutation matrices survive. The compiler tracks the $m^{2n}$ Fourier factor, free-end normalization and all native gate factors. The number of rails is $1+2(n^2+2n\lceil\log_2(n+1)\rceil)$. Each of $O(n^2\log n)$ two-bit phase gadgets uses at most a constant times the number of rails in individual transfer steps. The resulting width, height and area are polynomial in n.

At matrix order two the smaller checked example uses two row-choice bits and enforces that they disagree. The 9-row example keeps four edge-choice bits and imposes one odd-parity condition on each pair making up a row or column. In both examples the resulting weighted sum is $ad+bc$.

The classification checker uses symbolic matrix identities for the field echo and Hadamard construction and exact 8 × 8 matrices for the conjugation word. Direct enumeration checks all coefficients in the boundary and exceptional-field identities on three rectangles with ten row placements. The finite-alphabet counting filters are checked on bit strings through length six and on all 512 binary arrays for a three-by-three permanent. The latter is a constraint check before compilation to a physical grid.
