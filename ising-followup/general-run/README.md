# General two-by-two Ising contraction

The unshortened Fourier construction at matrix order two gives an open **25 × 41,640** rectangle with **1,041,000 sites** and field fugacity 2 at every site of the second row. Summing the physical lattice gives

\[
Z(x_0,x_1,x_2,x_3)=
\frac{2^{33137}7^{5169}}{3^{10146}11^{96}(2+\sqrt 2)^{12}}
(x_0x_3+x_1x_2).
\]

Every coefficient and comparison in this run uses exact arithmetic. Each of the four inputs occurs as the disagreement weight on one physical edge, and every equal-spin weight is one. Thus checking all 16 Boolean inputs determines the entire multiaffine polynomial, including its value at complex inputs.

## Run

The exporter uses the frozen manuscript programs in `../../ising-second-row/verification/`. The contraction reads only the compressed bond data in this folder. Use Python 3.10+ with NumPy and SymPy, with assertions enabled. From this folder run

~~~sh
python3 export_general.py
python3 contract_general.py
~~~

[Export log](export.log) records the hashes of both compiler sources and of the decompressed fixture. [Contraction log](contraction.log) gives all 16 evaluations and the absolute scale comparison. [Exact outputs](absolute-results.json) give the first nonzero value as four full-precision rational coefficients in the basis $1,\zeta,\zeta^2,\zeta^3$, where $\zeta=\exp(i\pi/4)$. Each input's exact result is stored as a multiplier of that common value. The normalized counts are nine zeros, six ones and one two.

## What was contracted

1. The exporter calls `permanent_general(2, NormalizedGrid)` and a subclass that additionally records a cut at each outermost local-operation boundary. It checks that the two calls emit identical columns. There are 12 encoded bits, including eight Fourier auxiliary bits. The four literal vertical bonds are at zero-based row and column coordinates (1,128), (3,184), (5,240) and (7,296).
2. The [fixture](general-two-bonds.json.gz) records all columns. Each stores either an empty list or one nondefault edge described by its direction, zero-based lower-index row, and index in the disagreement-weight catalog. A horizontal edge enters its column from the left. Unlisted horizontal edges copy the spin exactly, and unlisted vertical edges have constant weight one. The first column has no incoming edges. The 629 cuts are integer offsets. They carry no matrix, label, target phase or claimed scalar.
3. At each interval the evaluator multiplies the spin-basis matrices of every column, including the factor $\operatorname{diag}(1,2)$ on row two in every column. A horizontal disagreement weight $z$ gives the matrix with diagonal entries one and off-diagonal entries $z$. A vertical edge multiplies by one or $z$ according to its spins. At most three spin rows participate in an interval. All other rows transfer by the identity between those two cuts. Matrices for repeated intervals are reused only when their entire physical column sequences and field positions match.
4. The evaluator changes basis by a Walsh matrix at both ends of each interval. At adjacent cuts the transformations cancel. It extracts each matrix's actual (0,0) element and checks that every other nonzero entry is that scalar times an eighth root of unity. It records the transitions directly from the matrix entries. The initial and terminal portions each yield 4,096 configurations. Across the intervening intervals, each incoming configuration has at most one outgoing configuration with nonzero weight, which the program checks. Joining the endpoints includes every contributing path. Free boundaries supply a further $2^{25}$, because the original physical all-ones vector is the Walsh image of the zero basis vector.
5. The absolute factor is the product of all interval pivots, the free-boundary factor and the explicitly summed phases of the first nonzero input. The evaluator writes that raw scalar and the full Boolean table before comparing them with the independently counted analytic prefactor and permanent. Neither the compiler's scale nor its internal gate matrices enter the contraction. This verifies the complete physical rectangle for this matrix size. The square extension still uses the analytic padding argument.
