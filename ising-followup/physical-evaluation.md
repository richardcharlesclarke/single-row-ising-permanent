# Bit complexity at strictly ferromagnetic weights

Fix field fugacity 2 on the second row and a nonempty open interval \(J\subset(0,1)\). The input is a square with a separately specified rational disagreement weight per edge. The output is its exact rational partition value. The following bounds complete the bit-complexity detail raised in the first technical review.

**A fixed alphabet of constants.** Use the manuscript’s pairwise exclusion and odd-parity construction on a zero–one permanent input. For two bits the independent summed bit gives \((1-i)^{b+d}(1+i^{b+d})\), which is 2 at sums 0 and 1 and zero at sum 2. The parity-sum bit gives \(1+(-1)^{1+\sum b}\). Each admitted assignment receives the same power of 2. There are \(2n\binom n2\) pair tests and \(2n\) parity tests. The longest lists of one-bit factors are implemented sequentially. The controlled phases are \(i\) and \(-1\), with square roots \(\theta=e^{\pi i/4}\) and \(i\), respectively. Preparation, signed swaps, variable gates specialized to 0 or 1, the frozen rational field echo at 2, and the fixed Hadamard recipe all use a finite alphabet of native edge weights in \(K=\mathbb Q(\theta)\). Complex division by any fixed nonzero gate constant stays in this same field. Repetitions increase circuit length only. Use neutral padding and retain the resulting nonzero scale. This avoids introducing a size-dependent correction edge into the alphabet.

**One interpolation variable moves every physical edge at once.** Let \(E=2N(N-1)\) on a square of side \(N\). For each native disagreement weight \(\alpha\) in the finite alphabet, write \(r_\alpha(\theta)=\alpha\) with \(r_\alpha\in\mathbb Q[T]\) of degree at most three. Take a fixed rational \(b\in J\) and put
\[
 p_\alpha(T)=r_\alpha(T)+(b-r_\alpha(0))(1+T^4).
\]
Then \(p_\alpha(0)=b\) and \(p_\alpha(\theta)=\alpha\) since \(\theta^4=-1\). Choose a fixed positive integer \(q\) so large that all \(p_\alpha([0,1/q])\) lie in \(J\). Such a common \(q\) exists by continuity and finiteness of the alphabet. Both \(b\) and \(q\) can be hard-coded for the fixed interval. The partition function uses each edge at most once per spin assignment. Consequently
\[
 Q(T)=Z\big((p_{\alpha_e}(T))_e\big)
\]
has degree at most \(D=4E\). The \(D+1\) points \(t_j=j/(qD)\), \(0\le j\le D\), are distinct and yield legal positive rational weights at every edge of every query. All queries are determined by the original input.

**Accounting in bits.** Take a fixed positive common denominator \(A\) for the coefficients of all the \(p_\alpha\). At every sample every edge denominator divides \(L=A(qD)^4\), which uses \(O(\log(E+2))\) bits. A common denominator for every oracle answer is \(L^E\). At real query weights between zero and one, each spin assignment weighs at most \(2^N\) and there are \(2^{N^2}\) assignments. Thus each exact answer has \(O(E\log(E+2)+N^2)\) bits including numerator and denominator.

Evaluate the Lagrange formula directly at \(\theta\). After multiplying each Lagrange factor by \(qD\), its numerator is a product of \(D\) factors \(qD\theta-k\) with \(0\le k\le D\), and its denominator is \((-1)^{D-j}j!(D-j)!\). The sum can use common denominator \(L^E D!\). In the basis \(1,\theta,\theta^2,\theta^3\), reduction by \(\theta^4=-1\) cannot increase the sum of absolute coefficient values. The numerator-product therefore has \(O(D\log(D+2))\)-bit coefficients. Addition of all terms and the integer factors for the common denominator preserve a polynomial bit bound. This gives a polynomial-bit exact algorithm for recovering \(Q(\theta)\) from the oracle answers.

Finally the tracked circuit and padding scale is a product of polynomially many constants from a fixed finite subset of \(K^\times\). Fixed common denominators and the same four-coordinate coefficient bound give polynomial bit length for that product. Its inverse is computable, for example, by solving the four-dimensional rational linear system for multiplication by the scale. Division recovers the zero–one permanent. This establishes a polynomial-time, nonadaptive Turing reduction, using at most \(4E+1\) physical queries. Neither the proof of this numerical statement nor its arithmetic bounds require a permanent circuit lower bound.

The exact counting source is Valiant’s zero–one permanent theorem. [Valiant, 1979](https://doi.org/10.1016/0304-3975(79)90044-6)
