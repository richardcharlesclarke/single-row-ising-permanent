# Exact normalization of the general Ising construction

Mathematical supplement, 26 November 2026. The physical lattice has free ends, equal-spin edge weight 1, and a fixed uniform field fugacity on its entire second row. The construction below applies for every matrix order $n\ge1$ and every complex $h\notin\{0,1,-1\}$.

## The rectangle identity

Write $\ell=\lceil\log_2(n+1)\rceil$, $m=2^\ell$, $A=n^2$, $B=A+2n\ell$, and $r=2B+1$. For the implementation convention specified below, the partition polynomial of the compiled rectangle is

$$
 Z_{\rm rect}(x)=C_{n,h}\operatorname{per}(x),\qquad
 C_{n,h}=2^r\,m^{2n}\,2^A\,\kappa^{t+1}\prod_j\lambda_j .
$$

The integer $t$ counts the normalized single-edge operations. Each $j$ indexes one requested horizontal or vertical two-weight operation in the ideal circuit, after expanding higher-level gates. The following rules compute every factor from the gate list alone. The product is nonzero even at inputs where the permanent vanishes.

### Removing the field after every programmed column

Use $D=\operatorname{diag}(1,h)$ on row two and $R(a)=I+aX$. Let $a^2=1-(1+h)^2/h$, $T_\pm=DR(\pm a)$ and $s=1+h$. The trace and determinant give $T_\pm^3=-s^3 I$. The five physical columns with combined transfer
$$
 T_-^2 D T_+^2=s^6 T_-^{-1}D T_+^{-1}
 =\frac{s^6}{1-a^2}D^{-1}=\kappa D^{-1},
 \qquad \kappa=h(1+h)^4,
$$
are legal. Every column includes its field. This identity also holds when $a=0$. The initial column contributes $D$ with idle vertical bonds. Place the five-column block immediately after it and after each new physical column containing a programmed horizontal or vertical edge. Its composition with $DP$ is exactly $\kappa P$, including for singular $P$. A deliberate extra field-only $D$ inside a gate is an actual idle column and receives no echo. Consequently there are precisely $t+1$ echo factors.

The frozen Python compiler uses a different echo at $h=2$. Put $Q=DR(3)DR(-3/4)DR(1/3)=\left(\begin{smallmatrix}0&28/3\\8/3&0\end{smallmatrix}\right)$. Its seven columns give $Q D Q=(448/9)D^{-1}$. The same formula for $C_{n,h}$ uses $\kappa=448/9$ for this implementation.

### Normalizing every physical edge

A desired horizontal two-weight matrix is $pI+qX$. A desired vertical two-weight operation multiplies an agreeing pair by $p$ and a disagreeing pair by $q$. The following table gives the remaining factor multiplying each ideal operation after accounting separately for the echoes.

| Ideal operation | Legal normalized edges | Physical factor $\lambda_j$ | Increase in $t$ |
|---|---|---:|---:|
| Horizontal or vertical, $p\ne0$ | Same orientation, disagreement weight $q/p$ | $1/p$ | 1 |
| Horizontal, $p=0, q\ne0$ | Two horizontal edges of disagreement weight $i$ in succession | $2i/q$ | 2 |
| Vertical, $p=0, q\ne0$ | Flip one spin, use vertical disagreement weight 0, then flip it back. Each flip uses the preceding two-edge operation for $X$. | $-4/q$ | 5 |

Indeed $R(i)^2=2iX$, and flipping one endpoint interchanges vertical agreement and disagreement. The variable bond is always $(p,q)=(1,x_{ij})$, with factor 1. All other requested weights are constants. The table calls for division only by a nonzero constant. Preparation and closure use the nonzero operator with weights $(2,0)$ on each rail pair. The $q=0$ there is harmless.

### Choosing exact constant gates for every field

In occupation coordinates, obtained with the real orthonormal Hadamard $H=H_0/\sqrt2$, a bare horizontal edge of ideal weights $((u+v)/2,(u-v)/2)$ acts as $\operatorname{diag}(u,v)$. The edge table covers opposite nonzero diagonal entries. To construct the physical second-row Hadamard, put $c=(1-h)/(1+h)$, $s_0=(1+h)/2$. In these coordinates a deliberate $D$ equals $s_0 M$, where $M=\left(\begin{smallmatrix}1&c\\c&1\end{smallmatrix}\right)$. Take either root of
$$
 2c^2(1+u)^2+(1-c^2)^2u=0
$$
and put $G=M\operatorname{diag}(1,u)M$. Here $c\ne0$, $c^2\ne1$. The polynomial has nonzero leading and constant coefficients and is nonzero at $-1$, hence $u\ne0,-1$. The off-diagonals $G_{12}=G_{21}=c(1+u)$ are nonzero and $G_{11}G_{22}=-G_{12}G_{21}\ne0$. Set
$$
 L=\operatorname{diag}(1/G_{11},1/G_{21}),\qquad
 U=\operatorname{diag}(1,G_{11}/G_{12}).
$$
Then $(L/s_0^2)D\operatorname{diag}(1,u)D U=H_0=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ as an exact ideal matrix in occupation coordinates, and $H H_0 H=H_0$ in spin coordinates as well. Thus arbitrary nonzero pairs of spin weights $(p,q)$ needed on row two are implemented by $H_0\operatorname{diag}(p/2,q/2)H_0$ in occupation coordinates. A singular operation with only one nonzero weight is allowed too. The only ideal two-weight pairs excluded by the table are $(0,0)$, which the construction never uses.

At $h=2$ the frozen program uses the following exact ideal word in occupation coordinates, where $D_o=\left(\begin{smallmatrix}3&-1\\-1&3\end{smallmatrix}\right)/2$ and $[a,b]=\operatorname{diag}(a,b)$.
$$
 [2/3,1/4]D_o[1,-9]D_o[1,-1/2]D_o[1,-1/3]=H_0.
$$
The four programmed horizontal operations contribute $L_H=-72/11$ to the product of the $\lambda_j$, independently of their echoes.

### Composing the gates and closing the free ends

In the ten-step Pauli conjugation use ideal forward factors $I+iP$ and inverse factors $(I-iP)/2$. Their products in reverse order are exact inverses. The conjugated parity multiplier acts as $1$ on equal port bits and $\eta^{-1}$ on unequal bits, returning the spectator to zero. Signed swaps act as exact signed permutations. Conjugating a diagonal parity operation by a signed permutation and its reverse cancels every routing sign. The individual physical scaling factors of both routing directions still enter the product in the rectangle formula.

Every logical variable gate sandwiches its sole vertical $(1,x)$ bond between two ideal unnormalized logical Hadamards. In occupation coordinates this bond is $((1+x)I+(1-x)X_L)/2$, and the sandwich is $2\operatorname{diag}(1,x)$ on the code. The logical Hadamard word $(I+iZ_L)(I+iX_L)(I+iZ_L)/(2i)$ equals $H_{0,L}$. This accounts for $2^A$. The other diagonal filters and the routing operations have their stated ideal multipliers exactly. Their intermediate ideal operators can act outside a rail pair's code whenever individual rails are routed. The whole outward-and-return block is diagonal on the original basis and hence restores the code.

Under $H^{\otimes r}$, each free end is $2^{r/2}|0^r\rangle$ or its transpose. Acting on a code pair in $00$, the ideal $(2,0)$ vertical operation gives $|00\rangle+|11\rangle$. Use it and its transpose once per bit to open and close the circuit. There is one summand per assignment of the $B$ bits and a factor $2^r$ from the ends. For each row or column with $s$ entries selected, its independent label $v\in\{0,\ldots,m-1\}$ contributes $\sum_v\zeta^{v(s-1)}=m\,[s=1]$. The inequality $m>n$ rules out wraparound. The $2n$ sums leave exactly the permutation matrices and supply $m^{2n}$. This proves the rectangle identity.

For any interior field row of a sufficiently large square, orient the rectangle with the spectator on the short side and its data wires on the long side. For rectangle width $w$ and square side $N$, there are $F=N-w$ extra field sites and $U=N^2-rw-F$ extra unfielded sites. Set all incident padding edges to disagreement weight 1. The scale is now $C'=C_{n,h}2^U(1+h)^F\ne0$. The endpoints of a neutral padding edge chosen between two new unfielded vertices contribute 4. Giving that edge disagreement weight $2/C'-1$ changes their contribution to $2(1+2/C'-1)=4/C'$. Every matrix entry is still on one physical bond and the final square has scale exactly 1.

## Counting the frozen compiler's scalar directly

The previous proof applies to any chosen placement of the gates. The following closed product is specific to the physical columns emitted by `permanent_general(n, NormalizedGrid)` at $h=2$. It provides an independent check on the program variable `grid.scale`.

Put $\eta_k=\exp(\pi i 2^k/m)$, $0\le k<\ell$. Each row/column entry and each digit create a two-bit interaction between its zero-based entry bit $p$ and its zero-based label bit $q$. There are $P=2A\ell$ interactions and $q>p$. The outward route has $2(p+q)-1$ adjacent swaps. Summing the lengths gives $S=2A\ell(3A+2n\ell-3)$. Indeed each entry bit occurs $2\ell$ times, and the consecutive label bits from $A$ through $A+2n\ell-1$ each occur $n$ times. Define $v_k=2/(1+\eta_k^{-2})$ for $k<\ell-1$, and $v_{\ell-1}=2i$.

| Operation in this compiler | Single-edge calls | Product of edge factors, before echoes |
|---|---:|---:|
| Prepare or close one bit | 1 | $1/2$ |
| One logical $H_{0,L}$ | 3 | $1+i$ |
| One variable, including its two Hadamards | 7 | $2i$, with the ideal sandwich factor 2 accounted separately |
| One adjacent signed swap | 8 | 8 |
| Second-row $H_0$ | 4 | $L_H=-72/11$, and three deliberate $D$ columns |
| Row/column digit offset | 1, or 2 for its highest digit | $v_k$ |
| Controlled phase, excluding routing | 47 | $4096L_H^6\eta_k/(1+\eta_k)^3$, and eighteen deliberate $D$ columns |

For the last line, the five $X$-axis forward/inverse pairs together contribute $2^5$ to the edge factors, the four $ZZ$-axis pairs contribute 1 and the $Z_2$-axis pair contributes $8L_H^4$. The diagonal at the ports contributes $4L_H^2/(1+\eta_k^{-1})$. The two one-bit phases contribute $4/(1+\eta_k)^2$. Their product is the table entry. The chosen roots satisfy $\eta_k\ne-1$ for all $k$.

The edge count, width and exact rectangle scale are therefore
$$
\begin{aligned}
 t&=2B+7A+2n(\ell+1)+47P+16S,\quad
 w=8(t+1)+18P,\\
 C_{n,2}&=2\,m^{2n}(4i)^A
          (448/9)^{t+1}8^{2S}
          \prod_{k=0}^{\ell-1}
          v_k^{2n}
          \left(\frac{4096 L_H^6\eta_k}{(1+\eta_k)^3}\right)^{2A}.
\end{aligned}
$$
The leading 2 combines $2^r$ from the ends with $2^{-2B}$ from preparation and closure. When $n=2$, $S=272$, $t=5168$, $r=25$, $w=41640$, and
$$
 C_{2,2}=\frac{2^{33137}7^{5169}}{3^{10146}11^{96}(2+\sqrt2)^{12}}.
$$
The independent contraction of the full physical rectangle recovers this number on either surviving quadratic monomial. The five-row shortcut has a different constant.

## Executable checks

[The bookkeeping check](check-normalization.py) runs the frozen general compiler unchanged except for its output storage. It counts each emitted column, discards it and evaluates every original scale update in a finite field. These observed heights, widths and scale residues agree with the closed product for orders 1, 2 and 3 at the primes 257 and 65537. It also verifies both zero-leading edge identities as exact symbolic matrices. Run it with Python 3 and SymPy. The [saved output](check-normalization.log) records each comparison. These are compiler bookkeeping checks. The [physical contraction](general-run/README.md) separately works from the bonds at order two and recovers the absolute coefficients by exact arithmetic.
