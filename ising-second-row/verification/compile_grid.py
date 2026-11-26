"""Compile a permanent into horizontal and vertical bonds of a free Ising grid.

Rows are numbered from zero internally. Each site in row 1 (the second row)
has weights (1,2) and every other site has weights (1,1). A bond is given
by its two weights on equal and unequal spins. SymPy represents coefficients.
"""

from dataclasses import dataclass, field
from itertools import chain
import sympy as sp


I = sp.I
HALF = sp.Rational(1, 2)
# Conjugating Z on row two by these rotations gives X on each of rows 1,2,3.
ROTATIONS = ("X2", "Z1Z2", "X1", "Z2Z3", "X2",
             "X3", "Z1Z2", "Z2Z3", "X2", "Z2")


@dataclass
class Column:
    # Horizontal bonds enter this column from the left. The first column
    # has no incoming bonds. Omitted later horizontal bonds copy a spin.
    horizontal: dict = field(default_factory=dict)
    # Omitted vertical bonds have constant weight 1.
    vertical: dict = field(default_factory=dict)


class Grid:
    def __init__(self, logical_bits):
        self.height = 1 + 2 * logical_bits
        self.columns = [Column(), Column({1: (0, 1)})]
        # D X D|+> = 2|+>. Free boundary vectors on the two ends give 2^H.
        self.scale = 2 ** (self.height + 1)

    def bare(self, horizontal=None, vertical=None):
        # D V X D X S = 2 V S in spin coordinates (D=diag(1,2) on row 2).
        first = dict(horizontal or {})
        eq, neq = first.get(1, (1, 0))
        first[1] = (neq, eq)
        self.columns.extend((Column(first), Column({1: (0, 1)}, vertical or {})))
        self.scale *= 2

    def occupation_weights(self, row, zero, one):
        self.bare({row: ((zero + one) * HALF, (zero - one) * HALF)})

    def row_two_hadamard(self):
        # Read right to left. In occupation coordinates the fixed D is
        # [[3,-1],[-1,3]]/2. The other four factors are diagonal there.
        for zero, one in ((1, -sp.Rational(1, 3)), (1, -HALF), (1, -9)):
            self.occupation_weights(1, zero, one)
            self.columns.append(Column())
        self.occupation_weights(1, sp.Rational(2, 3), sp.Rational(1, 4))

    def row_two_spin_weights(self, zero, one):
        self.row_two_hadamard()
        self.occupation_weights(1, zero * HALF, one * HALF)
        self.row_two_hadamard()

    def spin_pauli(self, kind, scalar, coefficient):
        if kind.startswith("X"):
            self.bare({int(kind[1]) - 1: (scalar, coefficient)})
        elif kind == "Z2":
            self.row_two_spin_weights(scalar + coefficient, scalar - coefficient)
        else:
            self.bare(vertical={int(kind[1]) - 1: (scalar + coefficient,
                                                     scalar - coefficient)})

    def ports_parity(self, equal, different):
        # Spectator row 1 stays in occupation zero both before and after
        # this whole block. Its X eigenvalue is +1 in the physical basis.
        for kind in reversed(ROTATIONS):
            self.spin_pauli(kind, HALF, -I * HALF)
        self.row_two_spin_weights(equal, different)
        for kind in ROTATIONS:
            self.spin_pauli(kind, 1, I)

    def fermionic_swap(self, row):
        # In occupation coordinates S=diag(1,i). First build (I+iYY),
        # then (I+iXX)/2, then multiply by S-dagger on both modes.
        for k in (row, row + 1):
            self.occupation_weights(k, 1, -I)
        self.bare(vertical={row: (1 + I, 1 - I)})
        for k in (row, row + 1):
            self.occupation_weights(k, 1, I)
        self.bare(vertical={row: ((1 + I) * HALF, (1 - I) * HALF)})
        for k in (row, row + 1):
            self.occupation_weights(k, 1, -I)

    def pair_parity(self, first_bit, second_bit, equal, different):
        # Take one rail of each bit to the two ports. Undoing the same
        # permutation cancels all fermionic signs on this diagonal gate.
        a, b = sorted((1 + 2 * first_bit, 1 + 2 * second_bit))
        if a == b:
            raise ValueError("Distinct logical bits required")
        swaps = list(chain(range(a - 1, 0, -1), range(b - 1, 1, -1)))
        for row in swaps:
            self.fermionic_swap(row)
        self.ports_parity(equal, different)
        for row in reversed(swaps):
            self.fermionic_swap(row)

    def variable(self, row, x, on_one=True):
        zero, one = (1, x) if on_one else (x, 1)
        self.occupation_weights(row, zero, one)

    def prepare_or_close(self):
        # Produces (|00>+|11>) on every rail pair from the end vacuum.
        self.bare(vertical={j: (2, 0) for j in range(1, self.height - 1, 2)})


def permanent_two():
    """A smaller compilation in which each row chooses column 0 or 1."""
    grid = Grid(2)
    a, b, c, d = sp.symbols("a b c d")
    grid.prepare_or_close()
    for row, zero, one in ((1, a, 1), (1, 1, b), (3, c, 1), (3, 1, d)):
        grid.occupation_weights(row, zero, one)
    grid.pair_parity(0, 1, 0, 1)
    grid.prepare_or_close()
    return grid, (a, b, c, d)


def permanent_general(n, grid_type=Grid):
    """Compile the 2n binary Fourier filters for row and column sums."""
    if n < 1:
        raise ValueError("n must be positive")
    digits = n.bit_length()
    modulus = 2 ** digits
    root = sp.exp(2 * sp.pi * I / (2 * modulus))
    grid = grid_type(n * n + 2 * n * digits)
    xs = tuple(sp.symbols(f"x0:{n*n}"))
    grid.prepare_or_close()
    for bit, x in enumerate(xs):
        grid.variable(1 + 2 * bit, x)
    for index in range(2 * n):
        entries = (range(index * n, (index + 1) * n) if index < n
                   else range(index - n, n*n, n))
        for k in range(digits):
            aux = n * n + index * digits + k
            eta = root ** (2 ** k)
            grid.occupation_weights(1 + 2 * aux, 1, eta ** -2)
            for bit in entries:
                grid.occupation_weights(1 + 2 * bit, 1, eta)
                grid.occupation_weights(1 + 2 * aux, 1, eta)
                grid.pair_parity(bit, aux, 1, eta ** -1)
    grid.prepare_or_close()
    grid.scale *= modulus ** (2 * n)
    return grid, xs
