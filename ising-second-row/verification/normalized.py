"""Strict permanent p-projection, fixed fugacity 2 and equal bond weights 1."""

import sympy as sp
from compile_grid import Grid, Column, I


class NormalizedGrid(Grid):
    def __init__(self, logical_bits):
        self.height = 1 + 2 * logical_bits
        self.columns = [Column()]
        self.scale = 2 ** self.height
        self.cancel_field()

    def cancel_field(self):
        # With R(a)=I+aX and D=diag(1,2), the three columns give
        # Q=D R(3) D R(-3/4) D R(1/3). Q D Q = (448/9) D^{-1}.
        q = (sp.Rational(1, 3), -sp.Rational(3, 4), 3)
        for value in (*q, 0, *q):
            self.columns.append(Column({1: (1, value)}))
        self.scale *= sp.Rational(448, 9)

    def normalized_bond(self, row, ratio, horizontal):
        bond = {row: (1, ratio)}
        self.columns.append(Column(bond) if horizontal else Column(vertical=bond))
        self.cancel_field()

    def bare(self, horizontal=None, vertical=None):
        # Process each physical factor separately. Normalizations are constants.
        for row, (same, diff) in (horizontal or {}).items():
            if same == 0:
                if diff == 0:
                    raise ValueError("Zero matrix")
                self.normalized_bond(row, I, True)
                self.normalized_bond(row, I, True)
                self.scale *= 2 * I / diff
            else:
                self.normalized_bond(row, sp.cancel(diff / sp.sympify(same)), True)
                self.scale /= sp.sympify(same)
        for row, (same, diff) in (vertical or {}).items():
            if same == 0:
                self.bare({row: (0, 1)})
                self.bare(vertical={row: (diff, 0)})
                self.bare({row: (0, 1)})
            else:
                self.normalized_bond(row, sp.cancel(diff / sp.sympify(same)), False)
                self.scale /= sp.sympify(same)

    def logical_hadamard(self, row):
        # Within |00>, |11> the vertical spin bond supplies X_L.
        # (I+iZ_L)(I+iX_L)(I+iZ_L) = 2i (X_L+Z_L).
        self.occupation_weights(row, 1 + I, 1 - I)
        self.bare(vertical={row: (1 + I, 1 - I)})
        self.occupation_weights(row, (1 + I) / (2 * I), (1 - I) / (2 * I))

    def variable(self, row, x, on_one=True):
        if not on_one:
            self.bare(vertical={row: (1, -1)})  # X_L
        self.logical_hadamard(row)
        self.bare(vertical={row: (1, x)})
        self.logical_hadamard(row)
        self.scale *= 2
        if not on_one:
            self.bare(vertical={row: (1, -1)})


def square_bond(grid):
    # Increase both dimensions so the witness edge has two new unfielded ends.
    size = max(grid.height, len(grid.columns)) + 2
    sites_added = size * size - grid.height * len(grid.columns)
    new_field_sites = size - len(grid.columns)
    padding = 2 ** (sites_added - new_field_sites) * 3 ** new_field_sites
    # Replacing an isolated neutral horizontal padding edge with (1,u)
    # changes the sum by (1+u)/2. All other padding bonds are neutral.
    return size, 2 / (grid.scale * padding) - 1


def normalized_two():
    grid = NormalizedGrid(2)
    xs = sp.symbols("a b c d")
    grid.prepare_or_close()
    for row, x, on_one in ((1,xs[0],False), (1,xs[1],True),
                            (3,xs[2],False), (3,xs[3],True)):
        grid.variable(row, x, on_one)
    grid.pair_parity(0, 1, 0, 1)
    grid.prepare_or_close()
    grid.scale = sp.expand_complex(grid.scale)
    return grid, xs
