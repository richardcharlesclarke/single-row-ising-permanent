"""Native contraction of a finite open Ising rectangle, with exact integers."""

from functools import lru_cache
from itertools import product
from math import lcm
import sympy as sp

from compile_grid import Grid, permanent_two, permanent_general


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


class NativeContraction:
    """No gate or occupation-basis data are used by this evaluator."""

    def __init__(self, height, substitutions):
        self.height = height
        self.substitutions = substitutions
        self.configs = range(2 ** height)
        self.v = [(1, 0)] * len(self.configs)
        self.den = 1

    @lru_cache(maxsize=None)
    def weights(self, bond):
        parts = []
        for expression in bond:
            z = sp.expand_complex(sp.sympify(expression).subs(self.substitutions))
            parts.extend(map(sp.Rational, z.as_real_imag()))
        d = lcm(*(int(part.q) for part in parts))
        return (int(d * parts[0]), int(d * parts[1])), (int(d * parts[2]), int(d * parts[3])), d

    def horizontal(self, row, bond):
        same, diff, d = self.weights(bond)
        self.den *= d
        if same == (1, 0) and diff == (0, 0):
            return
        mask = 1 << row
        if same == (0, 0) and diff == (1, 0):
            self.v = [self.v[k ^ mask] for k in self.configs]
            return
        self.v = [add(multiply(same, self.v[k]), multiply(diff, self.v[k ^ mask]))
                  for k in self.configs]

    def column_factors(self, vertical):
        # Always apply the fixed external field, including on both end columns.
        self.v = [(2*z[0], 2*z[1]) if k & 2 else z for k,z in enumerate(self.v)]
        for row, bond in vertical.items():
            same, diff, d = self.weights(bond)
            self.den *= d
            parity_mask = 1 << row
            self.v = [multiply(diff if (k ^ (k >> 1)) & parity_mask else same, z)
                      for k,z in enumerate(self.v)]

    def sum_free(self, grid):
        for index, column in enumerate(grid.columns):
            if index == 0 and column.horizontal:
                raise ValueError("The first column cannot have incoming edges")
            for row, bond in column.horizontal.items():
                self.horizontal(row, bond)
            self.column_factors(column.vertical)
        real = sum(z[0] for z in self.v)
        imag = sum(z[1] for z in self.v)
        return sp.Rational(real, self.den) + sp.I * sp.Rational(imag, self.den)


def permanent_two_four_bits():
    """Keep a bit for each edge. For a pair, sum=1 means unequal bits."""
    grid = Grid(4)
    xs = sp.symbols("a b c d")
    grid.prepare_or_close()
    for bit, variable in enumerate(xs):
        grid.occupation_weights(1 + 2 * bit, 1, variable)
    for first, second in ((0,1), (2,3), (0,2), (1,3)):
        grid.pair_parity(first, second, 0, 1)
    grid.prepare_or_close()
    return grid, xs


def check_boolean_cube(label, compilation, expected):
    grid, xs = compilation
    # A variable enters only the equal/unequal alternatives of a single
    # physical bond. Its degree in the partition function is at most one.
    for x in xs:
        appearances = [(index, row) for index, col in enumerate(grid.columns)
                       for row, bond in col.horizontal.items()
                       if any(sp.sympify(w).has(x) for w in bond)]
        assert len(appearances) == 1
        assert all(not any(sp.sympify(w).has(x) for w in bond)
                   for col in grid.columns for bond in col.vertical.values())
    for bits in product((0,1), repeat=len(xs)):
        values = dict(zip(xs, bits))
        exact = NativeContraction(grid.height, values).sum_free(grid)
        assert exact == grid.scale * expected(*bits), (bits, exact, grid.scale)
    print(f"{label}: {grid.height} rows x {len(grid.columns)} columns; "
          f"all {2**len(xs)} Boolean points agree. Scale {sp.factorint(grid.scale)}.")


if __name__ == "__main__":
    check_boolean_cube("1x1 Fourier compilation", permanent_general(1), lambda x:x)
    check_boolean_cube("2x2 row-choice compilation", permanent_two(),
                       lambda a,b,c,d:a*d+b*c)
    check_boolean_cube("2x2 four independent edge choices", permanent_two_four_bits(),
                       lambda a,b,c,d:a*d+b*c)
