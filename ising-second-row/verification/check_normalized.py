"""Verify the fully normalized open-grid p-projection at fixed row-two field 2."""

from itertools import product
import sys
import sympy as sp

from normalized import normalized_two, square_bond
from check_native import NativeContraction


def verify():
    grid, xs = normalized_two()
    appearances = {x: [] for x in xs}
    for col, physical in enumerate(grid.columns):
        for direction, bonds in [('H',physical.horizontal), ('V',physical.vertical)]:
            for row,(equal,unequal) in bonds.items():
                assert equal == 1
                value = sp.sympify(unequal)
                if value.free_symbols:
                    assert value in xs
                    appearances[value].append((row, col, direction))
    assert all(len(v) == 1 for v in appearances.values())
    for bits in product((0,1), repeat=4):
        a,b,c,d = bits
        answer = NativeContraction(grid.height, dict(zip(xs, bits))).sum_free(grid)
        assert answer == grid.scale * (a*d+b*c)
    side, correction = square_bond(grid)
    count = side*side - grid.height*len(grid.columns)
    field = side - len(grid.columns)
    assert (grid.scale * 2**(count-field-1) * 3**field
            * (1 + correction)) == 1
    print(f"All 16 points: normalized {grid.height} x {len(grid.columns)} free rectangle.")
    print("Literal variable positions (zero-based row, column, H/V):", appearances)
    print(f"Exact isolated-edge scaling to one in the {side} x {side} free square verified.")


if __name__ == "__main__":
    verify()
