"""Exact checks of the field classification, signed gate and counting filters.

Run with Python 3 and SymPy. This test is independent of the grid compiler.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod

import sympy as sp


def check_field_synthesis():
    h, a = sp.symbols("h a", nonzero=True)
    identity = sp.eye(2)
    flip = sp.Matrix([[0, 1], [1, 0]])
    field = sp.diag(1, h)
    plus = field * (identity + a * flip)
    minus = field * (identity - a * flip)
    relation = a**2 - 1 + (1 + h)**2 / h

    def remainder(value):
        return sp.cancel(sp.rem(value.expand(), relation, a))

    for step in (plus, minus):
        assert (step**3 + (1 + h)**3 * identity).applyfunc(remainder).is_zero_matrix
    # This word uses only physical transfer steps and has no inverse gates.
    legal_word = minus**2 * field * plus**2
    expected = (1 + h)**4 * sp.diag(h, 1)
    assert (legal_word - expected).applyfunc(remainder).is_zero_matrix

    c, u = sp.symbols("c u", nonzero=True)
    m = identity + c * flip
    b = m * sp.diag(1, u) * m
    polynomial = 2 * c**2 * (1 + u)**2 + (1 - c**2)**2 * u
    cross_identity = b[0, 0] * b[1, 1] + b[0, 1] * b[1, 0]
    assert sp.expand(cross_identity - polynomial) == 0
    # For c != 0 and c^2 != 1, no root cancels a diagonal or off-diagonal.
    for point, value in [(0, 2 * c**2), (-1, -(1 - c**2)**2),
                         (-c**2, c**2 * (c**2 - 1)**2),
                         (-1 / c**2, (c**2 - 1)**2 / c**2)]:
        assert sp.cancel(polynomial.subs(u, point) - value) == 0
    left = sp.diag(1 / b[0, 0], 1 / b[1, 0])
    right = sp.diag(1, b[0, 0] / b[0, 1])
    hadamard = sp.Matrix([[1, 1], [1, -1]])
    for entry in left * b * right - hadamard:
        numerator = sp.fraction(sp.cancel(entry))[0]
        assert sp.rem(numerator, polynomial, u).expand() == 0
    print("Field echo, cross ratio and Hadamard scaling: symbolic identities verified.")


def check_signed_gate():
    single = {
        "I": sp.eye(2),
        "X": sp.Matrix([[0, 1], [1, 0]]),
        "Y": sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        "Z": sp.diag(1, -1),
    }

    def pauli(word):
        return sp.kronecker_product(*(single[letter] for letter in word))

    steps = [
        ("IXI", 1, "IYI"), ("ZZI", 1, "ZXI"), ("XII", 1, "YXI"),
        ("IZZ", -1, "YYZ"), ("IXI", 1, "YZZ"), ("IIX", 1, "YZY"),
        ("ZZI", 1, "XIY"), ("IZZ", 1, "XZX"), ("IXI", 1, "XYX"),
        ("IZI", 1, "XXX"),
    ]
    current = pauli("IZI")
    for axis, sign, image in steps:
        rotation = sp.eye(8) + sp.I * pauli(axis)
        current = (rotation * current * rotation.conjugate().T / 2).applyfunc(sp.expand)
        assert current == sign * pauli(image)
    print("All ten signed three-wire Pauli conjugations verified by 8x8 matrices.")


def check_easy_cases():
    # Keys are monomials in all original edge variables. The mask records
    # whose endpoints differ. This checks polynomial coefficients, not a
    # sample choice of bond weights.
    heights_widths = [(3, 3), (3, 4), (4, 3)]
    row_checks = 0
    for height, width in heights_widths:
        edges = []
        for vertex in range(height * width):
            row, column = divmod(vertex, width)
            if column + 1 < width:
                edges.append((vertex, vertex + 1))
            if row + 1 < height:
                edges.append((vertex, vertex + width))
        cuts = []
        for spins in range(1 << (height * width)):
            cut = sum((((spins >> i) ^ (spins >> j)) & 1) << k
                      for k, (i, j) in enumerate(edges))
            cuts.append(cut)
        zero_field = Counter(cuts)
        assert all(v == 2 for v in zero_field.values())
        for row in range(height):
            sites = list(range(row * width, (row + 1) * width))
            site_mask = sum(1 << v for v in sites)
            equality_mask = sum(1 << edges.index(pair) for pair in zip(sites, sites[1:]))
            pairing_mask = sum(1 << edges.index(pair)
                               for pair in zip(sites[::2], sites[1::2]))
            pinned = Counter()
            negative = Counter()
            boundary = Counter()
            exterior_spin = Counter()
            for spins, cut in enumerate(cuts):
                ones = (spins & site_mask).bit_count()
                pinned[cut] += int(ones == 0)
                negative[cut] += (-1)**ones
                if row in (0, height - 1):
                    # Store every coefficient of the formal field fugacity.
                    boundary[(cut, ones)] += 1
                    exterior_spin[(cut, ones)] += 1
                    exterior_spin[(cut, width - ones)] += 1
            for cut, coefficient in zero_field.items():
                assert 2 * pinned[cut] == (0 if cut & equality_mask else coefficient)
                sign = (-1)**((cut & pairing_mask).bit_count())
                assert negative[cut] == (0 if width % 2 else sign * coefficient)
            assert all(v == 2 * boundary[key] for key, v in exterior_spin.items())
            row_checks += 1
    print(f"Exceptional fugacities and boundary ghost: all monomials verified "
          f"for {row_checks} row placements on three free-boundary rectangles.")


def check_bounded_palette():
    pair = {}
    for b, d in product(range(2), repeat=2):
        summed = (1 - sp.I)**(b + d) * sum(sp.I**(t * (b + d)) for t in range(2))
        value = sp.expand(summed)
        assert value == (0 if b == d == 1 else 2)
        pair[b, d] = int(value)

    def filter_line(bits):
        parity = sum((-1)**(t * (1 + sum(bits))) for t in range(2))
        return parity * prod(pair[a, b] for a, b in combinations(bits, 2))

    for size in range(1, 7):
        for bits in product(range(2), repeat=size):
            assert filter_line(bits) == (2**(1 + comb(size, 2)) if sum(bits) == 1 else 0)
    size = 3
    matrix = [[2, 1, -1], [0, 4, 2], [3, -2, 5]]
    weighted = 0
    for assignment in product(range(2), repeat=size**2):
        rows = [assignment[j:j + size] for j in range(0, len(assignment), size)]
        entry_weight = prod(matrix[i][j]**rows[i][j]
                            for i, j in product(range(size), repeat=2))
        weighted += entry_weight * prod(filter_line(line) for line in [*rows, *zip(*rows)])
    direct = sum(prod(matrix[i][j] for i, j in enumerate(p))
                 for p in permutations(range(size)))
    assert weighted == 2**(2 * size * (1 + comb(size, 2))) * direct
    print(f"Bounded-palette factors verified through line length six; all 512 "
          f"3x3 Boolean assignments recover the direct permanent {direct}.")


if __name__ == "__main__":
    check_field_synthesis()
    check_signed_gate()
    check_easy_cases()
    check_bounded_palette()
