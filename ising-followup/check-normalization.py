"""Check the closed scalar formula against the frozen, unshortened compiler.

Keep the original sequence of operations and scalar updates. Discard each
physical column immediately after counting it. This checks normalization
bookkeeping. The separate physical contraction is in general-run/.
"""

from functools import lru_cache
from pathlib import Path
import sys

import sympy as sp

SOURCE = Path(__file__).resolve().parents[1] / "ising-second-row" / "verification"
sys.path.insert(0, str(SOURCE))

from compile_grid import permanent_general
from normalized import NormalizedGrid


class ColumnCount:
    def __init__(self, initial):
        self.count = len(initial)

    def append(self, column):
        self.count += 1

    def __len__(self):
        return self.count


class ScalarImage:
    def __init__(self, evaluate, prime, initial):
        self.evaluate = evaluate
        self.prime = prime
        self.value = evaluate(sp.sympify(initial))

    def __imul__(self, expression):
        factor = self.evaluate(sp.sympify(expression))
        assert factor, "A factor vanishes at the test prime"
        self.value = self.value * factor % self.prime
        return self

    def __itruediv__(self, expression):
        factor = self.evaluate(sp.sympify(expression))
        self.value = self.value * pow(factor, -1, self.prime) % self.prime
        return self


def number_image(prime, zeta8):
    """Map the frozen compiler's Q(zeta8) expressions at orders 1,2,3."""
    assert pow(zeta8, 4, prime) == prime - 1
    imaginary = pow(zeta8, 2, prime)

    @lru_cache(maxsize=None)
    def evaluate(expr):
        if expr.is_Rational:
            return int(expr.p) * pow(int(expr.q), -1, prime) % prime
        if expr == sp.I:
            return imaginary
        if expr.func is sp.exp:
            exponent = sp.cancel(4 * expr.args[0] / (sp.I * sp.pi))
            if not exponent.is_Integer:
                raise ValueError(f"Unsupported root of unity: {expr}")
            return pow(zeta8, int(exponent), prime)
        if expr.is_Add:
            return sum(evaluate(a) for a in expr.args) % prime
        if expr.is_Mul:
            value = 1
            for a in expr.args:
                value = value * evaluate(a) % prime
            return value
        if expr.is_Pow and expr.exp.is_Integer:
            return pow(evaluate(expr.base), int(expr.exp), prime)
        raise ValueError(f"Unexpected algebraic expression: {expr}")

    return evaluate


def counting_grid(evaluate, prime):
    class CountingGrid(NormalizedGrid):
        @property
        def columns(self):
            return self._columns

        @columns.setter
        def columns(self, initial):
            self._columns = ColumnCount(initial)

        @property
        def scale(self):
            return self._scale

        @scale.setter
        def scale(self, value):
            self._scale = value if isinstance(value, ScalarImage) else ScalarImage(
                evaluate, prime, value
            )

    return CountingGrid


def predicted(n, prime, zeta8):
    """Evaluate the independently derived expression in normalization.md."""
    ell = n.bit_length()
    m = 2**ell
    entries = n*n
    bits = entries + 2*n*ell
    interactions = 2*entries*ell
    outward_swaps = interactions * (3*entries + 2*n*ell - 3)
    native_edges = (2*bits + 7*entries + 2*n*(ell + 1)
                    + 47*interactions + 16*outward_swaps)
    width = 8*(native_edges + 1) + 18*interactions

    i = pow(zeta8, 2, prime)
    echo = 448 * pow(9, -1, prime) % prime
    hadamard = -72 * pow(11, -1, prime) % prime
    scale = (2 * pow(m, 2*n, prime) * pow(4*i, entries, prime)
             * pow(echo, native_edges + 1, prime) * pow(8, 2*outward_swaps, prime))
    for k in range(ell):
        eta = pow(zeta8, (4//m) * 2**k, prime)
        offset = (2*i if k == ell - 1
                  else 2*pow(1 + pow(eta, -2, prime), -1, prime))
        phase = 4096 * pow(hadamard, 6, prime) * eta * pow(1+eta, -3, prime)
        scale *= pow(offset, 2*n, prime) * pow(phase, 2*entries, prime)
    return 2*bits + 1, width, scale % prime


def check_zero_leading_weights():
    eye = sp.eye(2)
    x = sp.Matrix([[0, 1], [1, 0]])
    q = sp.symbols("q", nonzero=True)
    flip = (eye + sp.I*x)**2
    assert flip == 2*sp.I*x
    assert (2*sp.I/q) * q*x == flip
    left_flip = sp.kronecker_product(flip, eye)
    eq_projection = sp.diag(1, 0, 0, 1)
    ideal = sp.diag(0, q, q, 0)
    assert left_flip * eq_projection * left_flip == (-4/q)*ideal


if __name__ == "__main__":
    check_zero_leading_weights()
    print("Zero-leading horizontal and vertical weight identities: exact.")
    for prime in (257, 65537):
        zeta8 = pow(3, (prime - 1)//8, prime)
        evaluate = number_image(prime, zeta8)
        for n in (1, 2, 3):
            grid, _ = permanent_general(n, counting_grid(evaluate, prime))
            actual = grid.height, len(grid.columns), grid.scale.value
            assert actual == predicted(n, prime, zeta8), (n, prime, actual)
            print(f"n={n} prime={prime} zeta8={zeta8} height={actual[0]} "
                  f"width={actual[1]} scale={actual[2]}: matched", flush=True)
