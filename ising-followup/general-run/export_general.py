"""Export the frozen normalized general compiler's actual columns and neutral cut positions."""
from functools import wraps
from pathlib import Path
import gzip
import hashlib
import json
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "ising-second-row" / "verification"
sys.path.insert(0, str(SOURCE))
from compile_grid import permanent_general
from normalized import NormalizedGrid

FIELD = sp.QQ.algebraic_field(sp.exp(sp.I * sp.pi / 4))


class ObservedGrid(NormalizedGrid):
    """Record cut positions at outermost calls without altering any emitted column."""

    def __init__(self, bits):
        self.inside = True
        super().__init__(bits)
        self.cuts = [len(self.columns)]
        self.inside = False


def observe(fn):
    @wraps(fn)
    def call(grid, *args, **kwargs):
        if grid.inside:
            return fn(grid, *args, **kwargs)
        grid.inside = True
        try:
            return fn(grid, *args, **kwargs)
        finally:
            grid.inside = False
            grid.cuts.append(len(grid.columns))
    return call


for method in ("variable", "ports_parity", "fermionic_swap", "occupation_weights", "normalized_bond"):
    setattr(ObservedGrid, method, observe(getattr(NormalizedGrid, method)))


def catalog_value(value, symbols):
    if value in symbols:
        return f"x{symbols.index(value)}"
    alg = FIELD.from_sympy(sp.sympify(value))
    coeff = list(reversed(alg.to_list()))
    coeff.extend([sp.QQ.zero] * (4 - len(coeff)))
    return [str(v) for v in coeff]


def export():
    grid, symbols = permanent_general(2, ObservedGrid)
    original, original_symbols = permanent_general(2, NormalizedGrid)
    assert symbols == original_symbols
    assert grid.height == original.height and grid.columns == original.columns
    print("All emitted columns equal the uninstrumented permanent_general(2, NormalizedGrid) lattice.")
    assert grid.cuts[-1] == len(grid.columns) and all(b>a for a,b in zip([0]+grid.cuts,grid.cuts))
    values, ids, columns = [], {}, []
    for j, col in enumerate(grid.columns):
        entries = [(direction, r, equal, diff) for direction,bonds in (("h",col.horizontal),("v",col.vertical))
                   for r,(equal,diff) in bonds.items()]
        assert len(entries) <= 1 and (j > 0 or not col.horizontal)
        if not entries:
            columns.append([])
            continue
        direction,r,equal,diff = entries[0]
        assert equal == 1
        if diff not in ids:
            ids[diff] = len(values)
            values.append(catalog_value(diff, symbols))
        columns.append([direction,r,ids[diff]])
    data = dict(height=grid.height, field_row=1, fugacity=2, cuts=grid.cuts,
                disagreement_catalog=values, columns=columns)
    plain = json.dumps(data,separators=(",",":")).encode()
    path = HERE/"general-two-bonds.json.gz"
    path.write_bytes(gzip.compress(plain,mtime=0))
    print("height",grid.height,"width",len(columns),"intervals",len(grid.cuts),
          "distinct catalog entries",len(values))
    print("SHA256 of decompressed fixture:", hashlib.sha256(plain).hexdigest())
    print("SHA256 of frozen compiler sources:")
    for name in ("compile_grid.py","normalized.py"):
        print(hashlib.sha256((SOURCE/name).read_bytes()).hexdigest(), name)


if __name__ == "__main__":
    export()
