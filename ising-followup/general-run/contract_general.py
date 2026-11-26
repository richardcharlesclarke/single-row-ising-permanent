"""Exact physical contraction of a free h=2 rectangle over Q[zeta_8].

Input is the exported physical lattice and a list of transfer cut positions.
No gate names, compiler scales, Fourier constraints, or permanent are inputs.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import gzip
import hashlib
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
FIELD = sp.QQ.algebraic_field(sp.exp(sp.pi * sp.I / 4))
ROOT = FIELD.unit
PHASE = {ROOT**j: j for j in range(8)}
if hasattr(sys, "set_int_max_str_digits"):
    # Exact output fractions have more than 4,300 decimal digits.
    sys.set_int_max_str_digits(0)


def algebraic(coeff, denominator=1):
    return FIELD.new([sp.QQ(int(c),denominator) for c in reversed(coeff)])


def encode(value):
    coeff = list(reversed(value.to_list()))
    coeff.extend([sp.QQ.zero]*(4-len(coeff)))
    return [str(c) for c in coeff]


def integer_weight(raw):
    if isinstance(raw,str):
        return raw
    values = [Fraction(p) for p in raw]
    denominator = lcm(*(p.denominator for p in values))
    return tuple(int(p*denominator) for p in values), denominator


def times_numerator(values, coeff):
    """Multiply an array of integer coefficient vectors by a numerator, zeta^4=-1."""
    result = coeff[0]*values
    for degree in range(1,4):
        if coeff[degree]:
            term = np.roll(values, degree, axis=-1)
            term[...,:degree] *= -1
            result = result + coeff[degree]*term
    return result


@dataclass
class Matrix:
    scalar: object
    # Outgoing (local index, exponent of zeta) for each incoming local index.
    transitions: tuple

    @property
    def branches(self):
        return max(map(len,self.transitions)) > 1


class PhysicalMatrices:
    def __init__(self, raw):
        self.height = raw["height"]
        self.field = raw["field_row"]
        self.fugacity = raw["fugacity"]
        self.catalog = [integer_weight(w) for w in raw["disagreement_catalog"]]
        for b in (0, 1):
            weight=integer_weight([str(b),"0","0","0"])
            if weight not in self.catalog:
                self.catalog.append(weight)
        self.variables = sorted(w for w in self.catalog if isinstance(w,str))
        self.intervals = []
        self.locations = {}
        start = 0
        for stop in raw["cuts"]:
            columns = raw["columns"][start:stop]
            wires = {self.field}
            for j,column in enumerate(columns,start):
                if not column:
                    continue
                direction,r,code = column
                assert 0 <= r < self.height and direction in ("h","v")
                if direction == "v":
                    assert r+1 < self.height
                    wires.add(r+1)
                assert j > 0 or direction == "v"
                wires.add(r)
                if isinstance(self.catalog[code],str):
                    symbol=self.catalog[code]
                    assert symbol not in self.locations
                    self.locations[symbol]=(direction,r,j)
            wires=tuple(sorted(wires))
            # Rows outside this list have only copying horizontal bonds, neutral
            # vertical bonds and no field throughout the interval.
            local = []
            for column in columns:
                if column:
                    direction, row, weight_id = column
                    local.append((direction, wires.index(row), weight_id))
                else:
                    local.append(())
            self.intervals.append((wires, wires.index(self.field), tuple(local)))
            start=stop
        assert start == len(raw["columns"])
        assert set(self.locations)==set(self.variables)

    @lru_cache(None)
    def matrix(self, size, field, columns):
        """Contract every column as D V H. Change spin basis only at both cuts."""
        dim=1<<size
        states=np.arange(dim)
        walsh=np.array([[(-1)**((u&v).bit_count()) for v in range(dim)] for u in range(dim)],dtype=object)
        value=np.zeros((dim,dim,4),dtype=object)
        value[:,:,0]=walsh
        den=1
        for column in columns:
            if column:
                direction,r,code=column
                coeff,div=self.catalog[code]
                if direction=="h":
                    value=div*value + times_numerator(value[states^(1<<r)],coeff)
                else:
                    on=((states^(states>>1)) & (1<<r)) != 0
                    value[on]=times_numerator(value[on],coeff)
                    value[~on]*=div
                den*=div
            # Includes all end columns and all idle columns.
            value[(states & (1<<field)) != 0]*=self.fugacity
        value=(walsh @ value.reshape(dim,-1)).reshape(dim,dim,4)
        den*=dim
        pivot=algebraic(value[0,0],den)
        assert pivot != FIELD.zero
        inv=FIELD.one/pivot
        tr=[[] for _ in range(dim)]
        for out in range(dim):
            for inp in range(dim):
                n=value[out,inp]
                if any(n):
                    ratio=algebraic(n,den)*inv
                    if ratio not in PHASE:
                        raise ValueError(f"Non-root ratio at ({out},{inp})")
                    tr[inp].append((out,PHASE[ratio]))
        return Matrix(pivot,tuple(tuple(row) for row in tr))

    def gates(self, bits):
        substitutions = {}
        for name, bit in zip(self.variables, bits):
            literal = self.catalog.index(name)
            substitutions[literal] = self.catalog.index(integer_weight([str(bit), "0", "0", "0"]))
        for wires, field, columns in self.intervals:
            # Specialise only a literal that actually occurs. Cache the resulting
            # local physical matrix by the full ordered sequence of its bonds.
            resolved = []
            for column in columns:
                if column:
                    direction, row, code = column
                    resolved.append((direction, row, substitutions.get(code, code)))
                else:
                    resolved.append(())
            yield wires, self.matrix(len(wires), field, tuple(resolved))


def gather(state,wires):
    result=0
    for local,global_bit in enumerate(wires):
        result |= ((state>>global_bit)&1)<<local
    return result


@lru_cache(None)
def scatter_table(wires):
    return tuple(sum(((s>>k)&1)<<w for k,w in enumerate(wires)) for s in range(1<<len(wires)))


def end_states(gates,reverse=False):
    """Sparse states at the two joins. Assert singles whenever amplitudes could collide."""
    states={0:0}
    for wires,mat in gates:
        local=mat.transitions
        if reverse:
            # Transpose, without complex conjugation: this is an ordinary spin sum.
            trans=[[] for _ in local]
            for inp,row in enumerate(local):
                for out,p in row:
                    trans[out].append((inp,p))
            local=trans
        scatter=scatter_table(wires)
        nxt={}
        for state,phase in states.items():
            inp=gather(state,wires)
            for out,p in local[inp]:
                target=state^scatter[inp^out]
                assert target not in nxt, "End state branches coalesced; a sum is needed"
                nxt[target]=(phase+p)%8
        states=nxt
    return states


def join(gates):
    """Enumerate the two free-end supports, then transfer every surviving middle path."""
    branching=[i for i,(_,m) in enumerate(gates) if m.branches]
    # Find the two branching zones using the largest branch-free interval.
    left,right=max(zip(branching,branching[1:]),key=lambda pair:pair[1]-pair[0])
    prefix=end_states(gates[:left+1])
    suffix=end_states(reversed(gates[right:]),reverse=True)
    state=np.fromiter(prefix,dtype=np.int64)
    phase=np.fromiter(prefix.values(),dtype=np.int64)
    for wires,mat in gates[left+1:right]:
        indices=gather(state,wires)
        targets=np.array([row[0][0] if row else -1 for row in mat.transitions])
        phases=np.array([row[0][1] if row else 0 for row in mat.transitions])
        assert all(len(row)<=1 for row in mat.transitions)
        keep=targets[indices]>=0
        local=indices[keep]
        scatter=np.array(scatter_table(wires))
        state=state[keep]^scatter[local^targets[local]]
        phase=phase[keep]+phases[local]
    histogram=Counter((int(p)+suffix[int(s)])%8 for s,p in zip(state,phase) if s in suffix)
    coefficient=sum((int(multiplicity)*(ROOT**exponent) for exponent,multiplicity in histogram.items()),FIELD.zero)
    return coefficient,len(prefix),len(suffix)


def main():
    plain=gzip.decompress((HERE/"general-two-bonds.json.gz").read_bytes())
    data=json.loads(plain)
    matrices=PhysicalMatrices(data)
    baseline=None
    relative=[]
    pivot_counts=None
    for bits in product((0,1),repeat=len(matrices.variables)):
        gates=list(matrices.gates(bits))
        # Factor actual measured matrix pivots, retaining them as an exact global scalar.
        counts=Counter(m.scalar for _,m in gates)
        if pivot_counts is None:
            pivot_counts=counts
        assert counts==pivot_counts, "Physical prefactor changed with matrix entries"
        reduced,prefix,suffix=join(gates)
        if reduced and baseline is None:
            baseline=reduced
        relative.append((bits,reduced))
    assert baseline is not None
    end_factor=2**matrices.height
    # H^tensor-r sends e_0 to the all-ones spin column. H^(-1)=H/2 per
    # site. Thus the product of similarity-transformed matrices, bracketed
    # with e_0 on both ends, must be multiplied by 2^height for free ends.
    scale=baseline*end_factor
    for factor,count in pivot_counts.items():
        scale*=factor**count
    assert scale
    norm=[value/baseline for _,value in relative]
    result={"fixture_sha256":hashlib.sha256(plain).hexdigest(),
            "first_nonzero_input": next("".join(map(str, bits)) for bits, value in relative if value),
            "scalar_in_basis_1_z_z2_z3":encode(scale),
            "multiplier_by_input":{''.join(map(str,bits)):encode(z) for (bits,_),z in zip(relative,norm)},
            "native_variable_bonds_zero_based":matrices.locations}
    for (bits,_),answer in zip(relative,norm):
        print("input",bits,"raw value / first nonzero raw value",encode(answer))
    (HERE/"absolute-results.json").write_text(json.dumps(result,indent=2)+"\n")
    print("rectangle",matrices.height,"x",len(data["columns"]),"physical sites",matrices.height*len(data["columns"]))
    print("Intervals",len(gates),"unique exact physical contractions",matrices.matrix.cache_info().misses,
          "max active rows",max(len(w) for w,_,_ in matrices.intervals))
    print("Free-end supports",prefix,suffix,"variable bonds",matrices.locations)
    # Compare with permanent and an independently derived closed-form prediction
    # only after writing all raw-physics outputs.
    for (bits,_),value in zip(relative,norm):
        a,b,c,d=bits
        assert value==FIELD.convert(a*d+b*c)
    sqrt_two=ROOT+ROOT**-1
    prediction=FIELD.convert(2**33137*7**5169)/(FIELD.convert(3**10146*11**96)*(2+sqrt_two)**12)
    assert scale==prediction
    print("Exact absolute scalar matches 2^33137*7^5169/(3^10146*11^96*(2+sqrt(2))^12).")
    print("All 16 exact raw values agree with that scalar times (x0*x3+x1*x2).")


if __name__=="__main__":
    main()
