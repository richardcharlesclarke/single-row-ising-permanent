"""My own exporter: columns of permanent_general(n, NormalizedGrid) -> same JSON format (n=1 used as a second size).
Shares the frozen compiler as the SOURCE of the lattice (unavoidable); the verdict-bearing contraction is modular_transfer.py."""
import sys, json, gzip
from pathlib import Path
import sympy as sp
SRC = Path(__file__).resolve().parents[3] / "ising-second-row" / "verification"
sys.path.insert(0,str(SRC))
from compile_grid import permanent_general
from normalized import NormalizedGrid
n=int(sys.argv[1]); out=sys.argv[2]
FIELD=sp.QQ.algebraic_field(sp.exp(sp.I*sp.pi/4))
grid,symbols=permanent_general(n,NormalizedGrid)
cat=[];ids={};cols=[]
def cv(v):
    if v in symbols: return f"x{symbols.index(v)}"
    al=FIELD.from_sympy(sp.sympify(v)); c=list(reversed(al.to_list())); c+= [sp.QQ.zero]*(4-len(c)); return [str(x) for x in c]
for j,col in enumerate(grid.columns):
    ent=[(dr,r,e,d) for dr,b in (("h",col.horizontal),("v",col.vertical)) for r,(e,d) in b.items()]
    assert len(ent)<=1
    if not ent: cols.append([]); continue
    dr,r,e,d=ent[0]; assert e==1
    if d not in ids: ids[d]=len(cat); cat.append(cv(d))
    cols.append([dr,r,ids[d]])
data=dict(height=grid.height,field_row=1,fugacity=2,cuts=[],disagreement_catalog=cat,columns=cols)
open(out,"wb").write(gzip.compress(json.dumps(data).encode(),mtime=0))
print("n",n,"height",grid.height,"width",len(cols),"symbols",symbols)
