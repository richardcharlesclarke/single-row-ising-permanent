"""Independent exact evaluator for the free-boundary rectangle Ising/Potts-like spin sum.
Z = sum_{s in {0,1}^V} prod_{edges} (1 if s_u==s_v else w_e) * prod_{v: s_v=1} f_v
Column transfer over states of one column (bitmask over rows). Exact Gaussian-rational arithmetic.
Written without reading the authors' code.
"""
from fractions import Fraction as F
import itertools, json, sys

class G:
    """Gaussian rational x+iy."""
    __slots__=("x","y")
    def __init__(s,x=0,y=0): s.x=F(x); s.y=F(y)
    def __add__(s,o): o=g(o); return G(s.x+o.x,s.y+o.y)
    __radd__=__add__
    def __sub__(s,o): o=g(o); return G(s.x-o.x,s.y-o.y)
    def __mul__(s,o): o=g(o); return G(s.x*o.x-s.y*o.y,s.x*o.y+s.y*o.x)
    __rmul__=__mul__
    def __eq__(s,o): o=g(o); return s.x==o.x and s.y==o.y
    def __hash__(s): return hash((s.x,s.y))
    def __repr__(s): return f"({s.x}+{s.y}i)"
    def tolist(s): return [str(s.x),str(s.y)]
def g(v): return v if isinstance(v,G) else G(v,0)

def transfer(H,V,field,R,C):
    """H[r][c]: weight of edge (r,c)-(r,c+1); V[r][c]: (r,c)-(r+1,c); field[r][c]: spin-one multiplier.
    All entries G. Returns Z."""
    one=G(1)
    def colweight(c,st):
        w=one
        for r in range(R):
            b=(st>>r)&1
            if b: w=w*field[r][c]
            if r<R-1 and b!=((st>>(r+1))&1): w=w*V[r][c]
        return w
    vec=[colweight(0,s) for s in range(1<<R)]
    for c in range(C-1):
        new=[G(0)]*(1<<R)
        for t in range(1<<R):
            cw=colweight(c+1,t)
            acc=G(0)
            for s in range(1<<R):
                if vec[s]==G(0): continue
                w=vec[s]
                for r in range(R):
                    if ((s>>r)&1)!=((t>>r)&1): w=w*H[r][c]
                acc=acc+w
            new[t]=acc*cw
        vec=new
    tot=G(0)
    for v in vec: tot=tot+v
    return tot

def transfer_fast(H,V,field,R,C):
    """Same sum, but one row-edge applied at a time (32*2 ops per row per column)."""
    one=G(1)
    def colweight(c,st):
        w=one
        for r in range(R):
            b=(st>>r)&1
            if b: w=w*field[r][c]
            if r<R-1 and b!=((st>>(r+1))&1): w=w*V[r][c]
        return w
    vec=[colweight(0,s) for s in range(1<<R)]
    for c in range(C-1):
        # vec indexed by mixed state: bits <r already new (column c+1), bits >=r old (column c)
        for r in range(R):
            new=[G(0)]*(1<<R)
            for s in range(1<<R):
                if vec[s]==G(0): continue
                old=(s>>r)&1
                for nb in (0,1):
                    w=vec[s]*(one if nb==old else H[r][c])
                    s2=(s&~(1<<r))|(nb<<r)
                    new[s2]=new[s2]+w
            vec=new
        vec=[vec[t]*colweight(c+1,t) for t in range(1<<R)]
    tot=G(0)
    for v in vec: tot=tot+v
    return tot

def brute(H,V,field,R,C):
    tot=G(0)
    for bits in itertools.product((0,1),repeat=R*C):
        s=lambda r,c: bits[r*C+c]
        w=G(1)
        for r in range(R):
            for c in range(C):
                if s(r,c): w=w*field[r][c]
                if c<C-1 and s(r,c)!=s(r,c+1): w=w*H[r][c]
                if r<R-1 and s(r,c)!=s(r+1,c): w=w*V[r][c]
        tot=tot+w
    return tot

def parse_entry(e,assign):
    if isinstance(e,str): return g(assign[e])
    a,b,c,d=e
    return G(F(a,b),F(c,d))

def load(path,assign):
    J=json.load(open(path))
    cat=[parse_entry(e,assign) for e in J["disagreement_catalog"]]
    H=[[cat[i] for i in row] for row in J["horizontal"]]
    V=[[cat[i] for i in row] for row in J["vertical"]]
    R,C=J["height"],J["width"]
    fr=J["field_by_row"]
    field=[[G(fr[r]) for c in range(C)] for r in range(R)]
    return J,H,V,field,R,C
