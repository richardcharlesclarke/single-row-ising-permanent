"""Independent modular check of the general n=2 physical lattice.
Reads ONLY the exported bond fixture (columns, catalog, field row, fugacity). Does not use cuts, gate names,
compiler scale, or the authors' contraction code. Plain sequential transfer in the Walsh (dual) basis,
sparse dict, arithmetic in F_p with p in {257, 65537} where zeta8 exists.
Spin-basis column operation (as I read the fixture README): new[s] = sum_prev H(prev->s) old[prev], where unlisted
horizontal edges copy; listed horizontal edge on row r with disagreement weight z: new[s]=old[s]+z*old[s^e_r];
vertical edge (r,r+1) multiplies by 1 (equal) or z (unequal); then field h on every site of the field row (all columns).
Walsh basis hat v(k)=sum_s (-1)^{k.s} v(s):  X_r -> (-1)^{k_r} (diagonal);  (-1)^{s_a+s_b} -> shift k by e_a+e_b;
all-ones start -> 2^R delta_0;  total sum = hat v(0).
"""
import gzip, json, sys, time, itertools
from fractions import Fraction
P=int(sys.argv[1]); Z8={257:64,65537:4096}[P]
FIX=sys.argv[2]; bits=tuple(int(c) for c in sys.argv[3]); LIMIT=int(sys.argv[4]) if len(sys.argv)>4 else None
d=json.loads(gzip.decompress(open(FIX,"rb").read()))
R=d["height"]; f=d["field_row"]; h=d["fugacity"]
assert pow(Z8,4,P)==P-1
def frac(s): 
    q=Fraction(s); return q.numerator*pow(q.denominator,-1,P)%P
def val(entry):
    if isinstance(entry,str): return bits[int(entry[1:])]%P
    return sum(frac(c)*pow(Z8,i,P) for i,c in enumerate(entry))%P
cat=[val(e) for e in d["disagreement_catalog"]]
inv2=pow(2,-1,P); hh=h%P
fa=(1+hh)*inv2%P; fb=(1-hh)*inv2%P
v={0:pow(2,R,P)}
t=time.time(); maxsup=0
cols=d["columns"][:LIMIT] if LIMIT else d["columns"]
for j,c in enumerate(cols):
    if c:
        dr,r,code=c; z=cat[code]
        if dr=="h":
            assert j>0
            m=1<<r
            v={k:x*((1+z)%P if not k&m else (1-z)%P)%P for k,x in v.items()}
        else:
            m=(1<<r)|(1<<(r+1)); a=(1+z)*inv2%P; b=(1-z)*inv2%P
            nv={}
            for k,x in v.items():
                nv[k]=(nv.get(k,0)+a*x)%P
                k2=k^m; nv[k2]=(nv.get(k2,0)+b*x)%P
            v={k:x for k,x in nv.items() if x}
    # field on every column (row f), including first and last
    m=1<<f; nv={}
    for k,x in v.items():
        nv[k]=(nv.get(k,0)+fa*x)%P
        k2=k^m; nv[k2]=(nv.get(k2,0)+fb*x)%P
    v={k:x for k,x in nv.items() if x}
    maxsup=max(maxsup,len(v))
    if j%4000==0: print(j,len(v),f"{time.time()-t:.0f}s",flush=True)
print("RESULT",P,"".join(map(str,bits)),"Z mod p =",v.get(0,0),"max support",maxsup,"cols",len(cols))
