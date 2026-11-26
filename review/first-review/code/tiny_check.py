import random,sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from ising_eval import *
random.seed(1)
def rnd(): return G(F(random.randint(-5,5),random.randint(1,4)),F(random.randint(-3,3),random.randint(1,3)))
ok=True
for (R,C) in [(1,1),(1,4),(2,3),(3,3),(3,4),(4,3),(2,5),(5,2)]:
    H=[[rnd() for c in range(C-1)] for r in range(R)]
    V=[[rnd() for c in range(C)] for r in range(R-1)]
    fld=[[rnd() for c in range(C)] for r in range(R)]  # includes end columns
    a=brute(H,V,fld,R,C); b=transfer(H,V,fld,R,C); c=transfer_fast(H,V,fld,R,C)
    print(R,C,a==b==c,a)
    ok&=(a==b==c)
print("ALL OK" if ok else "MISMATCH")
