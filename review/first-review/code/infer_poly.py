import sys,json,itertools
sys.path.insert(0,__file__.rsplit('/',1)[0])
from ising_eval import *
from collections import Counter
P="phase-one/rectangle.json"
vals={ (r["a"],r["b"],r["c"],r["d"]):(F(r["re"]),F(r["im"])) for r in json.load(open("output/boolean_values.json"))["values"]}
K=vals[(0,1,1,0)][0]
print("K digits",len(str(K.numerator)),"den digits",len(str(K.denominator)))
# is K an integer? compute factorisation hints
print("K integer:",K.denominator==1)
ok=all(vals[b][1]==0 and vals[b][0]==K*(b[1]*b[2]+b[0]*b[3]) for b in vals)
print("Boolean table == K*(bc+ad) at all 16 points:",ok)
# multilinearity: count occurrences of each variable among edges
J=json.load(open(P)); cat=J["disagreement_catalog"]; idx={n:i for i,n in enumerate(cat) if isinstance(n,str)}
cnt=Counter()
for arr in (J["horizontal"],J["vertical"]):
    for row in arr:
        for e in row:
            for n,i in idx.items():
                if e==i: cnt[n]+=1
print("edge occurrences per variable:",dict(cnt))
# extra assignments (signed / rational / complex)
tests=[{"a":F(-2),"b":F(3,5),"c":F(7,3),"d":F(-1,4)},{"a":G(F(1,2),F(1,3)),"b":F(-3),"c":G(0,1),"d":F(5,7)}]
for t in tests:
    J_,H,V,fld,R,C=load(P,t)
    z=transfer_fast(H,V,fld,R,C)
    a,b,c,d=[g(t[k]) for k in "abcd"]
    pred=(b*c+a*d)*K
    print("extra",{k:str(v) for k,v in t.items()},"match K(bc+ad):",z==pred)
