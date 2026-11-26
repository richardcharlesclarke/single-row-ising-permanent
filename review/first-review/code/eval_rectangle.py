import sys,json,itertools,time
sys.path.insert(0,__file__.rsplit('/',1)[0])
from ising_eval import *
P="phase-one/rectangle.json"
rows=[]
for bits in itertools.product((0,1),repeat=4):
    asg=dict(zip("abcd",bits))
    J,H,V,fld,R,C=load(P,asg)
    t=time.time(); z=transfer_fast(H,V,fld,R,C)
    rows.append({"a":bits[0],"b":bits[1],"c":bits[2],"d":bits[3],"re":str(z.x),"im":str(z.y)})
    print(bits,"im==0" if z.y==0 else "complex", "digits", len(str(z.x.numerator)), f"{time.time()-t:.1f}s",flush=True)
json.dump({"input":P,"method":"column transfer, exact Fractions","values":rows},open("output/boolean_values.json","w"),indent=1)
