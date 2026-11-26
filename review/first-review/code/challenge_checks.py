"""Independent challenge checks of manuscript identities (pure Python complex; numpy unusable on this host: x86_64 wheel on arm64)."""
import itertools, cmath, random, sys, math
sys.path.insert(0,__file__.rsplit('/',1)[0])
from ising_eval import G,F,brute,g
random.seed(7)
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def kr(A,B): return [[A[i][j]*B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))] for i in range(len(A)) for k in range(len(B))]
def add(A,B,c=1): return [[A[i][j]+c*B[i][j] for j in range(len(A[0]))] for i in range(len(A))]
def sc(A,c): return [[c*x for x in r] for r in A]
def eye(n): return [[1 if i==j else 0 for j in range(n)] for i in range(n)]
def close(A,B,t=1e-9): return all(abs(A[i][j]-B[i][j])<t for i in range(len(A)) for j in range(len(A[0])))
def inv2(A):
    d=A[0][0]*A[1][1]-A[0][1]*A[1][0]; return [[A[1][1]/d,-A[0][1]/d],[-A[1][0]/d,A[0][0]/d]]
def mpow(A,n):
    R=eye(len(A))
    for _ in range(n): R=mm(R,A)
    return R
def mx(A): return max(abs(x) for r in A for x in r)
I2=eye(2);X=[[0,1],[1,0]];Y=[[0,-1j],[1j,0]];Z=[[1,0],[0,-1]]
out=[]
hs=[cmath.exp(2j*math.pi/3),1j,-2,0.5,3+4j,-0.999,1.001]+[complex(random.gauss(0,1),random.gauss(0,1)) for _ in range(5)]
worst=0
for h in hs:
    D=[[1,0],[0,h]]; a=cmath.sqrt(1-(1+h)**2/h)
    Rp=add(I2,X,a); Rm=add(I2,X,-a)
    Tp=mm(D,Rp); Tm=mm(D,Rm)
    e1=mx(add(mpow(Tp,3),I2,(1+h)**3))/abs(1+h)**3
    lhs=mm(mm(inv2(Tm),D),inv2(Tp)); rhs=sc(inv2(D),1/(1-a*a))
    worst=max(worst,e1,mx(add(lhs,rhs,-1))/max(1,mx(rhs)))
out.append(f"field-echo identities (T^3=-(1+h)^3 I; T-^-1 D T+^-1=(1-a^2)^-1 D^-1) over {len(hs)} h values incl. cube root of unity, i, -2, 1/2: worst relative err {worst:.2e}")
w2=0;minent=1e9
for h in hs:
    c=(1-h)/(1+h)
    A_,B_,C_=2*c*c,4*c*c+(1-c*c)**2,2*c*c
    disc=cmath.sqrt(B_*B_-4*A_*C_)
    for u in ((-B_+disc)/(2*A_),(-B_-disc)/(2*A_)):
        M=[[1,c],[c,1]];B=mm(mm(M,[[1,0],[0,u]]),M)
        cr=B[0][0]*B[1][1]/(B[0][1]*B[1][0]); w2=max(w2,abs(cr+1)); minent=min(minent,min(abs(x) for r in B for x in r))
        assert abs(u)>1e-9 and abs(u+1)>1e-9
out.append(f"Hadamard cross-ratio=-1 worst err {w2:.2e}; min |entry| {minent:.3f}")
P={'I':I2,'X':X,'Y':Y,'Z':Z}
def op(s):
    m=[[1]]
    for ch in s: m=kr(m,P[ch])
    return m
steps=["IXI","ZZI","XII","IZZ","IXI","IIX","ZZI","IZZ","IXI","IZI"]
B=op("IZI")
for s in steps:
    Ps=op(s);U=sc(add(eye(8),Ps,1j),1/math.sqrt(2));Ui=sc(add(eye(8),Ps,-1j),1/math.sqrt(2)); B=mm(mm(U,B),Ui)
out.append("ten-step conjugation of Z_2 equals +XXX: "+str(close(B,op("XXX"))))
S=[[1,0],[0,1j]];Si=[[1,0],[0,-1j]]
out.append("S X S^-1 = Y: "+str(close(mm(mm(S,X),Si),Y)))
U1=sc(add(eye(4),kr(X,X),1j),1/math.sqrt(2))
SW=mm(mm(kr(Si,Si),U1),mm(mm(kr(S,S),U1),kr(Si,Si)))
out.append("signed swap (00 fixed, 01<->10, 11 negated): "+str(close(SW,[[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,-1]])))
H0=mm(mm(add(I2,Z,1j),add(I2,X,1j)),add(I2,Z,1j))
out.append("(I+iZ)(I+iX)(I+iZ)=2i*[[1,1],[1,-1]]: "+str(close(H0,[[2j,2j],[2j,-2j]])))
w=1.3-0.4j;eta=cmath.sqrt(w)
out.append("w^{bd}=eta^b eta^d eta^-(b xor d): "+str(all(abs(w**(b*d)-eta**b*eta**d*eta**(-(b^d)))<1e-12 for b in(0,1) for d in(0,1))))
n=5;l=math.ceil(math.log2(n+1));m=2**l;ze=cmath.exp(2j*math.pi/m)
out.append("Fourier filter exact for s=0..n: "+str(all(abs(sum(ze**(u*(s-1)) for u in range(m))-(m if s==1 else 0))<1e-9 for s in range(n+1))))
def rnd(): return G(F(random.randint(-6,6),random.randint(1,5)),F(random.randint(-3,3),random.randint(1,4)))
def zsum(R,C,k,h,flip_pairs=False,Hs=None,Vs=None):
    H=Hs or [[rnd() for c in range(C-1)] for r in range(R)]
    V=Vs or [[rnd() for c in range(C)] for r in range(R-1)]
    return H,V
res=[]
for (R,C) in [(3,4),(4,4),(4,2),(3,3),(3,5)]:
  for k in range(R):
    H=[[rnd() for c in range(C-1)] for r in range(R)];V=[[rnd() for c in range(C)] for r in range(R-1)]
    fld=[[G(-1) if r==k else G(1) for c in range(C)] for r in range(R)]
    z=brute(H,V,fld,R,C)
    if C%2==1: res.append(("odd",R,C,k,z==G(0)))
    else:
        H2=[row[:] for row in H]
        for c in range(0,C,2): H2[k][c]=H2[k][c]*G(-1)
        z0=brute(H2,V,[[G(1)]*C for _ in range(R)],R,C)
        res.append(("even",R,C,k,z==z0))
out.append("h=-1 identities (even width: field absorbed by negating paired row bonds; odd: 0): all "+str(all(r[-1] for r in res))+f" over {len(res)} cases")
res=[]
for (R,C) in [(3,3),(4,3)]:
  for k in range(R):
    H=[[rnd() for c in range(C-1)] for r in range(R)];V=[[rnd() for c in range(C)] for r in range(R-1)]
    z=brute(H,V,[[G(0) if r==k else G(1) for c in range(C)] for r in range(R)],R,C)
    H2=[row[:] for row in H]
    for c in range(C-1): H2[k][c]=G(0)
    z0=brute(H2,V,[[G(1)]*C for _ in range(R)],R,C)   # zero field, row forced equal
    res.append(z*G(2)==z0)
out.append("h=0 pinned-row = half of zero-field with row-equality: "+str(all(res)))
open("output/challenge_checks.txt","w").write("\n".join(out)+"\n"); print("\n".join(out))
