"""Exact checks (sympy, rational) of the algebra behind the normalisation: echo blocks, Hadamard words, edge identities."""
import sympy as sp
R=sp.Rational; I2=sp.eye(2); X=sp.Matrix([[0,1],[1,0]])
def Rm(a): return I2+a*X
def echo_general(h):
    h=sp.nsimplify(h); s=1+h; D=sp.diag(1,h)
    a2=1-s**2/h; a=sp.sqrt(a2)
    Tp=D*Rm(a); Tm=D*Rm(-a)
    blk=sp.simplify(Tm*Tm*D*Tp*Tp)   # T-^2 D T+^2 (operator composition, later columns on the left)
    return sp.simplify(blk-(h*s**4)*D.inv()).is_zero_matrix
for h in [2,R(1,2),3,-2,R(1,3),R(5,7),sp.I,2+sp.I,sp.Rational(-1,2)]:
    print("echo block = h(1+h)^4 D^-1 at h=",h,":",echo_general(h))
# a=0 case h^2+h+1=0
w=sp.Rational(-1,2)+sp.sqrt(3)*sp.I/2
print("echo at primitive cube root:",echo_general(w))
# frozen h=2 echo
D=sp.diag(1,2); Q=D*Rm(3)*D*Rm(-R(3,4))*D*Rm(R(1,3))
print("Q =",Q.tolist(),"; Q D Q == 448/9 D^-1:",sp.simplify(Q*D*Q-R(448,9)*D.inv()).is_zero_matrix)
# H0 word at h=2 (occupation coordinates)
Do=sp.Matrix([[3,-1],[-1,3]])/2
def dg(a,b): return sp.diag(a,b)
H0=dg(R(2,3),R(1,4))*Do*dg(1,-9)*Do*dg(1,-R(1,2))*Do*dg(1,-R(1,3))
print("h=2 word =",H0.tolist())
print("D in Walsh basis (3I-X)/2 =",((3*I2-X)/2).tolist())
LH=1
for u,v in [(R(2,3),R(1,4)),(1,-9),(1,-R(1,2)),(1,-R(1,3))]:
    LH*=1/((u+v)/2)
print("L_H =",LH)
# general-h Hadamard word from the appendix
def hadamard_general(h):
    h=sp.nsimplify(h); c=(1-h)/(1+h); s0=(1+h)/2
    us=sp.solve(2*c**2*(1+sp.Symbol('u'))**2+(1-c**2)**2*sp.Symbol('u'),sp.Symbol('u'))
    ok=[]
    for u in us:
        M=sp.Matrix([[1,c],[c,1]]); G=sp.simplify(M*sp.diag(1,u)*M)
        L=sp.diag(1/G[0,0],1/G[1,0]); V=sp.diag(1,G[0,0]/G[0,1])
        Do=s0*M
        W=sp.simplify(L/s0**2*Do*sp.diag(1,u)*Do*V)
        ok.append(sp.simplify(W-sp.Matrix([[1,1],[1,-1]])).is_zero_matrix)
    return ok
for h in [2,3,R(1,2),sp.I,-2,w]:
    print("general Hadamard word equals H0 at h=",h,":",hadamard_general(h))
# edge identities
print("R(i)^2 = 2iX:",sp.simplify(Rm(sp.I)**2-2*sp.I*X).is_zero_matrix)
print("(2i)^2 = -4 :",(2*sp.I)**2)
# (I+iZ)(I+iX)(I+iZ)/(2i) = H0, sandwich 2 diag(1,x)
Z=sp.diag(1,-1); x=sp.Symbol('x')
H=((I2+sp.I*Z)*(I2+sp.I*X)*(I2+sp.I*Z))/(2*sp.I)
print("logical H0:",H.tolist())
Xbond=((1+x)*I2+(1-x)*X)/2
print("H0 Xbond H0 =",sp.simplify(H*Xbond*H).tolist())
