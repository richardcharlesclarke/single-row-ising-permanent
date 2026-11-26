"""Closed form C_{n,2} from normalisation.md (table of operations), evaluated mod p. Written from the text, not from the authors' check script."""
import math,sys
def C(n,P,Z8):
    ell=math.ceil(math.log2(n+1)); m=2**ell; M=n*n; B=M+2*n*ell
    Pn=2*M*ell; S=2*M*ell*(3*M+2*n*ell-3); t=2*B+7*M+2*n*(ell+1)+47*Pn+16*S
    inv=lambda a:pow(a%P,-1,P)
    zeta_2m=pow(Z8,8//(2*m),P)          # primitive 2m-th root: needs 2m | 8
    I=pow(Z8,2,P); LH=(-72*inv(11))%P
    res=2*pow(m,2*n,P)%P*pow(4*I%P,M,P)%P*pow(448*inv(9)%P,t+1,P)%P*pow(8,2*S,P)%P
    for k in range(ell):
        eta=pow(zeta_2m,2**k,P)         # exp(pi i 2^k/m)
        assert (1+eta)%P
        v=(2*I)%P if k==ell-1 else 2*inv(1+pow(eta,-2,P))%P
        g=4096*pow(LH,6,P)*eta%P*inv(pow(1+eta,3,P))%P
        res=res*pow(v,2*n,P)%P*pow(g,2*M,P)%P
    return res,dict(ell=ell,t=t,S=S)
if __name__=="__main__":
    for P,Z8 in ((257,64),(65537,4096)):
        for n in (1,2):
            print(P,n,C(n,P,Z8))
    # also compare closed form n=2 against the paper's quoted factorised value
    P,Z8=65537,4096
    s2=(Z8+pow(Z8,-1,P))%P
    q=pow(2,33137,P)*pow(7,5169,P)%P*pow(pow(3,10146,P)*pow(11,96,P)*pow(2+s2,12,P)%P,-1,P)%P
    print("quoted factorised C_{2,2} mod 65537:",q)
