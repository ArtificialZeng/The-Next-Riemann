from fractions import Fraction as F
from itertools import product
from math import factorial

def run():
    checks=0
    def ck(x):
        nonlocal checks
        assert x
        checks+=1
    for d,t,A,B in product(range(2,9),[F(-2),F(-1,3),F(0),F(1,7),F(3)],
                           [F(1,3),F(2),F(5,2)],[F(0),F(2,3),F(7)]):
        E=lambda i,j:F(int(i==1 and j==1))
        X=[[A*E(i,j) for j in range(d)]for i in range(d)]
        XV=[[-t*A*E(i,j) for j in range(d)]for i in range(d)]
        VV=[[B*int(i==0 and j==0)+t*t*A*E(i,j) for j in range(d)]for i in range(d)]
        for i,j in product(range(d),repeat=2):
            ck(XV[i][j]==-t*X[i][j])
            ck(VV[i][j]-B*int(i==0 and j==0)==t*t*X[i][j])
        ck(A*(1+t*t*A)-(-t*A)**2==A)
    for d in range(2,101):
        second=F(1,d);fourth=F(3,d*(d+2));cross=F(1,d*(d+2))
        ck(d*fourth+d*(d-1)*cross==1)
        angular=2*second-4*cross
        ck(angular==F(2,d+2))
        for m in range(1,8):
            radial=2**m
            for j in range(m):radial*=d+2*j
            ck(F(1,2)*radial*angular==F(radial,d+2))
        ck(F(1,2)*4*d*(d+2)*angular==4*d)
    ck(F(1,2)*8*factorial(1)==4)
    ck(F(1,2)*4*F(2,5)==F(4,5))
    a,b,c=F(1),F(1,4),F(1,4)
    ck(a*c-b*b==F(3,16))
    M11,M12,M22=2*b,b+c,1+2*c
    ck(M11*M22-M12*M12==F(1,2))
    ck((M11-F(1,4))*(M22-F(1,4))-M12*M12==F(1,16))
    for x,v,p,q in product(range(-5,6),repeat=4):
        Ixxp=-2*p*p;Ixvp=-x*x-x*v-2*p*q;Ivvp=-2*v*v-2*x*v-2*q*q;Hp=-v*v
        left=Hp+a*Ixxp+2*b*Ixvp+c*Ivvp
        right=-(M11*x*x+2*M12*x*v+M22*v*v)-2*(a*p*p+2*b*p*q+c*q*q)
        ck(left==right)
        ck(left<=-F(1,4)*(x*x+v*v))
    return checks
if __name__=='__main__':print(run())
