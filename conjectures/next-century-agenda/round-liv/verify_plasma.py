from fractions import Fraction as F
from math import factorial, comb
from itertools import product

def run():
    nchecks=0
    def check(z):
        nonlocal nchecks
        assert z
        nchecks+=1
    N=36
    def mul(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N)]
    def add(a,b):return [x+y for x,y in zip(a,b)]
    def sub(a,b):return [x-y for x,y in zip(a,b)]
    def scale(a,s):return [x*s for x in a]
    def div(a,b):
        q=[]
        for i in range(N):q.append((a[i]-sum(b[j]*q[i-j]for j in range(1,i+1)))/b[0])
        return q
    one=[F(1)]+[F(0)]*(N-1); x=[F(0),F(1)]+[F(0)]*(N-2)
    r=[F((-1)**i,factorial(i)) for i in range(N)]
    r2=[F((-2)**i,factorial(i)) for i in range(N)]
    a=sub(one,r); b=add(sub(x,one),r)
    D=add(sub(x,scale(one,F(3,2))),sub(scale(r,2),scale(r2,F(1,2))))
    h=div(a,add(one,r)); C=sub(x,scale(h,2))
    check(add(D,scale(mul(a,a),F(1,2)))==b)
    check(D[:4]==[0,0,0,F(1,3)]);check(C[:4]==[0,0,0,F(1,12)])
    for i in range(N-1):
        check((i+1)*D[i+1]==mul(a,a)[i]);check((i+1)*C[i+1]==mul(h,h)[i])
    for j in range(1,21):
        for i in range(1,j+1):
            rr=F(i,j);xx=F(i+j,7)
            check(2*(xx-1+rr)-2*(1-rr)**2/(1+rr)==2*(xx-2*(1-rr)/(1+rr)))
    for m in range(0,21):
        for k in [-5,-2,1,3,7]:
            for q in [F(-3,2),F(0),F(2,3),F(9,4)]:
                for nu in [F(0),F(1,7),F(3,2)]:
                    lhs=-k*q**(m+1)+(m*q**(m-1)*(k-nu*q) if m else 0)
                    rhs=(k*m*q**(m-1) if m else 0)-k*q**(m+1)-nu*m*q**m
                    check(lhs==rhs)
    def plus(z,w):return(z[0]+w[0],z[1]+w[1])
    def times(z,s):return(z[0]*s,z[1]*s)
    def mi(z):return(z[1],-z[0])
    def dot(z,w):return(z[0]*w[0]+z[1]*w[1])
    for M in range(1,13):
        for k in [-4,-2,1,3]:
            for nu in [F(0),F(1,9),F(2,3)]:
                for seed in range(10):
                    v=[(F((m*11+seed*3)%7-3),F((m*5+seed*7)%11-5)) for m in range(M+1)]
                    dv=[]
                    for m in range(M+1):
                        s=plus(times(v[m-1],m) if m else (0,0),v[m+1] if m<M else (0,0))
                        z=plus(times(mi(s),k),times(v[m],-nu*m))
                        if m==1:z=plus(z,times(mi(v[0]),F(1,k)))
                        dv.append(z)
                    lhs=sum(F(2,factorial(m))*dot(v[m],dv[m])for m in range(M+1))+F(2,k*k)*dot(v[0],dv[0])
                    rhs=-2*nu*sum(F(m,factorial(m))*dot(v[m],v[m])for m in range(M+1))
                    check(lhs==rhs)
    for k in range(1,14):
        for l in range(k+1,k+17):
            n=k-l
            for T in [F(1,3),F(5,4),F(2),F(17,3)]:
                tau=F(k,l-k)*T;eta=n*tau
                pre=eta*eta*T+eta*k*T*T+F(k*k,3)*T**3
                post=F(n*n,3)*tau**3
                check(eta==-k*T);check(pre==F(k*k,3)*T**3)
                check(pre+post==F(k*k*l,3*(l-k))*T**3)
            for j in range(2,14):
                for i in range(1,j):
                    r=F(i,j);s=1-F(k,l-k)*(1/r-1)
                    check((s>0)==(r>F(k,l)))
                    if s>0:
                        eta=n*(1-s)
                        check(r*eta+k*(1-r)==0)
                        for lag in [F(1),F(2,3),r]:
                            check(lag*eta+k*(1-lag)==k*(1-lag/r))
    J=[F(1,2**(2*m+1)*factorial(m)*factorial(m+1))for m in range(12)]
    check(J[0]-J[1]==F(7,16))
    for i in range(11):check(J[i+1]<J[i])
    for r in range(1,21):
        d=r+1;M=d+3
        phi={2*j:F((-1)**j*comb(M,j))for j in range(M+1)}
        g={j-d:c*F((-1)**d*factorial(j),factorial(j-d))for j,c in phi.items()if j>=d}
        def integ(P,l=0):return sum(c*F(2,j+l+1)for j,c in P.items()if (j+l)%2==0)
        for l in range(d):check(integ(g,l)==0)
        check(integ(g,d)==factorial(d)*integ(phi)>0)
    for p in product(range(-4,5),repeat=3):
        a=1+sum(i*i for i in p);M=[[a*int(i==j)-p[i]*p[j]for j in range(3)]for i in range(3)]
        d=M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
        check(d==a*a)
    return nchecks
if __name__=='__main__':print(run())
