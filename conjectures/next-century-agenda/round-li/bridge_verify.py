from fractions import Fraction as F
from itertools import product
from math import comb

def verify():
    nchecks=0
    def ck(x):
        nonlocal nchecks
        assert x
        nchecks+=1
    # Exact identity for scaled Gaussian plane conjugation and potential expansion.
    for n in range(1,10):
        for r in [F(i,15) for i in range(1,8)]:
            for c,y in product(range(-4,5),repeat=2):
                W=(c+r*r*y)**2/16-r*r*F(n+2,4) if isinstance(c,F) else F(1,16)*(c+r*r*y)**2-r*r*F(n+2,4)
                ck(W==F(c*c,16)+r*r*c*y/8+r**4*y*y/16-r*r*F(n+2,4))
                ck(abs(W)<=F(1,8)*(abs(c)+r*r*abs(y))**2+r*r*F(n+2,4))
    # Clifford link Hardy boundary, negative and zero radial modes (monotonic branch).
    def dim(p,l):
        return comb(p+l,p)-(comb(p+l-2,p) if l>=2 else 0)
    for n in range(2,33):
        ck((F((n-1)**2,4)>=n)==(n>=6))
        if n<6:continue
        for p in range(1,n):
            q=n-p; index=null=0
            for a,b in product(range(5),repeat=2):
                lam=n*(F(a*(a+p-1),p)+F(b*(b+q-1),q)-1)
                ck((lam<n)==((a,b) in ((0,0),(1,0),(0,1))))
                ck((lam==n)==((a,b)==(1,1)))
                d=dim(p,a)*dim(q,b)
                for k in range(4):
                    x=1-2*k
                    on_branch=x>=F(1-n,2)
                    neg=on_branch and lam<x*(x+n-1)
                    zero=on_branch and lam==x*(x+n-1)
                    ck(neg==(((a,b)==(0,0) and k in (0,1)) or ((a,b) in ((1,0),(0,1)) and k==0)))
                    ck(zero==((a,b)==(1,1) and k==0))
                    index+=d*neg; null+=d*zero
            ck(index==n+4);ck(null==(p+1)*(q+1))
    # Actual product flow: derivative of both exact log factors and fixed-mode rate.
    for p,q in product(range(1,13),repeat=2):
        n=p+q;c=F(p,n)
        for i in range(1,8):
            s=c*F(i,8); sp=2*n*(s-c)
            ck(sp*(1/(s-c)-1/s)==2*p/s)
            ck(sp*(1/(s-c)+1/(1-s))==2*q/(1-s))
            ck(p*(1-s)/s+q*s/(1-s)+n==p/s+q/(1-s))
            for l,m in product(range(4),repeat=2):
                a=p-l*(l+p-1);b=q-m*(m+q-1)
                ck(F(a,2*p)*sp*(1/(s-c)-1/s)+F(b,2*q)*sp*(1/(s-c)+1/(1-s))==a/s+b/(1-s))
                ck((a>0)==(l==0));ck((a==0)==(l==1))
            for M in range(12):
                ck(sum(dim(q,j) for j in range(M+1))==comb(M+q,q)+(comb(M+q-1,q) if M else 0))
    return nchecks
