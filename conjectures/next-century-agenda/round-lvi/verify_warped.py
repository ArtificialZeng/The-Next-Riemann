from itertools import combinations,product
from math import factorial,comb
from fractions import Fraction as F
from collections import Counter
def run():
    checks=0
    def ck(ok):
        nonlocal checks
        assert ok;checks+=1
    def pairings(T):
        if not T:
            yield ();return
        a=T[0]
        for i,b in enumerate(T[1:],1):
            for P in pairings(T[1:i]+T[i+1:]):yield ((a,b),)+P
    def factratio(a,b):
        return factorial(a)//factorial(b) if b>=0 else 0
    for m in range(1,12):
        n=m+1
        for j in range(1,n//2+1):
            C=Counter()
            for T in combinations(range(n),2*j):
                for P in pairings(T):C[sum(0 in e for e in P)]+=1
            ck(C[0]*2**j*factorial(j)==factratio(m,m-2*j))
            ck(C[1]*2**j*factorial(j)==2*j*factratio(m,m-2*j+1))
            for A in (-3,F(-1,2),0,2):
                for B in (-2,F(2,3),1):
                    lhs=2**j*factorial(j)*sum(v*A**i*B**(j-i) for i,v in C.items())
                    rhs=factratio(m,m-2*j)*B**j+2*j*factratio(m,m-2*j+1)*A*B**(j-1)
                    ck(lhs==rhs)
            if m>=2*j:
                a=factratio(m,m-2*j);b=factratio(m,m-2*j+1)
                ck(a==b*(m-2*j+1))
                ck(a-F(2*j*b*(m-2*j+1),2*j-1)==-F(a,2*j-1))
    for j in range(1,40):
        for l in range(1,j+1):
            ck(comb(j,l)-F(2*j*comb(j-1,l-1),2*l-1)==-F(comb(j,l),2*l-1))
    def mul(a,b):
        c=Counter()
        for i,x in a.items():
            for j,y in b.items():c[i+j]+=x*y
        return c
    def powp(a,n):
        c={0:F(1)}
        for _ in range(n):c=mul(c,a)
        return c
    f={0:F(2),1:F(1,2),-1:F(1,2)}
    u={1:F(1,2),-1:F(-1,2)}
    f2={1:F(-1,2),-1:F(-1,2)}
    def avg(a,b):
        return (-1)**b*mul(powp(f,a),powp(u,2*b))[0]
    for m in range(2,23):
        for j in range(1,m//2+1):
            a=factratio(m,m-2*j);b=factratio(m,m-2*j+1);val=avg(m-2*j,j)
            ck(val>0)
            ip=(-1)**(j-1)*mul(mul(powp(f,m-2*j+1),f2),powp(u,2*j-2))[0]
            ck(ip==-F(m-2*j+1,2*j-1)*val)
            ck(a*val+2*j*b*ip==-F(a,2*j-1)*val)
            for K in (1,2,5,20):
                lhs=a*sum(comb(j,l)*K**(2*l)*avg(m-2*j,l) for l in range(j+1));ip=F(0)
                for l in range(j):
                    ip+=comb(j-1,l)*K**(2*l+2)*(-1)**l*mul(mul(powp(f,m-2*j+1),f2),powp(u,2*l))[0]
                lhs+=2*j*b*ip
                rhs=a*(avg(m-2*j,0)-sum(F(comb(j,l),2*l-1)*K**(2*l)*avg(m-2*j,l) for l in range(1,j+1)))
                ck(lhs==rhs)
                if K==20:ck(rhs<0)
        if m%2:
            j=(m+1)//2;ck(mul(f2,powp(u,2*j-2))[0]==0)
    ck(-F(2,1)*avg(0,1)==-1)
    def exp(n,g):
        c=Counter()
        for j,v in enumerate(g):
            for k in range(n-2*j+1):c[j+k]+=v*comb(n-2*j,k)
        return c
    for n,m in product(range(1,10),repeat=2):
        g=[(-1)**j*(j+1) for j in range(n//2+1)];h=[(-1)**(j+1)*(j+2) for j in range(m//2+1)]
        gh=mul(dict(enumerate(g)),dict(enumerate(h)));H=[gh[j] for j in range((n+m)//2+1)]
        lhs=mul(exp(n,g),exp(m,h));rhs=exp(n+m,H)
        ck(all(lhs[k]==rhs[k] for k in range(n+m+1)))
        if n%2==0:ck(sum((-1)**k*v for k,v in exp(n,g).items())==(-1)**(n//2)*g[n//2])
    return checks
if __name__=='__main__':print(run())
