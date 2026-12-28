#!/usr/bin/env python3
"""Finite exact supporting checks, not a proof of an open conjecture."""
from fractions import Fraction as F
from math import gcd, lcm
from collections import Counter
from itertools import product
C = Counter()
def check(key, condition):
    assert condition, key
    C[key] += 1

def primes(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
def vp(x,p):
    x=F(x)
    if not x: return None
    def val(n):
        a=0
        while n%p==0: a+=1; n//=p
        return a
    return val(abs(x.numerator))-val(x.denominator)

# Actual rational escape: check first step and next-step exact exponents.
for d in (2,4,6,8):
    r=F(1,8)
    check("stable disk image",d*r**d*(1+r**d)**(d-1)<r)
    check("stable disk derivative",d*d*r**(d-1)*(1+r**d)**(d-1)<1)
    D=d*3**(d-1)
    for b in range(2,41):
        for a in range(1,b):
            if gcd(a,b)!=1: continue
            c=F(a,b)-1
            check("real orbit invariant interval",c+abs(c)**d<=0 and c>=-1)
            N=0
            while D**(N+1)*a<=b: N+=1
            check("arch orbit comparison envelope",F(a,b)*(D**N-1)/(D-1)<=1)
            for p in primes(b):
                if b%p: continue
                B=vp(b,p)
                check("denominator valuations",vp(c,p)==-B)
                R=F(B,d)
                for k in range(-3,4):
                    x=F(p)**k
                    y=x**d+c
                    # k here is exponent of p, so convert to log-radius -k:
                    radius=-k
                    if radius<R:
                        check("local escape inside",vp(y,p)==-B)
                        G=R
                    elif radius>R:
                        check("local escape outside",vp(y,p)==d*k)
                        G=F(radius)
                    else: G=F(0) # conservative lower bound
                    check("pointwise sum floor",max(0,radius)+G>=R)

# Equal-radius intermediate-scale global minimizers, actual rational arithmetic.
for d in (2,4,6):
    for p in (3,5,7,11,13):
        for m in range(1,5):
            x=-F(1,p**m)
            c=x-x**d
            for k in range(m+1,d*m+1):
                cp=c-F(1,p**k)
                check("equal-radius denominators",vp(c,p)==vp(cp,p)==-d*m)
                check("equal-radius displacement",vp(c-cp,p)==-k)
                check("rational fixed minimizer",x**d+c==x and vp(x**d+cp,p)==-k)
                check("bounded arch orbits", -1<=cp<x<0 and cp+abs(cp)**d<=0)
                for j in range(-m-2,-m+3):
                    z=F(p)**j
                    if -j==m:
                        check("first-image ultrametric wall",min(vp(z**d+c,p),vp(z**d+cp,p))<=-k)
                    else:
                        check("equal-radius outside shell",vp(z**d+c,p)==vp(z**d+cp,p)==min(d*j,-d*m))

# Cyclic dynamics, quotient return holonomy, and actual field fixed points.
def ord_mod(x,p):
    assert x % p
    y=x%p; k=1
    while y!=1: y=y*x%p;k+=1
    return k
def it(fun,x,n):
    for _ in range(n): x=fun(x)
    return x
def period(fun,x,p):
    y=fun(x)
    for k in range(1,p+1):
        if y==x: return k
        y=fun(y)
    return None
for p in primes(43):
    if p==2: continue
    for d in range(3,min(p+2,9)):
        m=d-1
        if (p-1)%m: continue
        roots=[z for z in range(1,p) if pow(z,m,p)==1]
        assert len(roots)==m
        for a in range(p):
            f=lambda z:(pow(z,d,p)+a*z)%p
            B=lambda w:w*pow(w+a,m,p)%p
            for z in range(1,p):
                w=pow(z,m,p)
                ell=period(B,w,p)
                if ell is not None:
                    eta=1; v=w
                    for _ in range(ell):
                        eta=eta*(v+a)%p; v=B(v)
                    check("quotient return root of unity",pow(eta,m,p)==1)
                for zeta in roots:
                    g=lambda x:zeta*f(x)%p
                    check("cyclic quotient",pow(g(z),m,p)==B(w))
                    check("common iterate",it(g,z,m)==it(f,z,m))
                    if ell is not None:
                        k=ord_mod(eta*pow(zeta,ell,p)%p,p)
                        check("lift period",period(g,z,p)==ell*k)
                check("finite field Frobenius lift",pow(w,(p-1)//m,p)==1)
            # Simultaneously check abstract fiber order including nonsplit fibers.
            for w in range(1,p):
                omega=pow(w,(p-1)//m,p)
                k=ord_mod(omega,p)
                check("Frobenius root order",m%k==0)
                check("Frobenius splitting iff mth power", (k==1)==any(pow(z,m,p)==w for z in range(1,p)))
    for b in range(2,7):
        a=1-b*b
        f=lambda z:(z**3+a*z)%p
        g=lambda z:-f(z)%p
        if b%p and (b*b-2)%p:
            n1=1+sum(f(z)==z for z in range(p))
            n2=1+sum(g(z)==z for z in range(p))
            leg=1 if pow((b*b-2)%p,(p-1)//2,p)==1 else -1
            check("Frobenius fixed counts",(n1,n2)==(4,3+leg))
for d in range(3,22,2):
    m=d-1
    for b in range(2,30):
        check("rational fixed-point obstruction",(b-1)**m<b**m-2<b**m)
        a=1-b**m
        check("rational fixed point switched",b**d+a*b==b and -(b**d+a*b)==-b)

# Root-of-unity transfer: exact cyclic-group exponential exponents and counts.
for q in range(2,31):
    for D in (-5,-3,-2,2,3,5):
        for j in range(q):
            for n in (1,2,3):
                S=sum(D**i for i in range(n))
                cnt=sum((pow(D,n)*x+j*S-x)%q==0 for x in range(q))
                g=gcd(q,D**n-1)
                check("root-unity count",cnt==(g if j*S%g==0 else 0))
                for x in (0,1,q-1):
                    check("signed power transfer",it(lambda u:(D*u+j)%q,x,n)==(D**n*x+j*S)%q)
# Energy product formula: exponents of the arch and nonarch radii.
for a in range(1,31):
    for b in range(1,31):
        z=F(a,b); A=z.numerator; B=z.denominator
        fac=1
        for p in primes(30): fac*=p**abs(vp(z,p))
        check("power radius energy",F(fac)*max(z,1/z)==max(A,B)**2)
# Lattes branch permutations, and signed Chebyshev transfer.
for m in range(3,30,2):
    for T in product(range(2),repeat=2):
        pts=list(product(range(2),repeat=2))
        f=lambda x:tuple((m*z+t)%2 for z,t in zip(x,T))
        check("Lattes involutive branch",all(f(f(x))==x for x in pts))
        check("Lattes fixed branch",sum(f(x)==x for x in pts)==(4 if T==(0,0) else 0))
def cheb(d,x):
    v,w=2,x
    for _ in range(d): v,w=w,x*w-v
    return v
for d in range(1,20):
    for z in map(F,range(1,7)):
        check("Chebyshev quotient",cheb(d,z+1/z)==z**d+z**(-d))

# Exact cycle Gram positive definiteness and sign-switching obstruction.
def ldl_positive(A):
    A=[list(map(F,row)) for row in A]
    n=len(A)
    for k in range(n):
        if A[k][k]<=0: return False
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]-=A[i][k]*A[k][j]/A[k][k]
    return True
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def tracecycle(vs):
    a=F(1)
    for i,v in enumerate(vs):
        a*=F(dot(v,vs[(i+1)%len(vs)]),dot(v,v))
    return a
for m in range(3,11):
    for t in (F(1,7),F(1,3),F(49,100)):
        A=[[F(i==j) for j in range(m)] for i in range(m)]
        B=[row[:] for row in A]
        for i in range(m):
            j=(i+1)%m
            A[i][j]=A[j][i]=t
            B[i][j]=B[j][i]=(-t if i==m-1 else t)
        check("cycle positive Gram",ldl_positive(A) and ldl_positive(B))
        for mask in range(1,(1<<m)-1):
            I=[i for i in range(m) if mask>>i&1]
            s={}
            for root in I:
                if root in s: continue
                s[root]=1; stack=[root]
                while stack:
                    i=stack.pop()
                    for j in I:
                        if i==j or not A[i][j] or j in s: continue
                        s[j]=s[i]*B[i][j]/A[i][j];stack.append(j)
            check("all proper spherical systems",all(A[i][j]==s[i]*s[j]*B[i][j] for i in I for j in I))
        P=F(1); Q=F(1)
        for i in range(m): P*=A[i][(i+1)%m];Q*=B[i][(i+1)%m]
        check("cycle trace separation",P-Q==2*t**m)
        check("cycle boundary alpha",2*t**m<F(1,2)**(m-1))
a,b,c,d=(1,0,0),(1,1,0),(1,1,3),(1,-3,1)
for u in (a,b):
    sign=1 if dot(u,c)==dot(u,d) else -1
    sd=tuple(sign*x for x in d)
    C1=[u,c,cross(u,c)];C2=[u,sd,cross(u,sd)]
    check("rational conjugator identical Gram",all(dot(C1[i],C1[j])==dot(C2[i],C2[j]) for i in range(3) for j in range(3)))
check("rational triple period",tracecycle([a,b,c])==F(1,11) and tracecycle([a,b,d])==-F(1,11))

# Enumeration of actual determinant-one group SL2(F5).
G=[x for x in product(range(5),repeat=4) if (x[0]*x[3]-x[1]*x[2])%5==1]
idx={x:i for i,x in enumerate(G)}
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
T=[[idx[mul(x,y)] for y in G] for x in G]
e=idx[(1,0,0,1)]; gen=[idx[(0,4,1,0)],idx[(1,1,0,1)]]
order=[e];parent={e:None}
for x in order:
    for j,g in enumerate(gen):
        y=T[x][g]
        if y not in parent: parent[y]=(x,j);order.append(y)
check("binary icosahedral generation",len(order)==120)
ends=autos=0
for h in product(range(120),repeat=2):
    image=[-1]*120;image[e]=e
    for x in order[1:]:
        y,j=parent[x];image[x]=T[image[y]][h[j]]
    valid=all(image[T[x][g]]==T[image[x]][h[j]] for x in order for j,g in enumerate(gen))
    if valid:
        ends+=1;autos+=len(set(image))==120
check("exact endomorphism enumeration",ends==121 and autos==120)
for r in range(1,51):
    for t in range(1,r+1):
        m=2;d0=0;di=2*(r-t)
        b1=(r-1)*m+d0-di;b2=2*r*m-2*di
        check("twisted Betti Euler",2*d0-2*b1+b2==2*m)
        check("partial twist exact ranks",(b1,b2)==(2*(t-1),4*t))
    D=120;di=r
    b1=1+D*(r-1)-di; b2=2*D*r-2*di
    check("degree120 cover",b1==119*(r-1) and b2==238*r)
for k in range(5,1000):
    delta={0:4,1:2,2:2,3:3,4:3,5:2,6:2,7:3}[k%8]
    check("abstract stable class ceiling",2*k+delta+1<3*k)
for k,v in sorted(C.items()): print(f"{k}: {v}")
print(f"TOTAL EXACT SUPPORTING ASSERTIONS: {sum(C.values())}")
print("PASS (finite exact checks of supporting identities only)")
