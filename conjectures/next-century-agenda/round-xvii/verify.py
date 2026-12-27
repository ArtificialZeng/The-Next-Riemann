#!/usr/bin/env python3
"""Round XVII exact algebraic checks plus rigorous continuum CH certificate.
Not a proof of BSP as a general universal conjecture."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
from math import factorial,comb
from random import Random
from ch_certificate import run as ch_run
checks=0
def check(b):
    global checks
    assert b
    checks+=1
def pairs(n):return list(combinations(range(n),2))
def wedge(A,B):
    if set(A)&set(B):return None
    return tuple(sorted(A+B)),(-1)**sum(x>y for x in A for y in B)
def dfmul(R,S):
    C=defaultdict(F)
    for (a,b),v in R.items():
        if not v:continue
        for (c,d),w in S.items():
            if not w:continue
            ac=wedge(a,c);bd=wedge(b,d)
            if ac and bd:C[ac[0],bd[0]]+=v*w*ac[1]*bd[1]
    return {k:v for k,v in C.items() if v}
def trace(R):return sum(v for (a,b),v in R.items() if a==b)
def dfpow(R,j):
    A={((),()):F(1)}
    for k in range(j):A=dfmul(A,R)
    return A
E=[(i,3) for i in range(3)]+[(i,4) for i in range(3)]
def mat(a,b):return {(a,b):1,(b,a):-1}
def mm(A,B):
    C=defaultdict(int)
    for (i,j),v in A.items():
        for (k,l),w in B.items():
            if j==k:C[i,l]+=v*w
    return C
def bracket(a,b):
    A=mm(mat(*a),mat(*b));B=mm(mat(*b),mat(*a))
    return {k:A.get(k,0)-B.get(k,0) for k in A.keys()|B.keys()}
def inn(A,B):return F(sum(v*B.get(x,0) for x,v in A.items()),2)
def J(a,b):
    if a<3 and b==a+3:return 1
    if a>=3 and b==a-3:return -1
    return 0
def ident(n):return {(a,a):F(1) for a in pairs(n)}
P=pairs(6);I={(a,b):int(a==b) for a in P for b in P}
CP={(a,b):I[a,b]+2*J(*a)*J(*b)+J(a[0],b[0])*J(a[1],b[1])-J(a[0],b[1])*J(a[1],b[0]) for a in P for b in P}
G={(a,b):inn(bracket(E[a[0]],E[a[1]]),bracket(E[b[0]],E[b[1]])) for a in P for b in P}
def entry(R,a,b,c,d):
    if a==b or c==d:return 0
    return (-1)**((a>b)+(c>d))*R.get((tuple(sorted((a,b))),tuple(sorted((c,d)))),0)
start=checks
for R in (I,CP,G):
    for a,b,c,d in product(range(6),repeat=4):
        check(entry(R,a,b,c,d)+entry(R,b,c,a,d)+entry(R,c,a,b,d)==0)
        check(entry(R,a,b,c,d)==entry(R,c,d,a,b))
for n in range(2,9):
    for j in range(n//2+1):
        if j<=3:
            check(2**j*trace(dfpow(ident(n),j))==factorial(n)//factorial(n-2*j))
for a in [F(k,10) for k in range(11)]:
    R={k:I[k]-a*CP[k]+3*a*G[k] for k in I}
    check(trace(dfpow(R,3))==18*(5+3*a+12*a*a-28*a**3))
a=F(9,10);bad={k:I[k]-a*CP[k]+3*a*G[k] for k in I}
check(trace(dfpow(bad,3))==F(-6732,125))
for n,expected in ((7,F(5222792637,100000000)),(8,F(632478231,12500000))):
    PP=pairs(n);R={(a,b):-bad.get((a,b),0)-F(1,1000)*int(a==b) for a in PP for b in PP}
    check(trace(dfpow(R,3))==expected)
    check(-F(8,6)*expected<0)
print("Curvature double form, Bianchi, normalization, Geroch rational signs:",checks-start)
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def expand(n,g):
    b=[0]*(n+1)
    for j,v in enumerate(g):
        for k in range(j,n-j+1):b[k]+=v*comb(n-2*j,k-j)
    return b
def gamma(n,b):
    g=[]
    for j in range(n//2+1):
        g.append(b[j]-sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
    return g
def choose(n,k):return comb(n,k) if 0<=k<=n else 0
def dd(x,v):
    v=list(v)
    for j in range(1,len(x)):
        v=[(v[i+1]-v[i])/(x[i+j]-x[i]) for i in range(len(v)-1)]
    return v[0]
start=checks
# CH primitive multiplicity, compact Weyl dimension, Casimir differences,
# gamma expansion and exact Newton transform.
rng=Random(1717)
for m in range(2,35):
    r=m-1
    for l in range(m):
        dims=0
        for a in range(l+1):
            b=l-a
            w=[1]*a+[0]*(r-l)+[-1]*b
            dim=F(1)
            for i in range(r):
                for j in range(i+1,r):dim*=F(w[i]-w[j]+j-i,j-i)
            d=choose(r,a)*choose(r,b)-choose(r,a-1)*choose(r,b-1)
            q=a-b
            check(dim==d)
            check(d==F(m-l,m)*comb(m,a)*comb(m,b))
            dims+=d
            rho=[F(m-2*i,2) for i in range(1,m)]
            check(q*q+2*sum((x+v)**2-v*v for x,v in zip(w,rho))==2*m*l-l*l)
            roots=[m+q-2*i+2*w[i-1] for i in range(1,m)]
            check(sorted(roots)==sorted(v for v in (m+q-2*h for h in range(m+1)) if abs(v)!=m-l))
        D=choose(2*m-2,l)-choose(2*m-2,l-2)
        check(dims==D)
        P=[0]*l+mul([1,2,1],[int(k%2==0) for k in range(2*(r-l)+1)])
        P=P+[0]*(2*m+1-len(P))
        g=gamma(2*m,P)
        check(g==[0]*l+[(-1)**(j-l)*comb(2*m-1-j-l,j-l) for j in range(l,m)]+[0])
    X=[l*(2*m-l) for l in range(m)]
    K=[F(rng.randint(-100,100),rng.randint(1,50)) for l in X]
    V=[K[l]/(choose(2*m-2,l)-choose(2*m-2,l-2)) for l in range(m)]
    for j in range(m):
        direct=sum((-1)**(j-l)*comb(2*m-1-j-l,j-l)*K[l] for l in range(j+1))
        check(direct==F(factorial(2*m-1),factorial(2*m-1-2*j))*dd(X[:j+1],V[:j+1]))
        # product of initial-node polynomial times geometric exponential values
        for i in range(j+1):
            exp=[F(3,2)**x for x in X[:j+1]]
            prodvals=[F(1) for x in X[:j+1]]
            for k,x in enumerate(X[:j+1]):
                for h in range(i):prodvals[k]*=x-X[h]
            check(dd(X[:j+1],[u*v for u,v in zip(exp,prodvals)])==dd(X[i:j+1],exp[i:j+1]))
# SL3 minimal finite character group
chars=[0,0,1,2,3];polys=[[0]*6 for c in range(4)]
for mask in range(32):
    c=0;k=0
    for i,a in enumerate(chars):
        if mask>>i&1:c^=a;k+=1
    polys[c][k]+=1
check(gamma(5,polys[0])==[1,-3,0])
for c in range(1,4):check(gamma(5,polys[c])==[0,1,0])
weights=[-2,-1,0,1,2];polys={w:[0]*6 for w in range(-3,4)}
for mask in range(32):
    w=sum(a for i,a in enumerate(weights) if mask>>i&1);k=mask.bit_count()
    polys[w][k]+=1
check(gamma(5,polys[2])==[0,1,-2])
check(gamma(5,polys[3])==[0,0,1])
print("CH branching/Casimir/Newton and SL3 multiplicities:",checks-start)
# Exact certified continuum sign checks and infinite tail in ch_certificate.py
n,_=ch_run(50);checks+=n
start=checks
# Gal link transform, directly compare f((y−1)/2) with gamma basis identity
for n in range(2,27):
    for k in range(8):
        g=[rng.randint(-5,10) for j in range(n//2+1)]
        h=expand(n,g)
        f=[sum(h[i]*comb(n-i,a-i) for i in range(a+1)) for a in range(n+1)]
        yy=[sum(F(f[i]*comb(i,k)*(-1)**(i-k),2**i) for i in range(k,n+1)) for k in range(n+1)]
        T=[]
        for j in range(n//2+1):
            s=sum(2**(n-2*h)*comb(h,j)*g[h] for h in range(j,n//2+1))
            T.append(s)
            check(s==(-1)**j*2**n*yy[n-2*j])
        for j in range(n//2+1):
            check(F(sum((-1)**(i-j)*comb(i,j)*T[i] for i in range(j,n//2+1)),2**(n-2*j))==g[j])
check(mul([1,1],[1,6])==[1,7,6])
check(mul([1,2],[1,3])==[1,5,6])
check(F(1*6,16)==F(2*3,16))
check([sum(2**(6-2*h)*comb(h,j)*g for h,g in enumerate([1,1,-1,3]) if h>=j) for j in range(4)]==[79,17,5,3])
# Low-dimensional positivity inequalities
for n in (6,7,8):
    for b2,b3,b4 in product(range(6),repeat=3):
        b=[0,0,b2,b3,b2,0,0] if n==6 else ([0,0,b2,b3,b3,b2,0,0] if n==7 else [0,0,b2,b3,b4,b3,b2,0,0])
        expected=[0,0,b2,b3-(n-4)*b2]+([b4-2*b3+2*b2] if n==8 else [])
        check(gamma(n,b)==expected)
print("Gal link reconstruction and BSP low-dimensional coefficients:",checks-start)
print("TOTAL EXACT ASSERTIONS (including certified CH coefficient signs):",checks)
