#!/usr/bin/env python3
"""Exact finite algebraic checks. Does not prove any conjecture or geometric theorem."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, gcd, prod
from random import Random
from collections import deque

checks=0
def check(test):
    global checks
    assert test
    checks+=1

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]

def trim(a,p):
    a=[x%p for x in a]
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def mul(a,b,p=None):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim(c,p) if p is not None else c
def rem(a,b,p):
    a=trim(a,p);b=trim(b,p)
    while a!=[0] and len(a)>=len(b):
        j=len(a)-len(b);q=a[-1]*pow(b[-1],-1,p)%p
        for i,x in enumerate(b):a[i+j]=(a[i+j]-q*x)%p
        a=trim(a,p)
    return a
def pgcd(a,b,p):
    while b!=[0]:a,b=b,rem(a,b,p)
    return a
def ppow(a,k,b,p):
    c=[1]
    while k:
        if k&1:c=rem(mul(c,a,p),b,p)
        a=rem(mul(a,a,p),b,p);k//=2
    return c
def irreducible(a,p):
    d=len(a)-1
    x=[0,1]
    b=x
    for i in range(1,d+1):
        b=ppow(b,p,a,p)
        if i<=d//2:
            diff=b+[0]*max(0,2-len(b));diff[1]-=1
            if len(pgcd(a,trim(diff,p),p))!=1:return False
    return b==x
rng=Random(1616)
def irr(p,d):
    if d==1:return [0,1]
    while True:
        a=[rng.randrange(p) for _ in range(d)]+[1]
        if irreducible(a,p):return a
def roots(a,p):
    return [x for x in range(p) if sum(c*pow(x,j,p) for j,c in enumerate(a))%p==0]
def crt(rs):
    z,M=0,1
    for p,a in rs:
        z+=M*((a-z)*pow(M,-1,p)%p);M*=p
    return z,M

start=checks
for d in range(2,7):
    for y in (19,31,43):
        for mode in ("split","inert"):
            conditions=[(4,[2]+[0]*(d-1)+[1])]
            targets={2:1}
            for p in primes(y):
                if p==2:continue
                if p<=d:a=[0]*d+[1];r=1
                elif d==2:
                    # no unnecessary moving lower-order coefficient
                    c=p-1 if mode=="split" else next(c for c in range(1,p) if pow(-c%p,(p-1)//2,p)==p-1)
                    a=[c,0,1];r=2 if mode=="split" else 0
                elif p in (11,13,17):
                    degrees={11:d,13:d-1,17:2}
                    h=degrees[p];a=irr(p,h)
                    for j in range(d-h):a=mul(a,[-j,1],p)
                    r=d-h
                elif mode=="split":
                    a=[1]
                    for j in range(d):a=mul(a,[-j,1],p)
                    r=d
                else:a=irr(p,d);r=0
                check(len(roots(a,p))==r)
                if p>d and mode=="inert" and p not in (11,13,17) and d>2:check(irreducible(a,p))
                conditions.append((p,a));targets[p]=r
            cs=[]
            for j in range(d):
                a,M=crt([(p,a[j]%p) for p,a in conditions]);cs.append(a+M if d>2 or j==0 else 0)
            cs.append(1)
            check(cs[0]%4==2 and all(c%2==0 for c in cs[:-1]))
            check(max(cs)<2*M)
            # polynomial-height model at an exact sufficiently large X
            X=max(M**8,2**(16*y))
            check(2*M<X)
            for p,r in targets.items():
                check(len(roots(cs,p))==r)
                check(r<p)
                check(all(c%p==a[j]%p for p0,a in conditions if p0==p for j,c in enumerate(cs)) if p!=2 else cs[0]%4==2)
            # Exact local survival count in a deliberately bounded CRT block.
            S=[p for p in targets if p<=7];D=prod(S)
            pred=prod(p-targets[p] for p in S)
            actual=sum(all(x%p not in roots(cs,p) for p in S) for x in range(D))
            check(pred==actual)
            for off in (0,3,11,31):
                L=3*D+off
                got=sum(all(x%p not in roots(cs,p) for p in S) for x in range(off,off+L))
                check(abs(F(got)-F(L*pred,D))<=prod(1+targets[p] for p in S))
print("CRT max/min splitting, admissibility, roots and survival:",checks-start)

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
def dd(xs,ys):
    ys=list(ys)
    for j in range(1,len(xs)):
        ys=[(ys[i+1]-ys[i])/(xs[i+j]-xs[i]) for i in range(len(ys)-1)]
    return ys[0]
start=checks
for n in range(1,33):
    for it in range(12):
        g=[rng.randint(-4,8) for _ in range(n//2+1)]
        b=expand(n,g)
        check(b==b[::-1]);check(gamma(n,b)==g)
        x=[k*(n-k) for k in range(n//2+1)]
        f=[F(b[k],comb(n,k)) for k in range(n//2+1)]
        for j in range(len(g)):
            check(dd(x[:j+1],f[:j+1])==F(g[j],factorial(n)//factorial(n-2*j)))
        if n%2==0:check(sum((-1)**k*v for k,v in enumerate(b))==(-1)**(n//2)*g[-1])
        ng=[abs(t) for t in g];bn=expand(n,ng);tot=sum(bn)
        if tot:
            check(sum(F(k,n or 1)*v for k,v in enumerate(bn))==F(tot,2))
            check(sum(v*(2*k-n)**2 for k,v in enumerate(bn))==sum(v*2**(n-2*j)*(n-2*j) for j,v in enumerate(ng)))
            check(sum(v*(2*k-n)**2 for k,v in enumerate(bn))<=n*tot)
        n2=rng.randint(1,16);g2=[rng.randint(0,7) for _ in range(n2//2+1)]
        check(expand(n+n2,mul(g,g2))==mul(b,expand(n2,g2)))
# Exact rational pointwise hyperbolic integrand: e^(s x)=base^x at integer nodes.
for n in range(2,33):
    N=n-1;rho2=F(N*N,4)
    xs=[k*(N-k) for k in range(N//2+1)]
    for r2,base in product((F(1,13),F(1,2),F(1),F(13),F(97,3)),(F(11,10),F(3,2),F(2))):
        fs=[base**x/(r2+rho2-x) for x in xs]
        b=[comb(N,k)*fs[min(k,N-k)] for k in range(N+1)]
        g=gamma(N,b)
        check(all(t>0 for t in g))
        for j,v in enumerate(g):
            check(v==dd(xs[:j+1],fs[:j+1])*(factorial(N)//factorial(N-2*j)))
        # Supersymmetric exact/coexact pairing multiplies by (1+z).
        q=mul(b,[1,1]);gn=gamma(n,q)
        check(gn[:len(g)]==g);check(all(t==0 for t in gn[len(g):]))
# Explicit H^5 trace relation as polynomial in a rational heat moment and e^-s.
for q,t in product((F(1,10),F(1,2),F(3),F(10)),(F(1,10),F(1,2),F(9,10))):
    c0=t**4*(3*q*q+q);c1=4*t*(3*q*q+4*q);c2=6*(3*q*q+5*q+4)
    g=gamma(5,mul([c0,c1,c2,c1,c0],[1,1]))
    check(g==[c0,c1-4*c0,c2-2*c1+2*c0])
# Eulerian A7 and exact proposed doubling profile for many parameter choices.
A=[1]
for n in range(2,8):
    A=[(k+1)*(A[k] if k<len(A) else 0)+(n-k)*(A[k-1] if k else 0) for k in range(n)]
check(sum((-1)**k*v for k,v in enumerate(A))==-272)
for m,c,b,e in product(range(1,5),range(1,5),range(1,5),range(4)):
    u=b*b+e
    n=4*m+2;g=[0]*(n//2+1);g[2*m]=2*u;g[2*m+1]=2*c*c
    B=expand(n,g)
    check(B[2*m]==2*u and B[2*m+1]==4*u+2*c*c and B[2*m+2]==2*u)
    check(sum((-1)**i*v for i,v in enumerate(B))==-2*c*c)
    for r in range(1,5):
        bp=[1]
        for j in range(r):bp=mul(bp,B)
        gp=gamma(n*r,bp)
        check(gp==[0]*(2*m*r)+[comb(r,j)*(2*u)**(r-j)*(2*c*c)**j for j in range(r+1)])
# Flat quotient ordinary obstruction.
check(gamma(3,[1,0,0,1])==[1,-3])
print("Gamma/Newton transform, product, moments, hyperbolic integrands, doubling:",checks-start)

# K3 rational Mukai bilinear form and explicit unipotent
start=checks
def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
B=[[F(-12*(-1)**i,comb(4,i)) if i+j==4 else F(0) for j in range(5)] for i in range(5)]
T=[[comb(j,i) if i<=j else 0 for j in range(5)] for i in range(5)]
check(matmul(matmul(list(zip(*T)),B),T)==B)
N=[[T[i][j]-int(i==j) for j in range(5)] for i in range(5)]
P=N
for i in range(2,6):
    P=matmul(P,N)
    check(any(x for row in P for x in row)==(i<5))
check(B[2][2]==-2)
print("K3 Sym^4 bilinear isometry and nilpotence:",checks-start)

# Exact two-qubit pure stabilizer calibrations. Gaussian-integer amplitudes;
# every canonical nonzero amplitude is in {±1,±i}; only integer arithmetic here.
start=checks
def canonical(v):
    a=next(x for x in v if x)
    z=[w*a.conjugate() for w in v]
    den=int((a*a.conjugate()).real)
    assert all(int(w.real)%den==0 and int(w.imag)%den==0 for w in z)
    return tuple(complex(int(w.real)//den,int(w.imag)//den) for w in z)
def H(v,k):
    return canonical([v[i^ (1<<k)] + v[i] if not (i>>k&1) else v[i^(1<<k)]-v[i] for i in range(4)])
def S(v,k):
    return canonical([a*(1j if i>>k&1 else 1) for i,a in enumerate(v)])
def CX(v,k,j):
    return canonical([v[i^((1<<j) if i>>k&1 else 0)] for i in range(4)])
states={(1+0j,0j,0j,0j)};todo=deque(states)
while todo:
    v=todo.popleft()
    for w in (H(v,0),H(v,1),S(v,0),S(v,1),CX(v,0,1),CX(v,1,0)):
        if w not in states:states.add(w);todo.append(w)
check(len(states)==60)
def paul(v,w):
    out=[0j]*4
    for i,z in enumerate(v):
        j=i;phase=1
        for k,p in enumerate(w):
            if p=="X":j^=1<<k
            elif p=="Y":j^=1<<k;phase*=(-1j if i>>k&1 else 1j)
            elif p=="Z":phase*=(-1 if i>>k&1 else 1)
        out[j]+=z*phase
    return out
def ip(v,w):
    return sum(x.conjugate()*y for x,y in zip(v,w))
ps=list(product("IXYZ",repeat=2))[1:]
for v in states:
    for p in ps:
        w=paul(v,p)
        if ip(v,w)==0:
            for phase in (1,-1,1j,-1j):
                check(canonical([a+phase*b for a,b in zip(v,w)]) in states)
# test exact optimal stabilizer variances for bounded local sums of Pauli projectors
for inds in list(combinations(ps,2))+list(combinations(ps,3))[::4]:
    data=[]
    for v in states:
        norm=int(ip(v,v).real)
        w=[len(inds)*a for a in v]
        for p in inds:w=[a-b for a,b in zip(w,paul(v,p))]
        mean=F(int(ip(v,w).real),2*norm);var=F(int(ip(w,w).real),4*norm)-mean**2
        check(var>=0)
        data.append((mean,var))
    best=min(a for a,_ in data)
    for a,var in data:
        if a==best:check(var<=2*len(inds)*len(inds))
# GHZ with H=sum (I-Z)/2 has the exact two-point variance.
for n in range(2,101):
    check(F(n*n,2)-F(n,2)**2==F(n*n,4))
print("Stabilizer superpositions and optimal-witness variance:",checks-start)
print("TOTAL EXACT ASSERTIONS:",checks)
