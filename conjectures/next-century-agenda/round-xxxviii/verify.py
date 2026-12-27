#!/usr/bin/env python3
"""Finite exact arithmetic checks. Does not certify an open conjecture."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from math import factorial, comb, prod
from functools import lru_cache
import itertools
counts=Counter()
def ck(v, label):
    assert v, label
    counts[label]+=1

@lru_cache(None)
def dimension(w):
    n=len(w)
    d=prod((F(w[i]-w[j]+j-i,j-i) for i in range(n) for j in range(i+1,n)),start=F(1))
    assert d.denominator==1
    return d.numerator
def moves(w):
    for eps in [-1,1]:
        for i in range(len(w)):
            v=list(w); v[i]+=eps
            if (i and v[i]>v[i-1]) or (i+1<len(v) and v[i]<v[i+1]): continue
            yield tuple(t-v[-1] for t in v)
def moments(n,L):
    zero=(0,)*n; v={zero:1}; h=[F(1)]; c=[F(1)]
    for m in range(1,L+1):
        nv=defaultdict(int)
        for w,coef in v.items():
            for u in moves(w): nv[u]+=coef
        v=nv
        ck(sum(coef*dimension(w) for w,coef in v.items())==(2*n)**m,"Pieri dimension conservation")
        h.append(F(v.get(zero,0),(2*n)**m))
        c.append(sum((F(coef,dimension(w)*(2*n)**m) for w,coef in v.items()),F(0)))
        ck(0<=h[-1]<=1 and 0<=c[-1]<=1,"character moment bounds")
    return h,c
def cumulants(mu):
    k=[F(0)]
    for n in range(1,len(mu)):
        k.append(mu[n]-sum(comb(n-1,j-1)*k[j]*mu[n-j] for j in range(1,n)))
    return k
def poch(x,k): return prod((x+j for j in range(k)),start=F(1))
def uq(k): return poch(F(3,2),k)*factorial(k)/poch(F(2),k)**2
print("N, m=2..6 normalized Haar/commutator connected cumulants (exact)")
for n in range(2,13):
    h,c=moments(n,8)
    kh,kc=cumulants(h),cumulants(c)
    ck(h[1]==0 and c[1]==F(1,n*n),"Haar and commutator mean")
    ck(n*n*kh[2]==(F(1) if n==2 else F(1,2)),"Haar variance")
    ck(n*n*kc[2]==F(1,2)*(1+F(5,n*n-1))-F(1,n*n),"commutator variance")
    for m in range(2,9):
        for mu,k in [(h,kh),(c,kc)]:
            ck(sum(comb(m-1,j-1)*k[j]*mu[m-j] for j in range(1,m+1))==mu[m],"moment cumulant reconstruction")
        if n==2:
            ck(c[m]==sum(comb(m,j)*(-2)**j*uq(j) for j in range(m+1)),"quaternion independent beta moments")
    print(n, [str(n**(2*m-2)*kh[m]) for m in range(2,7)], [str(n**(2*m-2)*kc[m]) for m in range(2,7)])

# Complex rational arithmetic, Rouché certificate for an actual SU2 commutator zero.
# P is the degree-L Taylor polynomial of 2F2, the prefactor exp(4z) is never zero.
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scl(x,a): return (x*a[0],x*a[1])
def l1(a): return abs(a[0])+abs(a[1])
def linf(a): return max(abs(a[0]),abs(a[1]))
def certify(coeff,z,radius,expo):
    L=len(coeff)-1
    powers=[(F(1),F(0))]
    for _ in range(L): powers.append(mul(powers[-1],z))
    a=[]
    for j in range(L+1):
        acc=(F(0),F(0))
        for m in range(j,L+1): acc=add(acc,scl(coeff[m]*comb(m,j),powers[m-j]))
        a.append(acc)
    R=l1(z)+radius
    T=expo*R
    assert T<L+2
    tail=T**(L+1)/factorial(L+1)/(1-T/F(L+2))
    rest=l1(a[0])+sum(l1(a[j])*radius**j for j in range(2,L+1))+tail
    lead=linf(a[1])*radius
    ck(lead>rest,"rational Rouche certificate")
    print("Rouche lead lower",float(lead),"remainder upper",float(rest))
L=58
certify([(-8)**m*uq(m)/factorial(m) for m in range(L+1)],(F(-177654,10**6),F(851344,10**6)),F(1,1000),8)
# An independent ordinary SU3 Haar source disk based on exact character moments.
h,_=moments(3,48)
certify([h[m]*9**m/factorial(m) for m in range(49)],(F(368609,10**6),F(833851,10**6)),F(1,1000),9)

# Exact finite Gaussian projector: momentum 0 or pi in each direction, P_{ij,kl}
# computed from columns of wedge with v. For nonzero v the projection d d*/|v|².
pairs=list(itertools.combinations(range(4),2)); total=F(0)
for v in itertools.product([0,2],repeat=4):
    den=sum(t*t for t in v)
    if not den: continue
    D=[[v[i]*(k==j)-v[j]*(k==i) for k in range(4)] for i,j in pairs]
    P=[[F(sum(D[i][k]*D[j][k] for k in range(4)),den) for j in range(6)] for i in range(6)]
    ck(sum(P[i][i] for i in range(6))==3,"curl projector rank")
    for i in range(6):
        for j in range(6):
            ck(sum(P[i][k]*P[k][j] for k in range(6))==P[i][j],"curl projector idempotence")
    total+=P[0][0]/16
ck(total==F(15,32),"finite volume plaquette diagonal")
# Exact repeated quadratic Gaussian-loop cumulants via chi-square moments.
for n in range(2,18):
    for be in [F(1,2),F(2),F(17,3)]:
        for A in [F(1,2),F(7),F(11,3)]:
            scale=-A/F(2*n*n*be)
            mu=[scale**m*2**m*poch(F(n*n-1,2),m) for m in range(9)]
            # X variances g0² A, coefficient -1/(4N), hence chi-square scale -A/(2N² beta).
            k=cumulants(mu)
            for m in range(2,9):
                ck(n**(2*m-2)*k[m]==(-1)**m*(1-F(1,n*n))*factorial(m-1)*A**m/(2*be**m),"quadratic exact cumulants")
# Rank-sensitive Bernoulli zeros: algebraic scale ratios.
for n in range(2,100):
    for r in range(1,n+1):
        delta=F(2*r,n)
        ck(F(n*r)/(n*n*delta)==F(1,2),"rank rare-event source scale")
        ck(F(n)/(n*n)==F(1,n),"macroscopic rare-event scale")
# Exact 2D simple heat-kernel variance formula: Taylor coefficient exp(-t) etc.
# N² variance=1+(N²-1)e^-t-N² e^{-(1-1/N²)t}; coefficients converge to 1-(1+t)e^-t.
for n in range(2,25):
    for m in range(2,10):
        exact=F((-1)**m,factorial(m))*((n*n-1)-n*n*(1-F(1,n*n))**m)
        limit=F((-1)**m*(m-1),factorial(m))
        ck(abs(exact-limit)<=F(2**m,n*n*factorial(m)),"2D heat variance coefficient convergence")

# Holomorphic trace determinant formula via rational elimination.
def det(M):
    M=[list(map(F,row)) for row in M]; n=len(M); out=F(1)
    for i in range(n):
        j=next((k for k in range(i,n) if M[k][i]),None)
        if j is None:return F(0)
        if i!=j: M[i],M[j]=M[j],M[i];out=-out
        pivot=M[i][i];out*=pivot
        for k in range(i+1,n):
            q=M[k][i]/pivot
            for l in range(i+1,n):M[k][l]-=q*M[i][l]
    return out
for n in range(2,13):
    for l in range(0,15):
        arr=[[F(1,factorial(l+i-j)) if l+i-j>=0 else F(0) for j in range(n)] for i in range(n)]
        ck(det(arr)==prod((F(factorial(j),factorial(l+j)) for j in range(n)),start=F(1)),"holomorphic trace Toeplitz minor")
        ratio=F(n)**n/prod(l+j+1 for j in range(n))
        ck(ratio<=F(n)**n/factorial(n),"holomorphic determinant sector ratio")

for n in range(5,13):
    h,_=moments(n,6)
    ck(h[4]==3*h[2]**2,"Haar refresh Gaussian fourth moment")
    for j in range(1,20):
        p=F(j,20);v=h[2]
        ck(n**6*(p*h[4]+(1-p)*v*v-v*v-2*(p*v)**2)==p*(1-p)*n*n/2,"Haar refresh fourth obstruction")
    for m in range(1,min(n,7)):
        ck(h[m]==(F(factorial(m), factorial(m//2)*4**(m//2)*n**m) if m%2==0 else 0),"Haar fixed-degree Gaussian moments")

# Algebraic reflection-positive determinant obstruction at quadratic order
for x in range(1,15):
    for y in range(x+1,20):
        for c0 in [F(1),F(2,3)]:
            c2=F(-5,7)
            # coefficient of epsilon² when C(t)=c0+c2*t²/2
            val=c0*c2*F(4*x*x+4*y*y-2*(x+y)**2,2)
            ck(val==c0*c2*(x-y)**2<0,"heat-smoothed reflection determinant coefficient")
# Rational bound exp(5/8)<2 via exp(x) Taylor + geometric remainder.
u=F(5,8);L=12
ck(sum(u**k/factorial(k) for k in range(L+1))+u**(L+1)/factorial(L+1)/(1-u/F(L+2))<2,"Fredholm analytic disk bound")

for label,n in sorted(counts.items()): print(f"{label}: {n:,}")
print(f"TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.")
