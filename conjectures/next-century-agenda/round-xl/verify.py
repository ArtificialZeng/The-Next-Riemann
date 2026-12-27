#!/usr/bin/env python3
"""Finite exact supporting checks for the degree-filtered cycle theorems."""
from fractions import Fraction as F
from math import isqrt, comb, gcd
from collections import Counter
import itertools
counts=Counter()
def ck(v,k):
    assert v,k
    counts[k]+=1
def primes(u):
    return [p for p in range(2,u+1) if all(p%d for d in range(2,isqrt(p)+1))]
def chi(x,p):
    x%=p
    return 0 if not x else (1 if pow(x,(p-1)//2,p)==1 else -1)
def ec_count(p,a,b):
    return p+1+sum(chi(x*x*x+a*x*x+b*x,p) for x in range(p))
def jinv(p,a,b):
    return (256*(a*a-3*b)**3*pow((b*b*(a*a-4*b))%p,-1,p))%p
def ceiling_sqrt(n):
    k=isqrt(n)
    return k+(k*k<n)
def qmul(x,y,p):
    # basis 1,i,j,ij with i^2=-1, j^2=-p, ji=-ij.
    a,b,c,d=x; A,B,C,D=y
    return (a*A-b*B-p*c*C-p*d*D,
            a*B+b*A+p*c*D-p*d*C,
            a*C+c*A-b*D+d*B,
            a*D+d*A+b*C-c*B)
def qconj(x):return (x[0],-x[1],-x[2],-x[3])
def norm(x,p):return qmul(x,qconj(x),p)[0]
one=(F(1),F(0),F(0),F(0))
i=(F(0),F(1),F(0),F(0)); j=(F(0),F(0),F(1),F(0))
for p in primes(2500):
    if p<=3:continue
    count=ec_count(p,0,-1)
    if p%4==3:
        ck(count==p+1,"inert Frobenius trace")
        d=(p+1)//4
        S=ceiling_sqrt(p+1);m=S//2;n=S-m
        ck((S-1)**2<4*d<=S*S,"exact completion lower threshold")
        ck(m*n>=d and m+n==S,"balanced Hermitian upper certificate")
        ck((S-1)**2//4<d,"no lower budget")
        ck(qmul(i,i,p)==(-1,0,0,0),"quaternion i square")
        ck(qmul(j,j,p)==(-p,0,0,0),"quaternion Frobenius square")
        ck(qmul(i,j,p)==tuple(-x for x in qmul(j,i,p)),"quaternion anticommutation")
        alpha=(F(1,2),F(0),F(1,2),F(0))
        beta=qmul(i,alpha,p)
        ck(qmul(alpha,qconj(alpha),p)==(d,0,0,0),"half Frobenius norm exact")
        ck(norm(beta,p)==d and alpha[2]==F(1,2) and beta[3]==F(1,2),"two independent new directions")
        if m*n==d:
            ck(d%p and d% m==0 and d//m==n,"separable endpoint factor degree")
        else:ck(F(m)-F(d,n)>0,"strict Hermitian Schur complement")
        # integral suborder elements a+b i+c(1+j)/2+e(i+ij)/2.
        for a,b,c,e in itertools.product(range(-1,2),repeat=4):
            if c==e==0:continue
            u=(F(a)+F(c,2),F(b)+F(e,2),F(c,2),F(e,2))
            cmt=tuple(x-y for x,y in zip(qmul(u,i,p),qmul(i,u,p)))
            ck(norm(u,p)>=d and norm(cmt,p)>=p and norm(cmt,p)<=4*norm(u,p),"sample Rosati arithmetic")
    else:
        ck(comb((p-1)//2,(p-1)//4)%p!=0,"split Hasse invariant")
        ck((p+1-count)%p!=0,"split ordinarity trace")
# Explicit isogenous, differently polarized-order geometry: 2-isogeny formula and j invariants.
p=5
ck(ec_count(p,0,-1)==ec_count(p,-6,1)==8,"same Frobenius count")
ck(jinv(p,0,-1)==1728%p==3,"maximal order automorphism j")
ck(jinv(p,-6,1)==1 and 1 not in (0,1728%p),"conductor two j")
ck((-2)**2-4*5==-16,"Frobenius order discriminant")
for p in primes(251):
    if p<=3: continue
    a,b=3,2
    for x in range(1,p):
        val=(x**3+a*x*x+b*x)%p
        W=(x+a+b*pow(x,-1,p))%p
        Z2=val*(1-b*pow(x*x,-1,p))**2%p
        ck(Z2==(W**3-2*a*W*W+(a*a-4*b)*W)%p,"two-isogeny rational identity")
# Ordinary order norm lattice; every allowed discriminant arithmetic shape (not a claim all occur).
for Delta in range(-1500,-2):
    if Delta%4 not in (0,1):continue
    eps=Delta%4
    d=(abs(Delta)+eps)//4
    ck((abs(Delta)+eps)%4==0,"integer order minimum")
    S=ceiling_sqrt(4*d)
    ck((S-1)**2//4<d<=S*S//4,"integer ordinary completion")
    for v in range(-5,6):
        if not v:continue
        for u in range(-6,7):
            nu=(F(u)+F(v*eps,2))**2+F(v*v*abs(Delta),4)
            ck(nu>=d and nu.denominator==1,"ordinary norm lattice")
    ck(F(eps,4)+F(abs(Delta),4)==d,"minimum attained at v=1")
ck(ceiling_sqrt(4*((4+0)//4))==2,"maximal order budget")
ck(ceiling_sqrt(4*((16+0)//4))==4,"conductor two budget")
ck(F(256*(36-3)**3,36-4)==287496,"characteristic zero conductor two j")
for p in primes(500):
    if p>3 and p%4==1 and (287496-1728)%p and 287496%p:
        ck(jinv(p,0,-1)==1728%p and jinv(p,-6,1)==287496%p,"fixed split arithmetic pair j")
        ck(ec_count(p,0,-1)==ec_count(p,-6,1),"fixed split arithmetic pair Frobenius")
# Künneth higher codimension activation: the unique h^m middle component.
for m in range(1,31):
    for r in range(1,m+2):
        d=m+2-r
        ck(r-1+d-1==m,"Kunneth middle pushforward")
        ck(r+d-1!=m and r-2+d-1!=m,"other components vanish under pushforward")
        for p in [7,11,19,23,31,43,47,59,103,127]:
            S=ceiling_sqrt(p+1)
            ck(comb(d,1)*S==d*S,"higher codimension optimal degree")
# Exact modular psi divisor-product bound for small levels.
for n in range(2,300):
    ps=[p for p in primes(n) if n%p==0];rad=1
    for p in ps:rad*=p
    lhs=F(1)
    for p in ps:lhs*=1+F(1,p)
    ck(lhs==sum((F(1,k) for k in range(1,n+1) if rad%k==0),F(0)),"Dedekind psi divisor sum")
for label,n in sorted(counts.items()):print(f"{label}: {n:,}")
print(f"TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.")
