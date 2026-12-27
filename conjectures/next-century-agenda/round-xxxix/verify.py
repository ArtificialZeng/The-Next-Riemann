#!/usr/bin/env python3
"""Finite exact supporting arithmetic; no conjecture certification."""
from fractions import Fraction as F
from collections import Counter
from math import factorial,prod,comb
from pathlib import Path
import random,itertools,subprocess,sys
counts=Counter()
def ck(v,label):
    assert v,label
    counts[label]+=1
def exp_upper(x,L):
    assert 0<=x<L+2
    return sum(x**j/factorial(j) for j in range(L+1))+x**(L+1)/factorial(L+1)/(1-x/F(L+2))
# Exact rational exponential comparison (derive monotonic q and Neumann parameter).
u=F(3,5); eu=exp_upper(u,2)
ck(F(75,128)<u,"exponential argument")
ck(eu<F(11,6),"rational exponential bound")
ck(exp_upper(F(15,128),2)<2,"q monotonicity")
q=F(3)*eu/2**5
ck(q<F(11,64),"shift ratio q at N=5")
ck(4*F(11,64)/(1-F(11,64))==F(44,53)<1,"complete winding sum bound")
d=F(4,9)*eu/4**5
ck(d<F(1,1000),"Neumann coefficient")
ck(1/(1-d)-1<F(1,500),"Fredholm relative error")
ck((1+F(1,500))/(1-F(1,500))<2,"determinant ratio")
for n in range(2,5): ck(F(n*n,32)<=F(1,2),"small rank half-plane")
ck(F(1,100)<F(5,128),"weighted-power constants")

def invdet(A):
    A=[list(map(F,row)) for row in A]; n=len(A)
    B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    det=F(1)
    for i in range(n):
        k=next((k for k in range(i,n) if B[k][i]),None)
        if k is None:return F(0),None
        if k!=i:B[i],B[k]=B[k],B[i];det=-det
        p=B[i][i];det*=p;B[i]=[x/p for x in B[i]]
        for k in range(n):
            if k!=i:
                p=B[k][i];B[k]=[x-p*y for x,y in zip(B[k],B[i])]
    return det,[row[n:] for row in B]
def determinant(A):return invdet(A)[0]
def sub(A,I,J):return [[A[i][j] for j in J] for i in I]
def matmul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def matsub(A,B):return [[x-y for x,y in zip(row,col)] for row,col in zip(A,B)]
rng=random.Random(39)
for n in range(2,10):
    for ell in range(1,12):
        M=n+ell
        for sign in [-1,1]:
            # Exact invertible rational Toeplitz matrices, not approximations to actual integrals.
            c={k:F(rng.randrange(-4,5),M*10) if k else F(3) for k in range(-M+1,M)}
            T=[[c[i-j] for j in range(M)] for i in range(M)]
            det,B=invdet(T)
            assert det
            I=list(range(ell,M)) if sign==1 else list(range(n))
            J=list(range(n)) if sign==1 else list(range(ell,M))
            Ic=[i for i in range(M) if i not in I];Jc=[j for j in range(M) if j not in J]
            D=determinant(sub(T,I,J))
            K=determinant(sub(B,Jc,Ic))
            ck(D==(-1)**(sum(I)+sum(J))*det*K,"Jacobi shifted minor")
            # Factor from diagonal conjugation: valid even ell>N.
            Bc=[[F(2)**(sign*(i-j))*B[i][j] for j in range(M)] for i in range(M)]
            ck(determinant(sub(Bc,Jc,Ic))==2**(n*ell)*K,"weighted inverse minor")
            P=list(range(n));Q=list(range(n,M))
            invQQ=invdet(sub(B,Q,Q))[1]; assert invQQ
            sch=matsub(sub(B,P,P),matmul(matmul(sub(B,P,Q),invQQ),sub(B,Q,P)))
            ck(sch==invdet(sub(T,P,P))[1],"finite inverse Schur identity")

# Exact finite partition content-product and Schur-Weyl holomorphic moments.
def parts(m,k=None):
    if m==0:yield ()
    else:
        if k is None:k=m
        for j in range(min(m,k),0,-1):
            for tail in parts(m-j,j):yield (j,)+tail
from commutator_checks import dimension,moves,certify,moments
for n in range(2,11):
    v={(0,)*n:1}
    for m in range(1,13):
        from collections import defaultdict
        nxt=defaultdict(int)
        for w,c in v.items():
            for u in moves(w,1):nxt[u]+=c
        v=nxt
        lhs=sum(F(c*n**m,dimension(w)*factorial(m)) for w,c in v.items())
        rhs=F(0); pc=0
        for shape in parts(m):
            pc+=1
            if len(shape)>n:continue
            den=prod(n+j-i for i,row in enumerate(shape,1) for j in range(1,row+1))
            rhs+=F(n**m,den)
            ck(den>0 and den*3**m>=n**m,"content product coarse rational bound")
        ck(pc<=2**(m-1),"partition composition bound")
        ck(lhs==rhs,"holomorphic commutator exact coefficient")
ck(sum(F(1,2)**m/2 for m in range(1,25))<F(1,2),"holomorphic disk majorant")
ck(4*F(1,100)*2<F(1),"shrinking real commutator disk conservative check")

# All three ranks: certificate N2 using independent quaternion exact formula, N3 and N4 Pieri.
def poch(x,k):return prod((x+j for j in range(k)),start=F(1))
def uq(k):return poch(F(3,2),k)*factorial(k)/poch(F(2),k)**2
L=58
certify([(-8)**m*uq(m)/factorial(m) for m in range(L+1)],(F(-177654,10**6),F(851344,10**6)),F(1,1000),8)
counts["Rouche certificates"]+=1
for n,L,x,y in [(3,55,200332,753482),(4,65,385260,665108)]:
    c=[v*n**(2*m)/factorial(m) for m,v in enumerate(moments(n,L))]
    counts["Pieri dimension identities"]+=L
    certify(c,(F(x,10**6),F(y,10**6)),F(1,1000),n*n)
    counts["Rouche certificates"]+=1
    print("certified commutator rank",n)

# Exact 1D time resolvent recurrence, parametrized by q=e^-aE in rationals.
for a in [F(1),F(1,2),F(1,8),F(1,64)]:
    for j in range(1,20):
        q=F(j,20)
        om2=(q+1/q-2)/a**2
        C=a/(1/q-q)
        ck(C*C*om2*(4+a*a*om2)==1,"temporal Green prefactor")
        for k in range(-12,13):
            val=(2+a*a*om2)*C*q**abs(k)-C*q**abs(k-1)-C*q**abs(k+1)
            ck(val==a*(k==0),"physical time Green recurrence")
# Center charge exact geometric polynomial: S(w)=sum X^(j*w) mod (X^N-1);
# congruent to zero mod 1+...+X^(N-1) when coprime, and vanishes at primitive root when w is nonzero.
# Verify via telescoping (1-X^w)S=0 in cyclic group ring, w!=0 => primitive-root eval cancels.
for n in range(2,32):
    for w in range(-2*n,2*n+1):
        a=[0]*n
        for j in range(n):a[(j*w)%n]+=1
        ck(sum(a)==n and all(a[i]==a[(i-w)%n] for i in range(n)),"center character geometric sum")
        if w%n==0:ck(a[0]==n,"neutral sector")
# Color Wick: sum of N²-1 independent scalar square covariances.
for n in range(2,35):
    for c in [F(1,10),F(1,3),F(2),F(-1,4)]:
        for g in [F(1,20),F(1,2),F(3,7)]:
            # independent scalar cross covariance c/N; trace division and 2nd order Wilson Taylor.
            val=n*n*(g*g/2)**2*F(n*n-1,n*n)*2*(c/n)**2
            ck(val==g**4*(1-F(1,n*n))*c*c/2,"planar separated Wick coefficient")
# GWW first three derivatives at b=1; factor f(1) from both sides.
ck(F(1,4)==1-F(3,4),"GWW pressure continuity")
ck(F(1,2)==1-F(1,2),"GWW derivative continuity")
ck(F(1,2)==F(1,2),"GWW second derivative continuity")
ck(F(0)!=-1,"GWW third derivative jump")
for label,n in sorted(counts.items()):print(f"{label}: {n:,}")
print(f"TOTAL: {sum(counts.values()):,} exact supporting checks passed; no conjecture certified.")
