#!/usr/bin/env python3
"""Finite exact model checks, NOT verification of AMCA, GRH, RP or any open conjecture."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import gcd,lcm,log
import random
import sympy as sp
C=Counter()
def ck(k,v):
    assert bool(v),k
    C[k]+=1
P=(2,3,5)
def W(n,P=P):
    z=F(1)
    for p in P:
        if n%p==0:return F(0)
        z*=F(p,p-1)
    return z
def chi3(n):return {0:0,1:1,2:-1}[n%3]
def chi4(n):return {0:0,1:1,2:0,3:-1}[n%4]
def local(L,p):
    nu=sum(any((a*x+b)%p==0 for a,b in L) for x in range(p))
    return F(p-nu,p)*F(p,p-1)**len(L)
def meanprod(L,P=P,chi=None,q=1,r=None):
    M=lcm(*P,q,3 if chi else 1);z=F(0)
    for n in range(M):
        if r is not None and n%q!=r:continue
        f=F(1)
        for a,b in L:f*=W(a*n+b,P)
        if chi:f*=chi(*[a*n+b for a,b in L])
        z+=f
    return z/M
for a,b,c,d in product([1,2,-1],range(-2,3),[1,2,-1],range(-2,3)):
    if a*d==b*c:continue
    L=[(a,b),(c,d)];x=F(1)
    for p in P:x*=local(L,p)
    ck('CRT factorization finite',meanprod(L)==x)
    for q in (2,3,5,6):
        ck('cylinder consistency',sum(meanprod(L,q=q,r=r) for r in range(q))==x)
    ck('site permutation',meanprod(L)==meanprod(L[::-1]))
    # periodic test: exact sum of whole periods, plus prefix discrepancy
    M=lcm(*P); vals=[W(a*n+b)*W(c*n+d) for n in range(M)]
    for N in (1,7,30,31,61):
        s=sum(vals[n%M] for n in range(N));ck('period prefix bound',abs(s-N*x)<=2*M*max(vals,default=F(0)))
L=[(1,0),(1,2)];S=meanprod(L)
ck('twin singular model',S==F(45,32));ck('single unmarked mean',meanprod([(1,0)])==1)
ck('twisted one point zero',meanprod([(1,0)],chi=lambda n:chi3(n))==0)
ck('nonfactorizing first twin residue',meanprod(L,chi=lambda n,m:chi3(n))==-S)
ck('nonfactorizing double twist',meanprod(L,chi=lambda n,m:chi3(n)*chi3(m))==-S)
for r in range(5):ck('twin cylinder class',meanprod(L,q=5,r=r)==(S/3 if r in [1,2,4] else 0))
for N in range(4,200,2):
    L=[(1,0),(-1,N)]; x=F(1)
    for p in P:x*=local(L,p)
    ck('moving Goldbach finite lower',x>=F(45,32))
# Product group traces, exact shared selector correlation. S3 standard real character.
G=list(permutations(range(3)));trace=lambda g:sum(g[i]==i for i in range(3))-1
ck('S3 mean trace zero',sum(map(trace,G))==0)
ck('S3 variance one',sum(trace(g)**2 for g in G)==len(G))
for s,t in product([0,1],repeat=2):
    val=F(0)
    for g0,g2,g4 in product(G,repeat=3):
        gs=[g0,g2,g4];val+=trace(gs[s])*trace(gs[1+t])
    ck('shared-index conditional trace product',val/len(G)**3==int(s==1 and t==0))
exact=F(sum(trace([g0,g2,g4][s])*trace([g0,g2,g4][1+t]) for s,t in product([0,1],repeat=2) for g0,g2,g4 in product(G,repeat=3)),4*len(G)**3)
ck('mixed countermodel residue quarter',exact==F(1,4));ck('CRT mixed residue',exact*S==F(45,128))
# S3 even-coset calibration, actual group-level prediction given arithmetic law
E=[g for g in G if sum(g[i]>g[j] for i in range(3) for j in range(i+1,3))%2==0]
ck('even trace average',sum(map(trace,E))==0)
for g in E:ck('identity from trace',F(1+trace(g),3)==int(g==tuple(range(3))))
ck('paired split probability',F(sum(F(1+trace(g),3)*F(1+trace(h),3) for g,h in product(E,repeat=2)),len(E)**2)==F(1,9))
# Moving configurations exact dependency graph bound; shared-selector case
rng=random.Random(2626)
for k in range(1,8):
 for _ in range(20):
    L=[]
    while len(L)<k:
        a=rng.choice([1,2,3,-1,-2]);b=rng.randint(30,200)
        if all(a*d!=b*c for c,d in L):L.append((a,b))
    sites={n:{a*n+b for a,b in L} for n in range(1,21) if len({a*n+b for a,b in L})==k}
    for n,S in sites.items():
        ck('independent-model dependency degree',sum(bool(S&T) for m,T in sites.items() if m!=n)<=k*k)
    sites2={n:S|{v+2 for v in S} for n,S in sites.items()}
    for n,S in sites2.items():ck('shared-index dependency degree',sum(bool(S&T) for m,T in sites2.items() if m!=n)<=4*k*k)
# Exact formal Mellin residue cancellation and localized maximal-radius trace toy
s=sp.symbols('s');a=sp.symbols('a',nonzero=True)
ck('Mellin geometric cancellation',sp.cancel((1-a)/(1-1/a))==-a)
for p in (2,3,5):
    # Satake toy with maximal phases 1 and -1, even exponents avoid cancellation; lower fixed powers
    for k in range(1,7):
        v=[2*i for i in range(k)]
        for m in range(2,14,2):
            X=p**m; vals=[p**(m+h) for h in v]
            ck('moving prime-power sites distinct',len(set(vals))==k)
            ck('localized intercept geometry',all(0<=a-X<=(p**max(v)-1)*X for a in vals))
            tr=[2**(m+h)+(-2)**(m+h)+0**(m+h) for h in v]
            ck('noncancelling radius toy',all(abs(t)>=2**m for t in tr))
# Numerical Bernoulli marked calibration: one seeded finite realization, no theorem claimed.
seed=random.Random(260116);N=20000
A={n:float(W(n))*log(n+2)*(seed.random()<1/log(n+2)) for n in range(2,N+3)}
Gm={n:seed.choice(G) for n in range(2,N+5)};Ssel={n:seed.randrange(2) for n in range(2,N+3)}
Y0=sum(A[n]*A[n+2] for n in range(2,N+1))/N
Y1=sum(A[n]*A[n+2]*trace(Gm[n])*trace(Gm[n+2]) for n in range(2,N+1))/N
Y2=sum(A[n]*A[n+2]*trace(Gm[n+2*Ssel[n]])*trace(Gm[n+2+2*Ssel[n+2]]) for n in range(2,N+1))/N
for k,v in sorted(C.items()):print(f'{k}: {v}')
print('TOTAL EXACT SUPPORTING ASSERTIONS:',sum(C.values()))
print('PASS (finite exact identities only)')
print(f'Seeded stochastic illustration only, X={N}: unmarked={Y0:.6f} (target {float(meanprod([(1,0),(1,2)])):.6f}), independent trace pair={Y1:.6f} (target 0), shared-selector trace pair={Y2:.6f} (target {float(meanprod([(1,0),(1,2)])*exact):.6f})')
