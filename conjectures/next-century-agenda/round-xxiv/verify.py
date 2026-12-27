#!/usr/bin/env python3
"""Exact finite checks of identities and calibration, not proof of uniform asymptotics or RP."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd
import random
import sympy as sp
C=Counter()
def ck(k,v):
    assert bool(v),k
    C[k]+=1
# exact Gaussian rationals
zero=(F(0),F(0)); one=(F(1),F(0))
def q(x):return F(x),F(0)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,x):return a[0]*x,a[1]*x
def div(a,b):return scale(mul(a,(b[0],-b[1])),1/(b[0]**2+b[1]**2))
def sm(xs):
    r=zero
    for x in xs:r=add(r,x)
    return r
def conv(A,B):
    out=defaultdict(lambda:zero)
    for i,a in A.items():
        for j,b in B.items():out[i*j]=add(out[i*j],mul(a,b))
    return dict(out)
rng=random.Random(2417)
for case in range(45):
    X=rng.randint(8,150); P=[p for p in [2,3,5,7,11] if p<=X]
    loc={};h={};s={};nu={}
    for p in P:
        # arbitrary complex values, constant beyond last listed power; higher h may be signed
        fs=[one]+[(F(rng.randint(2,16),4),F(rng.randint(-2,2),5)) for _ in range(3)]
        loc[p]=fs; hs=[one]+[sub(fs[m],fs[m-1]) for m in range(1,len(fs))];h[p]=hs
        s[p]=sm(scale(v,F(1,p**m)) for m,v in enumerate(hs))
        ck('local generating identity', s[p]==add(scale(sm(scale(v,F(1,p**m)) for m,v in enumerate(fs)),1-F(1,p)),scale(fs[-1],F(1,p**len(fs)))))
        nu[p]={p**m:div(scale(v,F(1,p**m)),s[p]) for m,v in enumerate(hs)}
        ck('local normalized mass',sm(nu[p].values())==one)
    def direct(n):
        a=one
        for p in P:
            m=0
            while n%p==0:n//=p;m+=1
            a=mul(a,loc[p][min(m,3)])
        return a
    F0=lambda A,x:sm(v for d,v in A.items() if d<=x)
    M={1:one};E=one
    for p in reversed(P):
        B=conv(M,nu[p]); E=mul(E,s[p]);
        step=sm(mul(nu[p][p**m],sub(F0(M,X//(p**m)),F0(M,X))) for m in range(1,4))
        ck('exact normalized cutoff telescoping',sub(F0(B,X),F0(M,X))==step)
        ck('product total mass',sm(B.values())==one)
        M=B
    Z=scale(sm(direct(n) for n in range(1,X+1)),F(1,X))
    floor_int=sm(scale(v,F(d*(X//d),X)) for d,v in M.items() if d<=X)
    ck('sharp floor identity',mul(E,floor_int)==Z)
    ck('convolution recovery at cutoff',div(Z,E)==floor_int)
# size-biased concentration step: finite arbitrary independent positive marks with integer proxy sizes
for case in range(100):
    ps=[]
    for p in range(rng.randint(2,5)):
        raw=[rng.randint(1,7) for _ in range(3)];den=sum(raw)
        marks=[0,rng.randint(1,5),rng.randint(6,9)]
        ps.append(dict(zip(marks,[F(r,den) for r in raw])))
    def plus(A,B):
        out=defaultdict(F)
        for i,a in A.items():
            for j,b in B.items():out[i+j]+=a*b
        return dict(out)
    def law(omit=None):
        out={0:F(1)}
        for i,p in enumerate(ps):
            if i!=omit:out=plus(out,p)
        return out
    S=law()
    for a in range(1,18,3):
        b=a+rng.randint(0,5)
        E=sum(t*v for t,v in S.items() if a<=t<=b)
        P=sum(v for t,v in S.items() if a<=t<=b)
        rhs=F(0); bound=F(0)
        for i,dist in enumerate(ps):
            S0=law(i)
            for t,v in dist.items():
                if t==0:continue
                a0=sum(z for s,z in S0.items() if a-t<=s<=b-t)
                a1=sum(z for s,z in S.items() if a-t<=s<=b-t)
                ck('absence domination',dist[0]*a0<=a1)
                rhs+=t*v*a0; bound+=t*v*a1/dist[0]
        ck('exact size-biased identity',E==rhs)
        ck('size-bias inequalities',a*P<=rhs<=bound)
# Galois table and nonlinear covariance
S3=list(permutations(range(3)))
def parity(s):return sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))%2
def trace(s):return sum(s[i]==i for i in range(3))-1
id3=tuple(range(3))
for shared in [False,True]:
    G=[(s,t) for s,t in product(S3,repeat=2) if not shared or parity(s)==parity(t)]
    tab=Counter((max(1,trace(s)**2),max(1,trace(t)**2)) for s,t in G)
    n=len(G); expect={(4,4):1,(4,1):2 if shared else 5,(1,4):2 if shared else 5,(1,1):13 if shared else 25}
    ck('actual Frobenius group table',tab==expect)
    ck('linear Schur pairing',sum(trace(s)*trace(t) for s,t in G)==0)
    ck('raw quadratic diagonal means',sum(trace(s)**2 for s,t in G)==n==sum(trace(t)**2 for s,t in G))
    ck('raw mixed quadratic mean',F(sum(trace(s)**2*trace(t)**2 for s,t in G),n)==(2 if shared else 1))
    ck('prime indicator covariance',F(tab[4,4],n)-F(1,36)==(F(1,36) if shared else 0))
    for i,j in product(range(13),repeat=2):
        exact=F(sum(a**i*b**j*c for (a,b),c in tab.items()),n)
        expr=1+F(4**i-1,6)+F(4**j-1,6)+F((4**i-1)*(4**j-1),n)
        ck('joint pressure polynomial',exact==expr)
# periodic arithmetic identity for a fresh large-prime block
for X in [30,60,120,300,1000]:
    old=[p for p in [2,3,5] if p*p<X]; new=[int(p) for p in sp.primerange(int(X**.5)+1,X+1)]
    for c in [F(1,2),F(1),F(2),F(3)]:
        def g(n):
            z=F(1)
            for p in old:
                if n%p==0:z*=1+c
            return z
        P=1;E=F(1)
        for p in old:P*=p;E*=1+c/p
        # product exactly averages over full period by CRT
        ck('old periodic mean',sum(g(n) for n in range(1,P+1))/P==E)
        z=F(0)
        for n in range(1,X+1):
            cnt=sum(n%p==0 for p in new)
            ck('at most one fresh large prime',cnt<=1)
            z+=g(n)*(1+c*cnt)
        rhs=sum(g(n) for n in range(1,X+1))+c*sum(g(m) for p in new for m in range(1,X//p+1))
        ck('fresh block exact sum',z==rhs)
# universal deformation grading and Alexander module calibration
for h,t in product(range(20),repeat=2):
    for x in [0,1]:ck('degree-one monomial condition',(1-2*h-4*t-2*x==1)==(h==t==x==0))
T=sp.symbols('T'); V=sp.Matrix([[1,0],[-1,1]])
ck('trefoil Alexander determinant',sp.expand((T*V-V.T).det())==T*T-T+1)
for m in range(1,11):
    M=sp.diag(*([T*V-V.T]*m));ck('trefoil module direct sum determinant',sp.expand(M.det())==sp.expand((T*T-T+1)**m))
for k,v in sorted(C.items()):print(f'{k}: {v}')
print('TOTAL EXACT SUPPORTING ASSERTIONS:',sum(C.values()))
print('PASS (finite supporting identities only)')
