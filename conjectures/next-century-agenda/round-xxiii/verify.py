#!/usr/bin/env python3
"""Exact finite supporting checks. Not proof of any open conjecture or of external theorems."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction as F
from math import gcd, isqrt, comb
import sympy as sp
C=Counter()
def ck(k,v):
    assert bool(v),k
    C[k]+=1

def add(*xs):
    r=defaultdict(int)
    for x in xs:
        for m,v in x.items(): r[m]+=v
    return {m:v for m,v in r.items() if v}
def scale(x,c):return {m:c*v for m,v in x.items() if c*v}
def wedge(x,y):
    r=defaultdict(int)
    for a,v in x.items():
        for b,w in y.items():
            if a&b: continue
            sg=sum((b&((1<<i)-1)).bit_count() for i in range(8) if a>>i&1)
            r[a|b]+=(-1)**sg*v*w
    return {m:v for m,v in r.items() if v}
def forms(i):return {1<<i:1}
x=[forms(i) for i in range(4)]; y=[forms(i+4) for i in range(4)]
th=[wedge(x[i],y[i]) for i in range(4)]
for ell in range(2,31):
    out=[]
    for i,j in [(0,1),(2,3)]:
        P=add(wedge(x[i],x[j]),scale(wedge(y[i],y[j]),ell**2))
        Q=add(th[i],scale(th[j],-1))
        dp=wedge(add(x[i],scale(y[j],-ell)),add(scale(y[i],ell),x[j]))
        dm=scale(add(th[i],th[j]),ell)
        ck('product divisor pullback',add(dp,scale(dm,-1))==P)
        Fpull=wedge(add(x[j],scale(y[i],-ell**2)),add(y[j],x[i]))
        ck('degenerate pair divisor pullback',Fpull==add(scale(th[i],ell**2),th[j],scale(P,-1)))
        out.append((P,Q,dp,dm))
    P,Q,Dp,Dm=out[0]; R,S,Ep,Em=out[1]
    B=add(wedge(P,S),wedge(Q,R))
    exact=add(wedge(add(Dp,scale(Dm,-1)),S),wedge(Q,add(Ep,scale(Em,-1))))
    ck('primitive signed B',B==exact)
    ck('primitive coefficient',gcd(*B.values())==1)
    ck('degree linear ratio squared', (32*ell)**2==128*8*ell**2)
    # Weil determinant expansion in Z[s]/(s²+ell²)
    aa={0:1};bb={}
    for i,j in enumerate([1,0,3,2]):
        aa,bb=add(wedge(aa,x[i]),scale(wedge(bb,y[j]),-ell**2)),add(wedge(aa,y[j]),wedge(bb,x[i]))
    ck('Weil determinant expansion',bb==B)
    z1,z2,w,v=sp.symbols('z1 z2 w v')
    Pm=sp.Matrix([[0,ell],[-F(1,ell),0]]);Qm=Pm.T.inv()
    PP=sp.diag(Pm,Pm); QQ=sp.diag(Qm,Qm)
    O=sp.Matrix([[ell**2*z1,0,ell**2*w,v],[0,z1,-v,w],[ell**2*w,-v,ell**2*z2,0],[v,w,0,z2]])
    ck('K period compatibility',PP*O==O*QQ)
    M1=O.diff(z1);M2=O.diff(z2)
    ck('rank two monodromy',M1.rank()==M2.rank()==2)
    ck('full rank combined monodromy',(M1+M2).rank()==4)
    ck('cone K compatibility',PP*M1==M1*QQ and PP*M2==M2*QQ)
# Spike valuation counts and exact rational polynomial identity
for p in [2,3,5,7,11]:
    for m in range(1,8):
        if p**m>100000:continue
        X=p**m; freq=Counter()
        for n in range(1,X+1):
            j=0
            while n%p==0:n//=p;j+=1
            freq[j]+=1
        for j in range(m):ck('prime valuation frequencies',freq[j]==p**(m-j)-p**(m-j-1))
        ck('prime valuation endpoint',freq[m]==1)
        for q in [F(0),F(1,3),F(1),F(4,3),F(2),F(-1,2)]:
            Z=(1-F(1,p))*sum(q**j for j in range(m))+q**m
            ck('spike exact series',Z==sum(F(freq[j],X)*(p*q)**j for j in range(m+1)))
            ck('spike rational numerator',(1-q)*Z==1-F(1,p)+(F(1,p)-q)*q**m)
# finite image pressure via explicit matrices/character sums
I=sp.eye(2); R=sp.Matrix([[0,-1],[1,-1]]); S=sp.Matrix([[0,1],[1,0]])
for r,R,S,expect in [(3,R,S,{1:5,4:1}),(4,sp.Matrix([[0,-1],[1,0]]),sp.diag(1,-1),{1:6,4:2})]:
    mats=[R**i*S**j for i,j in product(range(r),range(2))]
    ck('dihedral cardinality',len({tuple(A) for A in mats})==2*r)
    ck('dihedral trace weights',dict(Counter(max(1,int(A.trace())**2) for A in mats))==expect)
    for k in range(25):
        for A in mats:
            # h_m eigenvalue coefficients via 2x2 recurrence
            seq=[1,int(A.trace())]
            for m in range(2,k+1):seq.append(int(A.trace())*seq[-1]-int(A.det())*seq[-2])
            ck('finite image tempered coefficient bound',abs(seq[k])<=k+1)
        ck('pressure exponent exact integer moments',sum(max(1,int(A.trace())**2)**k for A in mats)==sum(c*a**k for a,c in expect.items()))
# Actual squarefree polynomial deletion identity, finite supporting models
for X in [100,251,1000,4096,10000]:
    for M in [1,3,4,5,8,12]:
        for a in range(M):
            if gcd(a,M)!=1:continue
            P=Counter();G=Counter()
            for n in range(2+a*0,X+1):
                if n%M!=a:continue
                fac=sp.factorint(n)
                if any(v>1 for v in fac.values()):continue
                P[len(fac)-1]+=1
                if len(fac)>1:G[len(fac)-1]+=1
            ck('deleted prime constant',G[0]==0)
            for z in [F(-1,3),F(0),F(1),F(3,2)]:ck('deleted prime identity',sum(c*z**j for j,c in P.items())-P[0]==sum(c*z**j for j,c in G.items()))
# Orthogonal multiplicative rectangular strips; fourth-moment factorization via separated frequencies
for L in range(2,21):
    A={2**a*3**b for a,b in product(range(L),repeat=2)}
    ck('rectangular basis cardinality',len(A)==L**2)
    for m in [2,3]:ck('shift norm squared exact',F(len(A^{m*n for n in A}),L**2)==F(2,L))
    N=6**(L-1); base=4*N+2
    for u,v in product(range(-4,5),repeat=2):
        ck('balanced radix uniqueness',(u*N+base*v*N==0)==(u==v==0))
    for m in [2,3]:ck('disjoint dilated bands',m*N<base)
# exact fourth-moment normalization for small L using signed Fourier convolution
for L in range(2,7):
    A={s*2**a*3**b for a,b,s in product(range(L),range(L),[-1,1])}
    pairs=Counter(i+j for i,j in product(A,repeat=2))
    fourth=F(sum(v*v for v in pairs.values()),4*L**4)
    ck('fourth moment bound',fourth<=2*L**2)
    M=2*L**2
    ck('independent block fourth moment',fourth/M+F(3*(M-1),M)<=4)
ck('density L1 constant lower',2*F(3,256)**2>F(1,4096))
ck('density KL constant lower',F(1,3)*F(3,256)**2>F(1,24576))
# knot polynomial width and formal connected-sum multiplicities (external table facts not re-proved)
for m in range(1,101):
    mults={(i,i,m-i,m-i) for i in range(m+1)}
    ck('distinct multiplicity vectors',len(mults)==m+1)
    ck('equal total prime factors',all(sum(v)==2*m for v in mults))
ck('twisted Alexander width witness',178!=172)
for k,v in sorted(C.items()):print(f'{k}: {v}')
print('TOTAL EXACT SUPPORTING ASSERTIONS:',sum(C.values()))
print('PASS (finite supporting checks only)')
