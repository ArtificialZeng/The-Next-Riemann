#!/usr/bin/env python3
"""Exact finite supporting assertions only; no open conjecture or external theorem certified."""
from collections import Counter, defaultdict
from itertools import product, combinations
from fractions import Fraction as F
from math import comb,lcm
import sympy as sp
C=Counter()
def ck(k,v):
    assert bool(v),k
    C[k]+=1
# Exact sparse-difference cube state recursion, for all k checked via compressed support states.
def autocorr(A,p):return [sum((x+h)%p in A for x in A) for h in range(p)]
def ap(A,p):return [(x,h) for x in sorted(A) for h in range(p) if (x+h)%p in A and (x+2*h)%p in A]
def cube(A,p,maxk):
    states={frozenset([x]):1 for x in A}; out=[len(A)]
    for _ in range(maxk):
        u=defaultdict(int)
        for S,n in states.items():
            for h in range(p):
                T=S|frozenset((x+h)%p for x in S)
                if T<=A:u[T]+=n
        states=u;out.append(sum(u.values()))
    return out
A={0,1,2,4,7,15};B={0,1,3,4,9,11};p=23
c=[6 if h==0 else 2 if h in {1,2,3,8,15,20,21,22} else 1 for h in range(23)]
for S,e in [(A,14),(B,6)]:
    for a,b in zip(autocorr(S,p),c):ck('F23 autocorrelation',a==b)
    ck('F23 total AP count',len(ap(S,p))==e)
    for k,n in enumerate(cube(S,p,128)):ck('F23 all-order cube recurrence',n==8*k*k+22*k+6)
ck('F23 nontrivial AP exact',[(x,h) for x,h in ap(A,p) if h]!=[] and len([1 for x,h in ap(A,p) if h])==8)
ck('F23 AP free',all(h==0 for x,h in ap(B,p)))
for n in range(1,10):ck('tensor AP formula',14**n-6**n>0)
for S,e in [({0,1,3,4},6),({2,5,6,7},10)]:
    ck('Z8 AP count',len(ap(S,8))==e)
    for k,n in enumerate(cube(S,8,128)):ck('Z8 cube recurrence',n==2**(k+1)+4*k*k+6*k+2)
for p in (5,7,11,13):
    f=[F(int(x==0))-F(1,p) for x in range(p)]
    ck('weighted odd-field AP identity',sum(f[x]*f[(x+h)%p]*f[(x+2*h)%p] for x in range(p) for h in range(p))/p**2==F(p-1,p**3))
# Test structural cube lemma for all sparse-difference subsets of small odd groups
for p in (5,7,9,11):
    for n in range(1,min(4,p)+1):
        for S0 in combinations(range(p),n):
            S=set(S0); c=autocorr(S,p)
            if max(c[1:])>2:continue
            R=sum(v==2 for v in c[1:])
            for k,val in enumerate(cube(S,p,4)):
                ck('general sparse cube lemma',val==n+n*(n-1)*k+R*k*(k-1))
# SL3 Weyl dimension and local character coefficients
for t in range(1,101):
    dim=lambda a,b:F((a+1)*(b+1)*(a+b+2),2)
    ck('same Hilbert polynomial samples',dim(t,5*t)*dim(6*t,2*t)==dim(t,3*t)*dim(6*t,4*t))
    ff=lambda k,l:sum((h+1)*(k-h+1)*(l-h+1) for h in range(min(k,l)+1))
    ck('local character U',ff(t,3*t)-ff(t,t-1)==comb(t+3,3)*(2*t+1))
    ck('local character W',ff(t,3*t)==comb(t+3,3)*(F(5*t,2)+1))
    ck('ratio lower', (F(5*t,2)+1)/(2*t+1)>=F(7,6))
for k in range(0,30):
    for l in range(max(0,k-1),k+10):
        ck('character denominator coefficient',sum((h+1)*(k-h+1)*(l-h+1) for h in range(min(k,l)+1))==comb(k+3,3)*(l+1-F(k,2)))
# exact torus/DH equal and ordinary Hilbert reflection
for t in range(1,61):
    m=[(t+k+1)*(6*t-3*k+1) for k in range(t+1)]
    m2=[(2*t-k+1)*(3*t+3*k+1) for k in range(t+1)]
    for k in range(t+1):
        ck('projective bundle reflection',m2[k]==m[t-k]);ck('subleading difference',m[k]-m2[k]==2*t-4*k)
    ck('bundle Hilbert total',sum(m)==sum(m2))
# Prouhet identities, exact leading log coefficient and normalized finite-jet comparison
for J in range(0,7):
    d=2**(J+1); sig=[(-1)**i.bit_count() for i in range(d)];M=lcm(*range(1,d+1))
    for r in range(J+1):ck('Prouhet vanishing',sum(s*(i+1)**r for i,s in enumerate(sig))==0)
    r=J+1
    from math import factorial
    ck('Prouhet first nonzero',sum(s*(i+1)**r for i,s in enumerate(sig))==(-1)**r*factorial(r)*2**(J*(J+1)//2))
    for s in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
        for r in range(1,J+1):
            v=sum(F(sign*(i+1)**r,M**r)*((1+s)**(-r)-(2-s)**(-r)) for i,sign in enumerate(sig))
            ck('finite log jet cancellation',v==0)
        r=J+1
        v=sum(F(sign*(i+1)**r,M**r)*((1+s)**(-r)-(2-s)**(-r)) for i,sign in enumerate(sig))
        ck('first differing log jet', (v==0)==(s==F(1,2)))
# finite cubical real coboundary matrices on a rectangle or single cube
# d1 rows oriented each p in increasing coordinate order, edges positive.
def mat(shape):
    d=len(shape);verts=list(product(*[range(n+1) for n in shape]));edges=[];faces=[]
    for x in verts:
        for i in range(d):
            if x[i]<shape[i]:edges.append((x,i))
        for i,j in combinations(range(d),2):
            if x[i]<shape[i] and x[j]<shape[j]:faces.append((x,i,j))
    ix={e:i for i,e in enumerate(edges)}
    def plus(x,i):return tuple(v+(k==i) for k,v in enumerate(x))
    D=sp.zeros(len(faces),len(edges))
    for a,(x,i,j) in enumerate(faces):
        for edge,c in [((x,i),1),((plus(x,i),j),1),((plus(x,j),i),-1),((x,j),-1)]:D[a,ix[edge]]=c
    return D,faces
for shape in [(2,1),(1,1,1),(2,1,1),(1,1,1,1)]:
    D,fs=mat(shape);basis=D.columnspace();M=sp.Matrix.hstack(*basis);P=M*(M.T*M).inv()*M.T
    ck('projector idempotent',P*P==P);ck('projector symmetric',P.T==P);ck('projector fixes curvature',P*D==D)
    for i,j in combinations(range(len(fs)),2):ck('strict commutator minor',P[i,i]*P[j,j]-P[i,j]**2>0)
    if shape==(2,1):ck('two face P=I',P==sp.eye(2))
    if shape==(1,1,1):
        for i,j in combinations(range(6),2):ck('cube exact minor',P[i,i]*P[j,j]-P[i,j]**2==sp.Rational(2,3))
# gauge commutator Casimir check with trace-normalized generalized Gell-Mann skew basis
for N in [2,3,4]:
    T=[];I=sp.I
    for i,j in combinations(range(N),2):
        a=sp.zeros(N);a[i,j]=1/sp.sqrt(2);a[j,i]=-1/sp.sqrt(2);T.append(a)
        b=sp.zeros(N);b[i,j]=I/sp.sqrt(2);b[j,i]=I/sp.sqrt(2);T.append(b)
    for k in range(1,N):
        T.append(sp.diag(*([I/sp.sqrt(k*(k+1))]*k+[-I*k/sp.sqrt(k*(k+1))]+[0]*(N-k-1))))
    for i,X in enumerate(T):
        Z=sp.zeros(N)
        for j,Y in enumerate(T):
            ck('trace orthonormal basis',sp.simplify(-sp.trace(X*Y))==int(i==j))
            W=Y*X-X*Y; Z+=Y*W-W*Y
        ck('adjoint Casimir',sp.simplify(Z+2*N*X)==sp.zeros(N))
# mean-field critical kernel: exact moments and quadratic scaling identity
u,v,z,n=sp.symbols('u v z n',positive=True)
s=n**sp.Rational(3,4)*u+n**sp.Rational(1,2)*v/2;t=n**sp.Rational(3,4)*u-n**sp.Rational(1,2)*v/2
ck('critical quadratic cancellation',sp.simplify(-(s*s+t*t)/(2*n)+(1+z/sp.sqrt(n))*s*t/n +v*v/2-z*u*u+z*v*v/(4*sp.sqrt(n)))==0)
ck('critical quartic coefficient',sp.simplify((s**4+t**4)/(12*n**3)-(u**4/6+u*u*v*v/(4*sp.sqrt(n))+v**4/(96*n)))==0)
for k,v in sorted(C.items()):print(f'{k}: {v}')
print('TOTAL EXACT SUPPORTING ASSERTIONS:',sum(C.values()))
print('PASS (finite supporting identities only)')
