#!/usr/bin/env python3
"""Exact finite checks for Round IV arithmetic and support lemmas only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import prod
import random
counts=Counter()
def ck(name,b):
    assert b,name
    counts[name]+=1

# Exhaust all short straight-line programs (reuse allowed).
def visit(vals,depth):
    if depth==4:return
    for i,j in product(range(len(vals)),repeat=2):
        for op,z in zip('+-*',(vals[i]+vals[j],vals[i]-vals[j],vals[i]*vals[j])):
            k=depth+1
            ck('constant-circuit height',abs(z)<=2**(2**k))
            for p in (2,3,5,7,11):
                # Every arithmetic gate commutes with reduction; test the
                # corresponding operations without materializing long inputs.
                # Each z may have arisen from more than one operation.
                u,v=vals[i]%p,vals[j]%p
                ck('modular gate closure',z%p==(u+v if op=='+' else u-v if op=='-' else u*v)%p)
            visit(vals+[z],k)
visit([1],0)

# Integer polynomials as exact coefficient maps; independent evaluation
# through circuit and through coefficients.
def add(a,b,sign=1):
    out=dict(a)
    for k,v in b.items():out[k]=out.get(k,0)+sign*v
    return {k:v for k,v in out.items() if v}
def mul(a,b):
    out={}
    for k,v in a.items():
        for l,w in b.items():
            t=tuple(x+y for x,y in zip(k,l));out[t]=out.get(t,0)+v*w
    return {k:v for k,v in out.items() if v}
rng=random.Random(26122604)
for _ in range(1200):
    m=rng.randrange(1,4); n=rng.randrange(2,8)
    zero=(0,)*m
    pol=[{zero:1}]+[{tuple(int(i==j) for j in range(m)):1} for i in range(m)]
    tape=[]
    for k in range(n):
        i=rng.randrange(len(pol));j=rng.randrange(len(pol));op=rng.choice('+-*')
        z=mul(pol[i],pol[j]) if op=='*' else add(pol[i],pol[j],1 if op=='+' else -1)
        pol.append(z);tape.append((i,j,op))
        ck('polynomial degree and coefficient bound',max((sum(t) for t in z),default=0)<=2**(k+1) and sum(map(abs,z.values()))<=2**(2**(k+1)))
    # Use exact actual-degree and small safe base to keep experiments tiny.
    poly=pol[-1];D=max((max(t) for t in poly),default=1);H=sum(map(abs,poly.values()))
    base=2**(max(1,H).bit_length()+1)
    exponents={t:sum(v*(D+1)**i for i,v in enumerate(t)) for t in poly}
    ck('Kronecker exponent injectivity',len(set(exponents.values()))==len(poly))
    expected=sum(c*base**exponents[t] for t,c in poly.items())
    vals=[1]+[base**((D+1)**i) for i in range(m)]
    for i,j,op in tape:
        vals.append(vals[i]*vals[j] if op=='*' else vals[i]+vals[j] if op=='+' else vals[i]-vals[j])
    ck('Kronecker exact substitution',expected==vals[-1])
    ck('Kronecker zero equivalence',bool(poly)==bool(expected))
    for p in (2,3,5,7,11,13,17,19,23,29):
        r=[x%p for x in vals[:m+1]]
        for i,j,op in tape:
            r.append((r[i]*r[j] if op=='*' else r[i]+r[j] if op=='+' else r[i]-r[j])%p)
        ck('modular circuit evaluation',r[-1]==expected%p)

def rank(A,p=None):
    if not A:return 0
    a=[[x%p if p else F(x) for x in row] for row in A]
    n=len(a[0]);k=0
    for c in range(n):
        z=next((i for i in range(k,len(a)) if a[i][c]),None)
        if z is None:continue
        a[k],a[z]=a[z],a[k]
        inv=pow(a[k][c],-1,p) if p else 1/a[k][c]
        a[k]=[(v*inv)%p if p else v*inv for v in a[k]]
        for i in range(k+1,len(a)):
            t=a[i][c]
            if t:a[i]=[(x-t*y)%p if p else x-t*y for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a):break
    return k
def sub(A,I,J):return [[A[i][j] for j in J] for i in I]
def subsets(n):return [t for k in range(n+1) for t in combinations(range(n),k)]
def common_h(A,p=None):
    m,n=len(A),len(A[0]);I=tuple(range(m));J=tuple(range(n))
    h=None
    for S in subsets(m):
        comp=tuple(sorted(set(I)-set(S)))
        d=rank(A,p)-rank(sub(A,comp,J),p)
        if not d:continue
        for T in subsets(n):
            if rank(sub(A,I,T),p)-rank(sub(A,comp,T),p)==d:
                k=len(T);break
        if k:
            v=F(len(S),k);h=v if h is None else min(h,v)
    return h
def brute_h(A,p):
    m,n=len(A),len(A[0]);best={}
    for x in product(range(p),repeat=n):
        y=tuple(sum(v*w for v,w in zip(row,x))%p for row in A)
        if any(y):best[y]=min(best.get(y,n+1),sum(v!=0 for v in x))
    return min((F(sum(v!=0 for v in y),k) for y,k in best.items()),default=None)
def tx(A):return [list(c) for c in zip(*A)]
for _ in range(140):
    m,n=rng.randrange(1,5),rng.randrange(1,5)
    A=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(m)]
    for B in (A,tx(A)):
        h=common_h(B)
        # 101 exceeds all possible nonzero square minors here by
        # Hadamard only for some sizes; 1009 is always larger than 4^4.
        ck('large-prime common lifting transfer',h==common_h(B,1009))
        if len(B[0])<=3:
            ck('exact F_17 common-support covering',common_h(B,17)==brute_h(B,17))
        # F_2 need not have the same common-cover property. Check only
        # common support is a sufficient certificate.
        q=common_h(B,2);r=brute_h(B,2)
        ck('small-field lifting bound',(q is None and r is None) or q<=r)

def tree(L,signed=False):
    n=2**(L+1)-1
    r=2*n-1 if signed else n
    A=[]
    for v in range(1,n):
        row=[0]*r;row[(v-1)//2]=1
        if signed:
            row[v]=-1;row[n+v-1]=-1
            eq=[0]*r;eq[n+v-1]=1;eq[v]=-1
            A.append(eq)
        else:row[v]=-2
        A.append(row)
    for v in range(2**L-1,n):
        row=[0]*r;row[v]=1;A.append(row)
    return A
for L in range(1,3):
    for signed in (False,True):
        A=tree(L,signed);n=len(A[0]);limit=F(1,5) if signed else F(1,2)
        for p in (2,3):
            if p**n>20000:continue
            for x in product(range(p),repeat=n):
                if not any(x):continue
                y=[sum(a*b for a,b in zip(row,x))%p for row in A]
                ck('tree all-field finite Hamming bound',sum(bool(v) for v in y)>=limit*sum(bool(v) for v in x))
for L in range(1,8):
    A=tree(L);n=len(A[0]);x=[F(1,2**((i+1).bit_length()-1)) for i in range(n)]
    y=[sum(a*b for a,b in zip(row,x)) for row in A]
    ck('tree exact approximate-mode energy',sum(v*v for v in y)==F(1,2**L))
    ck('tree norm',sum(v*v for v in x)==sum(F(1,2**j) for j in range(L+1)))
    # Explicit root-to-leaf right-hand-side preimage, using first-child path.
    z=[0]*len(A);v=0
    for d in range(L):
        child=2*v+1;z[child-1]=2**d;v=child
    z[n-1+v-(2**L-1)]=2**L
    ck('root sparse preimage',sum(bool(w) for w in z)==L+1 and [sum(a*b for a,b in zip(row,z)) for row in tx(A)]==[1]+[0]*(n-1))
    if L<=2:
        R=tx(A);target=[1]+[0]*(n-1)
        for J in subsets(len(A)):
            if len(J)>L:break
            C=sub(R,range(n),J)
            ck('root preimage lower support',rank([row+[t] for row,t in zip(C,target)])>rank(C))

print('Exact finite supporting checks only; no conjecture proved by enumeration.')
for name,n in counts.items():print(f'{name}: {n:,}')
print(f'TOTAL: {sum(counts.values()):,} passed')
