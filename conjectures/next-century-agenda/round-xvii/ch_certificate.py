#!/usr/bin/env python3
"""Continuum coefficient certificates for CH^m, 2<=m<=50 (standard library).
The derivation from the Harish-Chandra density is in symmetric-heat.md.
No numerical quadrature, no finite sampling of spectral or heat time axes."""
from math import comb,factorial
from fractions import Fraction as Q
from functools import lru_cache

def choose(n,k): return comb(n,k) if 0<=k<=n else 0

def mul(P,a):
    R=[0]*(len(P)+1)
    for i,c in enumerate(P):
        R[i]+=a*c
        R[i+1]+=c
    return R

def atan_bounds(q,N=100):
    s=sum((Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(N)),Q(0))
    t=Q((-1)**N,(2*N+1)*q**(2*N+1))
    return min(s,s+t),max(s,s+t)
# Machin's identity; alternating-series bounds give the exact interval.
a,b=atan_bounds(5);c,d=atan_bounds(239)
p=314159265358979323846264338327950288419716939937510
D0=10**50
assert Q(p,D0)<16*a-4*d<16*b-4*c<Q(p+1,D0)
L,U,D=p*p,(p+1)**2,D0**2

# π²∈(L/D,U/D), lower bound on sum_i v_i / π^(2i).
# Multiplying by the same positive denominator (LU)^M gives integer arithmetic.
@lru_cache(None)
def scale(M,i,positive):
    return D**i*(L*U)**(M-i)*(L if positive else U)**i
def lower(terms):
    if not terms:return 0
    M=max(i for v,i in terms)
    return sum(v*scale(M,i,v>=0) for v,i in terms)

@lru_cache(None)
def falling(n,k):return factorial(n)//factorial(n-k)

def certify(m):
    S=[]
    for l in range(m):
        P=[0]*m
        for a in range(l+1):
            b=l-a;q=a-b
            # primitive exterior bitensor dimension
            d=choose(m-1,a)*choose(m-1,b)-choose(m-1,a-1)*choose(m-1,b-1)
            assert d>0
            T=[1]
            for h in range(m+1):
                v=m+q-2*h
                if abs(v)!=m-l:T=mul(T,v*v)
            assert len(T)==m
            for i,c in enumerate(T):P[i]+=d*c
        S.append(P)
    checks=0;Kmax=0
    for j in range(1,m):
        g=[sum((-1)**(j-l)*comb(2*m-1-j-l,j-l)*S[l][i] for l in range(j+1)) for i in range(m)]
        E=[sum(comb(2*m-1-j-l,j-l)*S[l][i] for l in range(j+1) if (m+l)%2==0) for i in range(m)]
        sig=(-1)**(m+j)
        assert E[0]==0
        d=max(i for i,v in enumerate(g) if v)
        assert g[d]>0
        K=m+1
        while lower([(g[d]*falling(2*K,2*d),d)]+[(g[i]*falling(2*K,2*i),i) for i in range(d) if g[i]<0])<=0:
            K+=1
            assert K<500
        Kmax=max(Kmax,K)
        # Tail k>=K by strict top positive coefficient domination and
        # monotonically increasing (2k)_{2d}/(2k)_{2i} for i<d.
        for k in range(1,K):
            terms=[(g[i]*falling(2*k,2*i),i) for i in range(min(k,m)) if g[i]]
            if k<m and E[k]:terms.append((2*sig*E[k]*factorial(2*k),k))
            assert lower(terms)>0,(m,j,k)
            checks+=1
    return checks,Kmax

def run(limit=50):
    total=0;maxK=0
    for m in range(2,limit+1):
        n,K=certify(m);total+=n;maxK=max(maxK,K)
    print(f"CH^m continuum certificates m=2,...,{limit}: {total} finite sign checks; max tail threshold {maxK}")
    return total,maxK

if __name__=="__main__":run()
