#!/usr/bin/env python3
from fractions import Fraction as F
from collections import defaultdict
from math import factorial,comb,prod
from functools import lru_cache
@lru_cache(None)
def dimension(w):
    n=len(w); d=prod((F(w[i]-w[j]+j-i,j-i) for i in range(n) for j in range(i+1,n)),start=F(1)); assert d.denominator==1
    return d.numerator
def moves(w,eps):
    for i in range(len(w)):
        v=list(w);v[i]+=eps
        if (i and v[i]>v[i-1]) or (i+1<len(v) and v[i]<v[i+1]):continue
        yield tuple(t-v[-1] for t in v)
def moments(n,L):
    v={(0,)*n:1}; c=[F(1)]
    for m in range(1,L+1):
        nv=defaultdict(int)
        for w,coef in v.items():
            for eps in (-1,1):
                for u in moves(w,eps):nv[u]+=coef
        v=nv
        assert sum(coef*dimension(w) for w,coef in v.items())==(2*n)**m
        c.append(sum((F(coef,dimension(w)*(2*n)**m) for w,coef in v.items()),F(0)))
    return c
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scl(x,a):return(x*a[0],x*a[1])
def l1(a):return abs(a[0])+abs(a[1])
def linf(a):return max(abs(a[0]),abs(a[1]))
def certify(coeff,z,radius,expo):
    L=len(coeff)-1; powers=[(F(1),F(0))]
    for _ in range(L):powers.append(mul(powers[-1],z))
    a=[]
    for j in range(L+1):
        acc=(F(0),F(0))
        for m in range(j,L+1):acc=add(acc,scl(coeff[m]*comb(m,j),powers[m-j]))
        a.append(acc)
    T=expo*(l1(z)+radius);assert T<L+2
    tail=T**(L+1)/factorial(L+1)/(1-T/F(L+2))
    rest=l1(a[0])+sum(l1(a[j])*radius**j for j in range(2,L+1))+tail
    lead=linf(a[1])*radius
    assert lead>rest
    print('Rouche',float(lead),float(rest),flush=True)
if __name__=='__main__':
    for n,L,x,y in [(3,55,200332,753482),(4,65,385260,665108)]:
        c=[v*n**(2*m)/factorial(m) for m,v in enumerate(moments(n,L))]
        certify(c,(F(x,10**6),F(y,10**6)),F(1,1000),n*n)
        print('certified rank',n,'center',x/10**6,y/10**6,flush=True)
    print('122 exact checks: 120 Pieri dimension identities and two Rouche inequalities')
