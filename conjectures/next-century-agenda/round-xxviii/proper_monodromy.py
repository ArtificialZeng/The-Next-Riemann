#!/usr/bin/env python3
"""Exact finite-field prime-polynomial census. NumPy only vectorizes integer arithmetic."""
from collections import Counter
from math import isqrt
import numpy as np

P=29

def prime_factors(n):
    out=[]
    for i in range(2,isqrt(n)+1):
        if n%i==0:
            out.append(i)
            while n%i==0:n//=i
    if n>1:out.append(n)
    return out

class Field:
    def __init__(self,m):
        self.m=m; self.q=P**m
        # monic moduli z²−2 and z³−z−1; z^m reduction coefficients
        self.red={1:[0],2:[2,0],3:[1,1,0]}[m]
        if m==2:assert all((x*x-2)%P for x in range(P))
        if m==3:assert all((x**3-x-1)%P for x in range(P))
        self.pows=[P**i for i in range(m)]
        fac=prime_factors(self.q-1)
        z=next(i for i in range(2,self.q) if all(self.spow(i,(self.q-1)//l)!=1 for l in fac))
        self.ex=np.empty(self.q-1,dtype=np.int64); self.lg=np.zeros(self.q,dtype=np.int64)
        a=1;seen=set()
        for i in range(self.q-1):
            self.ex[i]=a;self.lg[a]=i;seen.add(a);a=self.smul(a,z)
        assert a==1 and len(seen)==self.q-1
    def smul(self,a,b):
        if self.m==1:return a*b%P
        m=self.m;d=[0]*(2*m-1)
        aa=[a//P**i%P for i in range(m)];bb=[b//P**i%P for i in range(m)]
        for i in range(m):
            for j in range(m):d[i+j]+=aa[i]*bb[j]
        for i in range(2*m-2,m-1,-1):
            for j,x in enumerate(self.red):d[i-m+j]+=x*d[i]
        return sum(d[i]%P * P**i for i in range(m))
    def spow(self,a,n):
        r=1
        while n:
            if n&1:r=self.smul(r,a)
            a=self.smul(a,a);n//=2
        return r
    def add(self,a,b):
        if self.m==1:return (a+b)%P
        return sum((((a//d)%P+(b//d)%P)%P)*d for d in self.pows)
    def neg(self,a):
        return sum((-(a//d)%P)*d for d in self.pows)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        if self.m==1:return a*b%P
        return np.where((a!=0)&(b!=0),self.ex[(self.lg[a]+self.lg[b])%(self.q-1)],0)
    def power(self,a,n):
        if n==0:return np.ones_like(a)
        return np.where(a!=0,self.ex[(self.lg[a]*n)%(self.q-1)],0)
    def pmul(self,a,b,u):
        d=[np.zeros_like(u) for _ in range(9)]
        for i in range(5):
            for j in range(5):d[i+j]=self.add(d[i+j],self.mul(a[i],b[j]))
        for j in range(8,4,-1):
            d[j-4]=self.add(d[j-4],self.mul(d[j],5))
            d[j-5]=self.add(d[j-5],self.mul(d[j],u))
        return d[:5]
    def irreducible(self,u):
        # vectorized repeated squaring of T mod T^5−5T−u
        z=np.zeros_like(u); o=np.ones_like(u)
        a=[z,o,z,z,z]; r=[o,z,z,z,z]; n=self.q**5
        while n:
            if n&1:r=self.pmul(r,a,u)
            n//=2
            if n:a=self.pmul(a,a,u)
        return (r[0]==0)&(r[1]==1)&(r[2]==0)&(r[3]==0)&(r[4]==0)

def census(m):
    f=Field(m); x=np.arange(f.q,dtype=np.int64)
    r5=f.sub(f.power(x,5),f.mul(x,5)); r3=f.sub(f.power(x,3),x)
    R5=np.bincount(r5,minlength=f.q); R3=np.bincount(r3,minlength=f.q)
    # field and polynomial algebra exact, cross-check all power evaluations on a sample
    for a in range(min(f.q,100)):
        assert int(r5[a])==int(f.sub(f.spow(a,5),f.smul(a,5)))
        assert int(r3[a])==int(f.sub(f.spow(a,3),a))
    cand=x[R5==0];flags=np.zeros(f.q,dtype=bool);flags[cand]=f.irreducible(cand)
    y=f.add(x,1); both=x[flags & flags[y]]
    c=f.sub(f.power(both,29),both);disc=f.sub(4,f.mul(27,f.mul(c,c)))
    tr=R3[c[disc!=0]]-1
    assert all(int(i) in (-1,0,2) for i in tr)
    result=(int(flags.sum()),len(tr),int((tr==2).sum()),int((tr==0).sum()),int((tr==-1).sum()))
    print('q=',f.q,'first,both,t2,t0,t-1:',result,'mark-ramified both:',int((disc==0).sum()),flush=True)
    return result

if __name__=='__main__':
    for m,expected in [(1,(4,1,1,0,0)),(2,(128,31,23,0,8)),(3,(4948,1033,121,546,366))]:
        assert census(m)==expected
