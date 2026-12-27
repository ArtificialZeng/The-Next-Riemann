#!/usr/bin/env python3
"""Exact NumPy Boolean ANF and Macaulay calculations, no floating-point algebra."""
import math
import numpy as np
from itertools import product

MOD = {3:0xB, 4:0x13, 5:0x25, 6:0x43}
def field(m):
    q=1<<m; modulus=MOD[m]
    def mul(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&q:a^=modulus
        return z
    mt=np.array([[mul(a,b) for b in range(q)] for a in range(q)],dtype=np.uint8)
    inv=np.array([0]+[int(np.flatnonzero(mt[a]==1)[0]) for a in range(1,q)],dtype=np.uint8)
    t=[]
    for a in range(q):
        x=z=a
        for _ in range(m-1):z=int(mt[z,z]);x^=z
        assert x in (0,1);t.append(x)
    return q,mt,inv,np.array(t,dtype=np.uint8)
def anf(v,d):
    v=v.copy()
    for b in range(d):
        k=1<<b;w=v.reshape(-1,2*k);w[:,k:]^=w[:,:k]
    return v
def bits(v):return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def insert(piv,z):
    while z:
        k=z.bit_length()-1
        if k not in piv:piv[k]=z;return
        z^=piv[k]

class Model:
    def __init__(self,n,m,N=None):
        self.n,self.m,self.d=n,m,n*m
        self.L=1<<self.d
        self.q,self.mt,self.inv,self.tr=field(m)
        self.N=self.q if N is None else N
        self.poles=range(self.N)
        xs=np.arange(self.L,dtype=np.uint32)
        self.coeffs=[((xs>>(j*m))&(self.q-1)).astype(np.uint8) for j in range(n)]
        self.deg=np.fromiter((i.bit_count() for i in range(self.L)),np.uint8,self.L)
        self.pv=[];self.dv=[]
        for a in range(self.q):
            p=[1]
            for j in range(n):p.append(int(self.mt[p[-1],a]))
            self.pv.append(p)
        self.raw=[];self.zero=[];self.val=np.ones(self.L,dtype=bool)
        for a in self.poles:
            p,v=self.evaluate(a)
            f=self.tr[self.mt[v,self.inv[p]]]
            self.raw.append(anf(f,self.d))
            self.zero.append(anf((p==0).astype(np.uint8),self.d))
        for a in range(self.q):
            p,_=self.evaluate(a)
            self.val&=p!=0
        self.chosen=next(int(i) for i in np.flatnonzero(self.val) if self.is_irreducible(int(i)))
        self.y=[];self.match=np.ones(self.L,dtype=bool)
        for a in self.poles:
            p,v=self.evaluate(a)
            y=int(self.tr[self.mt[v[self.chosen],self.inv[p[self.chosen]]]])
            self.y.append(y)
            self.match&=(p!=0)&(self.tr[self.mt[v,self.inv[p]]]==y)
    def evaluate(self,a):
        ap=self.pv[a];p=np.full(self.L,ap[self.n],dtype=np.uint8)
        v=np.full(self.L,ap[self.n-1] if self.n&1 else 0,dtype=np.uint8)
        for j,c in enumerate(self.coeffs):
            p^=self.mt[c,ap[j]]
            if j&1:v^=self.mt[c,ap[j-1]]
        return p,v
    def is_irreducible(self,x):
        if not self.val[x]:return False
        if self.n<4:return True
        assert self.n==4
        orig=[(x>>(j*self.m))&(self.q-1) for j in range(self.n)]+[1]
        for b,c in product(range(self.q),range(1,self.q)):
            coef=orig[:]
            for j in range(self.n,1,-1):
                r=coef[j];coef[j]^=r
                coef[j-1]^=int(self.mt[r,b]);coef[j-2]^=int(self.mt[r,c])
            if not (coef[0]|coef[1]):return False
        return True
    def raw_ranks(self):
        top=np.flatnonzero(self.deg==self.m)
        whole=np.flatnonzero(self.deg<=self.m)
        assert all(not np.any(r[self.deg>self.m]) and np.any(r[top]) for r in self.raw+self.zero)
        ranks=[]
        for ids in (top,whole):
            piv={}
            for r in self.raw:insert(piv,bits(r[ids]))
            ranks.append(len(piv))
        return tuple(ranks)
    def xl(self,D):
        order=np.concatenate([np.flatnonzero(self.deg==k) for k in range(D+1)])
        pos=np.full(self.L,-1,dtype=np.int32);pos[order]=np.arange(len(order),dtype=np.int32)
        mults=np.flatnonzero(self.deg<=D-self.m)
        piv={};generated=0
        for f,g,y in zip(self.raw,self.zero,self.y):
            f=f.copy();f[0]^=y
            for row in (f,g):
                terms=np.flatnonzero(row)
                for u in mults:
                    generated+=1
                    dest=pos[terms|u]
                    # XOR reduction of all coefficients at coinciding product masks.
                    counts=np.bincount(dest,minlength=len(order))&1
                    insert(piv,bits(counts.astype(np.uint8)))
        assert 0 not in piv
        linear=sum(int(self.deg[order[k]])<=1 for k in piv)
        if linear==self.d:
            # All degree-one pivots recover the actual coefficient bits.
            solution=1
            for k in sorted(piv):
                if self.deg[order[k]]==1 and (piv[k]&solution).bit_count()%2:
                    solution|=1<<k
            recovered=sum(int(order[k]) for k in range(1,self.d+1) if solution>>k&1)
            assert recovered==self.chosen
        return generated,len(order),len(piv),linear

def run():
    expected={
      (2,6,None):((32,63),1,{6:(128,2510,127,0),7:(1664,3302,1036,12)}),
      (3,4,None):((15,16),1,{4:(32,794,32,0),5:(416,1586,352,8),6:(2528,2510,1681,12)}),
      (4,3,None):((8,8),7,{3:(16,299,16,0),4:(208,794,184,3),5:(1264,1586,994,3)}),
      (4,4,None):((16,16),3,{4:(32,2517,32,0),5:(544,6885,479,3)}),
      (3,6,None):((63,64),1,{6:(128,31180,128,0)})
    }
    checks=0
    for (n,m,N),(rk,matching,Ds) in expected.items():
        M=Model(n,m,N)
        R=M.raw_ranks()
        assert R==rk;checks+=1
        assert int(M.match.sum())==matching;checks+=1
        print("decoding raw",n,m,"N",M.N,"ranks",R,"chosen",M.chosen,"matching",matching,flush=True)
        for D,target in Ds.items():
            value=M.xl(D);assert value==target;checks+=1
            print("XL",n,m,D,value,flush=True)
    # Genuine finite interior with N>d (d=20, n=4, m=5, 22 of 32 H poles).
    M=Model(4,5,22); R=M.raw_ranks()
    assert R==(22,22) and M.chosen==33 and int(M.match.sum())==2 and int((M.match&M.val).sum())==2;checks+=1
    print("truncated core d20 n4 m5 N22 raw",R,"chosen",M.chosen,
        "marked-root-free matching",int(M.match.sum()),"all-H-root-free",int((M.match&M.val).sum()),flush=True)
    for D,expected_result in [(5,(44,21700,44,0)),(6,(924,60460,814,0))]:
        result=M.xl(D);assert result==expected_result;checks+=1
        print("XL truncated",D,result,flush=True)
    return checks
if __name__=="__main__":print("decoding checks",run())
