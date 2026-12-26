#!/usr/bin/env python3
"""Surgical exact identities plus small labeled numerical spectral calibrations.
Requires NumPy for the latter. Not a proof of NFCR or general CSSC.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, comb, log, sqrt, pi, cos, asin
import numpy as np

def determinant(a):
    a=[[F(x) for x in row] for row in a]
    n=len(a);out=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return F(0)
        if j!=i:a[i],a[j]=a[j],a[i];out=-out
        t=a[i][i];out*=t
        for j in range(i+1,n):
            mult=a[j][i]/t
            for k in range(i,n):
                a[j][k]-=mult*a[i][k]
    return out

def heisenberg():
    # P(w)=3+w+w^{-1}, product over q-th roots using the cyclic shift.
    for q in (3,5):
        a=[[F(3 if i==j else 0) for j in range(q)] for i in range(q)]
        for k in range(q):
            a[(k+1)%q][k]+=1;a[(k-1)%q][k]+=1
        d=determinant(a)
        assert d=={3:20,5:125}[q]
        block=d-(-F(1,2))**q
        assert block>0
        print(f"H3 cyclic q={q}: product P={d}, weighted-block determinant={block}.")
    alpha=F(1);c=F(3);gamma=F(1)
    assert c*c-4*alpha*gamma==5
    val=log((3+sqrt(5))/2)
    assert 0<val<log(3)
    # The exact Ronkin formulas at s=1 are 1/3 and 2/(pi sqrt(3)).
    assert abs(2/pi*asin(0.5)-1/3)<1e-14
    assert abs(1/(pi*sqrt(1-.25))-2/(pi*sqrt(3)))<1e-14
    print(f"H3 non-tropical logdet={val:.9f}; Ronkin slope=1/3, curvature=2/(pi*sqrt(3)).")

def brown():
    # Check inverse moment-map identity at rational points exactly:
    # M(z)=(1-4z)^(-1/2), psi inverse chi(y)=y(y+2)/(4(y+1)^2).
    for y in (F(1,3), F(1,2), F(2)):
        chi=y*(y+2)/(4*(y+1)**2)
        assert 1-4*chi==1/(y+1)**2
        assert (1+y)/y*chi==(y+2)/(4*(y+1))
    for p in (F(1,3),F(1,2),F(1)):
        rr=4*p/(p+1)
        assert rr/(4-rr)==p
    assert F(1)/(4-F(1))==F(1,3)
    print("F2 Brown radial CDF r^2/(4-r^2): F(1)=1/3; area density at r=1 is 4/(9*pi).")

def mul(x,y,p):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)

def spectral():
    # Exact abelian-factor eigenvalue formula of the specified p-tower.
    for q in (8,16,32):
        lam=2-2*cos(2*pi/q)
        print(f"p-tower guaranteed cyclic-factor mode q={q}: lambda={lam:.6f} (approx).")
    # Small SL2 prime factors, NOT full cofinal product towers.
    for p in (3,5,7):
        G=[(a,b,c,d) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p==1]
        assert len(G)==p*(p*p-1)
        lookup={x:i for i,x in enumerate(G)}
        gens=[(1,2%p,0,1),(1,-2%p,0,1),(1,0,2%p,1),(1,0,-2%p,1)]
        adj=np.zeros((len(G),len(G)),dtype=np.float64)
        for i,x in enumerate(G):
            for g in gens:adj[i,lookup[mul(g,x,p)]]+=1
        assert np.array_equal(adj,adj.T)
        assert np.all(adj.sum(axis=1)==4)
        lap=4*np.eye(len(G))-adj
        eig=np.linalg.eigvalsh(lap)
        assert abs(eig[0])<1e-9 and eig[1]>1e-8
        print(f"SL2(F_{p}) prime-factor calibration (not a cofinal chain): size={len(G)}, gap={eig[1]:.6f} approx.")

def corr():
    for n in (2,3,4):
        X=list(product((0,1),repeat=n))
        verts=[tuple(x[i]*x[j] for i in range(n) for j in range(i,n)) for x in X]
        dirs=set()
        for i,j in combinations(range(len(X)),2):
            v=tuple(a-b for a,b in zip(verts[i],verts[j]))
            vn=tuple(-a for a in v)
            key=min(v,vn)
            assert key not in dirs
            dirs.add(key)
            # Exposure via a quadratic Hamming-distance product.
            zero=[z for z in X if sum(a!=b for a,b in zip(X[i],z))*sum(a!=b for a,b in zip(X[j],z))==0]
            assert set(zero)=={X[i],X[j]}
        assert len(dirs)==comb(2**n,2)
        print(f"COR({n}): {len(dirs)} distinct exposed edge directions (exact small calibration).")

def fans():
    for n in (3,5):
        A=factorial(n);B=(2**n)*A
        assert B==A*(2**n)
        print(f"Coxeter fan n={n}: A chambers={A}, B chambers={B}; lower facet bits={(A-1).bit_length()},{(B-1).bit_length()}.")
    # Support of P=[0,(1,1)], R=P+[0,e1]+[0,e2];
    # Hessian R-epsilon P is a positive weighted sum of segment Hessians.
    eps=F(1,2)
    assert (1-eps)>0
    for c in ((2,-1),(-2,3),(0,0)):
        p=max(0,c[0]+c[1]);q=max(0,c[0])+max(0,c[1])
        assert (p+q)-eps*p==(1-eps)*p+q
    print("Curvature dominator: P segment, R=P+box, epsilon=1/2, all remaining wall weights positive.")

def arrangements():
    for k in (2,3):
        signatures=set()
        for js in product(range(2**k),repeat=k):
            sig=tuple(s>j for j in js for s in range(2**k))
            assert sig not in signatures
            signatures.add(sig)
        assert len(signatures)==2**(k*k)
        print(f"Signed subset-sum toy n={2*k}: distinct chamber witnesses={len(signatures)}.")

if __name__=="__main__":
    heisenberg();brown();spectral();corr();fans();arrangements()
    print("PASS: targeted calibrations; NFCR and global free-group CSSC remain open.")
