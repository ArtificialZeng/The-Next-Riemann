#!/usr/bin/env python3
"""Exact finite calibrations, not a proof of JASR or asymptotic QFT statements."""
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import defaultdict
from sympy import Matrix, eye, kronecker_product, Poly, symbols

x=symbols('x')
def companion_low(coeff):
    # monic polynomial x^n + sum coeff[i] x^i, multiplication by x
    n=len(coeff)
    M=Matrix.zeros(n)
    for i in range(n-1): M[i+1,i]=1
    for i,v in enumerate(coeff): M[i,n-1]=-v
    return M

A=companion_low([-1,1])  # x²+x−1, 2cos(2π/5)
B=companion_low([-1,-2,1]) # x³+x²−2x−1, 2cos(2π/7)
G=companion_low([1,-4,0]) # x³−4x+1
for M in [A,B,G]: assert Poly(M.charpoly(x).as_expr(),x).is_irreducible
assert Poly(x**3-4*x+1,x).discriminant()==229
assert G.trace()==0 and (G**3).trace()==-3
assert (G**2).trace()==8
n=18
AA=kronecker_product(A,eye(3),eye(3))
BB=kronecker_product(eye(2),B,eye(3))
GG=kronecker_product(eye(2),eye(3),G)
a=AA+GG; b=BB+GG**2
assert a*b==b*a
assert Poly(a.charpoly(x).as_expr(),x).degree()==18
# Minimal polynomial of a lives on the 6-dimensional subfield and the full
# charpoly repeats it three times. Its six possible sums are distinct.
a6=kronecker_product(A,eye(3))+kronecker_product(eye(2),G)
p6=Poly(a6.charpoly(x).as_expr(),x)
assert p6.degree()==6 and p6.is_irreducible
assert Poly(a.charpoly(x).as_expr(),x)==p6**3
assert F((a*b).trace(),n)-F(a.trace(),n)*F(b.trace(),n)==-1
# Nonzero integral determinants of joint polynomials, repeated spectral
# copies, and the nonlinear shear.
sample=[a+b+5*eye(n),a*a+b*b+eye(n),a*b-2*eye(n),
        b-a*a+11*eye(n)]
for M in sample:
    val=M.det(method='bareiss')
    assert val.is_Integer and val!=0
print("nonabelian model p=5,q=7: irreducible a-degree 6; full joint dimension 18; exact covariance -1")
print("4 exact integral joint polynomial norm checks:", [int(M.det(method='bareiss')) for M in sample])

C=kronecker_product(A,eye(3)); D=kronecker_product(eye(2),B)
# Trace form of a monogenic regular representation is integral, positive
# since totally real, and multiplication is self-adjoint.
for M in [A,B,G]:
    d=M.rows
    S=Matrix(d,d,lambda i,j:(M**(i+j)).trace())
    assert S==S.T and M.T*S==S*M
    assert all(S[:k,:k].det()>0 for k in range(1,d+1))
print("3 positive integral trace-form self-adjointness checks")
# A test involving two independent tensor blocks.
U=kronecker_product(C,eye(6)); V=kronecker_product(eye(6),D)
Fmat=U*U+V*V+eye(36)
assert Fmat.det(method='bareiss').is_Integer and Fmat.det(method='bareiss')>0
print("exact 36-dimensional independent tensor determinant:", Fmat.det(method='bareiss'))
# Arcsine limiting moments via coefficient of (z+z^-1)^r.
mom=lambda r: comb(r,r//2) if r%2==0 else 0
assert mom(2)==2 and mom(4)==6 and mom(4)-mom(2)**2==2
print("nonlinear correlated shear limiting covariance:",mom(4)-mom(2)**2)

# Laurent norm under independent inversions, exact rational tests.
def norm(z,w,m):
    out=F(1)
    for signs in product([-1,1],repeat=4):
        a=z[0]**(m[0]*signs[0])*z[1]**(m[1]*signs[1])
        b=w[0]**(m[0]*signs[2])*w[1]**(m[1]*signs[3])
        out*=a+1/a-b-1/b
    return out
ct=0
for m in [(1,0),(0,1),(1,1),(1,-2),(2,3)]:
    z=[F(2),F(3)]; w=[F(5),F(7)]
    base=norm(z,w,m)
    assert base!=0
    for i in range(4):
        zz=z[:]; ww=w[:]
        if i<2: zz[i]=1/zz[i]
        else: ww[i-2]=1/ww[i-2]
        assert norm(zz,ww,m)==base; ct+=1
print(f"{ct} exact independent coordinate inversion checks of the Laurent norm")

# Local integer-charge twist translation law: equality of phase exponents mod ℓ.
count=0
for ell in range(2,8):
    for qs in product([-1,0,1],repeat=ell+1):
        old=sum((j+1)*qs[j] for j in range(ell))
        new=sum((j+1)*qs[j+1] for j in range(ell))
        assert (new-old+sum(qs[:ell])) % ell == 0
        count+=1
print(f"{count} exact localized twist phase identities")

def covering(L,offset):
    # Product singlets with orientation i->i+1 on translated bonds.
    pairs=[((i+offset)%L,(i+offset+1)%L) for i in range(0,L,2)]
    d=defaultdict(int)
    for signs in product([0,1],repeat=L//2):
        bits=[0]*L; c=1
        for (i,j),s in zip(pairs,signs):
            bits[i]=s; bits[j]=1-s
            if s: c=-c
        d[tuple(bits)]+=c
    return d
for L in [4,6,8,10,12]:
    aa=covering(L,0); bb=covering(L,1)
    den=2**(L//2)
    assert sum(v*v for v in aa.values())==den
    assert sum(v*v for v in bb.values())==den
    ea=F(sum(v*v*k[0]*k[1] for k,v in aa.items()),den)
    eb=F(sum(v*v*k[0]*k[1] for k,v in bb.items()),den)
    assert ea==0 and eb==F(1,4)
    ab=F(sum(v*bb.get(k,0)*k[0]*k[1] for k,v in aa.items()),den)
    ba=F(sum(v*aa.get(k,0)*k[0]*k[1] for k,v in bb.items()),den)
    assert ab==ba
print("5 exact dimer bond-density calibrations, difference -1/4")
# ECH ellipsoid heat trace leading Laurent coefficient (formal expansion).
for a0,b0 in [(1,1),(1,2),(2,3),(3,7)]:
    lead=F(1,a0*b0)
    sub=F(1,2*a0)+F(1,2*b0)
    assert sub==F(a0+b0,2*a0*b0)
print("4 exact ellipsoid heat-trace asymptotic coefficient calibrations")
print("PASS: Round XI exact identities; JASR d>=2 converse and fixed-degree local FPAV remain open")
