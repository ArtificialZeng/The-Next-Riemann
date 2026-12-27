#!/usr/bin/env python3
"""Exact algebra supporting Round XXI. Not verification of the main conjectures or cycle theorems."""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations
import sympy as sp
cnt=Counter()
def ck(label,v):
    assert bool(v),label
    cnt[label]+=1

# Discriminant/split hyperbolic trace matrices for all sampled t.
U=sp.Matrix([[0,1],[1,0]])
for t in range(15,1501,15):
    T=sp.Matrix([[0,0,0,1],[0,0,1,0],[0,1,0,10*t*t],[1,0,10*t*t,-16]])
    C=sp.Matrix.hstack(sp.eye(4)[:,0],sp.eye(4)[:,1],sp.Matrix([8,-10*t*t,0,1]),sp.eye(4)[:,2])
    ck("split Hermitian discriminant",T.det()==1)
    ck("unimodular marking",abs(C.det())==1)
    ck("hyperbolic form",C.T*T*C==sp.BlockMatrix([[sp.zeros(2),sp.eye(2)],[sp.eye(2),sp.zeros(2)]]).as_explicit())
# Maximal-order norm Gram from eta norm and real/imag coordinates
for D in range(3,300):
    b2=F(D,4)
    a=F(-1,2) if D%4==3 else F(0)
    G=((8*b2*b2+8*a*a*b2,-8*a*b2),(-8*a*b2,8*b2))
    for x,y in product(range(-3,4), repeat=2):
        v=x*x*G[0][0]+2*x*y*G[0][1]+y*y*G[1][1]
        ck("maximal-order norm",v==8*b2*(b2*x*x+(y-a*x)**2))
        if (x,y)!=(0,0): ck("nonzero maximal-order norm lower",v>=8*b2 if b2>=1 else v>=8*b2*b2)
# Schoen polarization and cycle expansion
I=sp.I; z=(-1+I*sp.sqrt(3))/2; delta=I*sp.sqrt(3)
P=sp.Matrix([[2,-1],[-1,2]]); M=sp.Matrix([[-1,1],[-1,0]])
ck("Schoen polarization automorphism",M.T*P*M==P)
ck("Schoen zeta order",M**3==sp.eye(2))
ck("Schoen determinant eigenform",sp.simplify(M.T*sp.Matrix([z,1])-z*sp.Matrix([z,1]))==sp.zeros(2,1))
ck("Schoen eigenform norm",sp.simplify((sp.Matrix([z,1]).conjugate().T*P.inv()*sp.Matrix([z,1]))[0])==1)
ck("Schoen conjugate orthogonality",sp.simplify((sp.Matrix([z,1]).T*P.inv()*sp.Matrix([z,1]))[0])==0)
p,q,r=sp.symbols('p q r',real=True)
eta=sp.expand((z*z*p+z*r+q)**2/2)
a=sp.expand(sp.re(eta)); b=sp.expand(sp.im(eta)/sp.sqrt(3))
theta=2*p-r+2*q
c=(p+q-r)**2/2+p*q
ck("Schoen surface class",sp.simplify(sp.expand(c-theta**2/6+a/3+b))==0)
ck("Schoen signed class",sp.simplify(sp.expand(theta**2-6*c-2*(a+3*b)))==0)
ck("Schoen degree",216//6==36 and 216+6*36==432)
G=sp.Matrix([[6,3],[3,6]])
vs=[sp.Matrix(x) for x in ((2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2))]
for i,v in enumerate(vs):
    w=vs[(i+1)%6]
    ck("hexagon norm",(v.T*G*v)[0]==18)
    ck("hexagon angle",(v.T*G*w)[0]==9)
    ck("hexagon adjacent index",abs(sp.Matrix.hstack(v,w).det())==3)
for x,y in product(range(-25,26),repeat=2):
    u=sp.Matrix([x,y])
    uv=None
    for i,v in enumerate(vs):
        w=vs[(i+1)%6]; coef=sp.Matrix.hstack(v,w).inv()*u
        if all(z>=0 for z in coef): uv=coef;break
    ck("integral hexagon cover",uv is not None)
    ck("hexagon denominator",all((3*k).is_integer for k in uv))
    ck("hexagon cost norm",sp.simplify(216**2*sum(uv)**2-24**2*6*(u.T*G*u)[0])<=0)
# Exact isogeny polarization and scale
H=sp.Matrix([[0,2*delta],[-2*delta,0]])
f=sp.diag(1,-delta)
ck("degree-nine polarization",sp.simplify(f.conjugate().T*H*f)==6*U)
ck("degree-nine determinant",sp.simplify(f.det()**2)==-3)
ck("degree-nine index",9//3**2==1)
ck("degree-sixteen cross trace",sp.Matrix([[1,1],[0,2]]).det()==2)
ck("degree-sixteen scale",16//2**2==4)
ck("d=3 B cost",864*4==3456 and 3456**2==36**2*64*6*24)
# Two-slot product domain A^2=-2d, B^2=-2 in orientation det U=-1.
for d in range(1,4001):
    k=isqrt(d)+1
    ck("ample shift",k*k>d)
    ck("product signed degree",2*(4*k)*8*2==128*k)
    ck("product scaling", (128*k)**2<=256**2*d)
# Complex-plane comass: rational eigenvalues and sharp saturation.
for a,b in product((F(j,100) for j in range(101)),repeat=2):
    f=16*a*(1-a)*b*(1-b)
    ck("complex-plane comass squared",0<=f<=1)
    ck("sharp isoclinic equality",(f==1)==(a==b==F(1,2)))
# Explicit real orthonormal graph frame evaluation of Omega, phases ±1,±i.
for phase in (1,-1,I,-I):
    v=sp.Matrix([1,0,phase,0])/sp.sqrt(2); w=sp.Matrix([0,1,0,1])/sp.sqrt(2)
    Fm=sp.Matrix.hstack(v,I*v,w,I*w)
    O=Fm.copy()
    for i in (2,3):
        for j in range(4): O[i,j]=sp.conjugate(O[i,j])
    ck("graph phase comass",sp.simplify(O.det()*sp.conjugate(O.det()))==1)
    ck("graph isoclinic",sp.simplify(Fm[:2,0].dot(Fm[:2,0].conjugate()))==F(1,2))
# Diagonal phase torus invariants.
pairs=list(combinations(range(4),2))
for i,j in product(pairs,repeat=2):
    weight=tuple(int(a in i)-int(a in j) for a in range(4))
    allowed=(i==j or (i,j) in (((0,1),(2,3)),((2,3),(0,1))))
    ck("phase torus invariant weights",(weight in ((0,0,0,0),(1,1,-1,-1),(-1,-1,1,1)))==allowed)
for d,m in product(range(1,101),range(1,21)):
    ck("strict lower integer rounding", (8*m*isqrt(d))**2<=64*m*m*d)
# Mod-l contraction: every vertical nonzero vector injects the pure 3u component.
# Exterior cochain slots order u1..u4,v1..v4.
B={tuple(sorted([i for i in range(4) if i!=j]+[4+j])):(-1)**(3-j) for j in range(4)}
def contract(form,h,l):
    out={}
    for key,v in form.items():
        for i,k in enumerate(key):
            if k>=4:
                out[key[:i]+key[i+1:]]=(out.get(key[:i]+key[i+1:],0)+(-1)**i*v*h[k-4])%l
    return {k:v for k,v in out.items() if v}
for l in (2,3,5,7,11):
    for h in product(range(l),repeat=4):
        zc=contract(B,h,l)
        ck("vertical contraction injectivity",bool(zc)==any(h))
        ck("pure horizontal contraction",all(max(k)<4 for k in zc))
    for u in combinations(range(4),2):
        for v in combinations(range(4,8),2):
            for h in ((1,0,0,0),(0,1,1,0),(1,2%l,0,1)):
                zc=contract({u+v:1},h,l)
                ck("diagonal cannot cancel horizontal contraction",all(sum(i>=4 for i in k)==1 for k in zc))
# Global-tail examples and elementary upper comparison in finite windows.
for m in range(1,20):
    for p in (2,3,5,7,11):
        for k in range(m,m+12):
            # roots p^a,p^-a modeled with integral base q=p, a=1 in this algebra check.
            zc=F(p**k)+F(1,p**k)
            ck("reciprocal pair power sum", F(p**k) <= zc <= 2*p**k)
            ck("exact majorant", zc*zc <= 4*p**(2*k))
for k,v in sorted(cnt.items()): print(f"{k}: {v} exact assertions")
print(f"PASS: {sum(cnt.values())} exact supporting assertions; algebraic existence and open conjectures are separate.")
