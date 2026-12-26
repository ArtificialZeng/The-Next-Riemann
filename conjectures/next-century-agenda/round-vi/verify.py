#!/usr/bin/env python3
"""Exact, targeted calibrations; NOT a proof of either conjecture."""
from fractions import Fraction as F
from math import comb, factorial, prod
from itertools import product

def mul_poly(a, b, n):
    result = [0]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j <= n:
                result[i+j] += x*y
    return result

def gauge():
    # c(T) = (1+h)^6 (1+2h)^(-2), through degree 3.
    c = mul_poly([comb(6,j) for j in range(4)],
                 [(-1)**j*(j+1)*2**j for j in range(4)], 3)
    assert c == [1,2,3,0]
    degree = 2*2
    chern = (degree*c[1]**3, degree*c[1]*c[2], degree*c[3])
    assert chern == (32,24,0)
    # Lefschetz + Poincare duality + Euler characteristic.
    b3 = 4-chern[-1]
    assert b3 == 4
    # RR dimension for a coprime rank-2 genus-2 fixed determinant moduli.
    assert (2**2-1)*(2-1) == 3
    # Derived point q exterior generators: total graded dimensions.
    assert [comb(4,i) for i in range(5)] == [1,4,6,4,1]
    assert sum(comb(4,i) for i in range(5)) == 16
    print("FSDGU: c(T)=[1,2,3,0]; Chern numbers=(32,24,0); b3=4; virtual obstruction test q=4.")

def det(a):
    n=len(a)
    a = [[F(x) for x in row] for row in a]
    result=F(1)
    for i in range(n):
        pivot=next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None: return F(0)
        if pivot != i: a[i],a[pivot]=a[pivot],a[i]; result=-result
        val=a[i][i]; result*=val
        for j in range(i+1,n):
            r=a[j][i]/val
            for k in range(i,n): a[j][k]-=r*a[i][k]
    return result

def basis(simplex):
    return [[v[i]-simplex[0][i] for v in simplex[1:]] for i in range(len(simplex)-1)]

def vol(s):
    return abs(det(basis(s)))/factorial(len(s)-1)

def inv(a):
    n=len(a)
    a=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i]
        val=a[i][i]; a[i]=[x/val for x in a[i]]
        for j in range(n):
            if j!=i:
                val=a[j][i]; a[j]=[x-val*y for x,y in zip(a[j],a[i])]
    return [row[n:] for row in a]

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def affine_check(source,target):
    a=matmul(basis(target),inv(basis(source)))
    assert abs(det(a)) == 1
    offset=[y-sum(x*z for x,z in zip(row,source[0])) for y,row in zip(target[0],a)]
    for x,y in zip(source,target):
        assert tuple(t+sum(u*v for u,v in zip(row,x)) for t,row in zip(offset,a)) == y

def simplex(d,v,offset):
    zero=(F(offset),)+(F(0),)*(d-1)
    vertices=[zero]
    for i in range(d):
        vi=list(zero);vi[i]+=v*factorial(d) if i==0 else 1
        vertices.append(tuple(vi))
    assert vol(vertices)==v
    return tuple(vertices)

def cut(s,w):
    v=vol(s); t=w/v
    assert 0<t<1
    p=tuple(a+t*(b-a) for a,b in zip(s[0],s[1]))
    left=(s[0],p)+s[2:];right=(p,s[1])+s[2:]
    assert vol(left)==w
    assert vol(right)==v-w
    return left,right

def transport(d,weights_a,weights_b):
    assert sum(weights_a)==sum(weights_b)
    a=[simplex(d,v,10*j) for j,v in enumerate(weights_a)]
    b=[simplex(d,v,10*j+100) for j,v in enumerate(weights_b)]
    count=0; total=F(0)
    while a and b:
        x,y=a.pop(0),b.pop(0)
        vx,vy=vol(x),vol(y)
        if vx>vy: x,r=cut(x,vy); a.insert(0,r)
        if vy>vx: y,r=cut(y,vx); b.insert(0,r)
        assert vol(x)==vol(y)
        affine_check(x,y); count+=1; total+=vol(x)
    assert not a and not b and total==sum(weights_a)
    assert count<=len(weights_a)+len(weights_b)-1
    return count,total

def curved_shear():
    # Polynomial in x encoded by exact coefficient list; integrate 1+x^2.
    coeff=[F(1),F(0),F(1)]
    integral=sum(v/F(i+1) for i,v in enumerate(coeff))
    assert integral==F(4,3)
    # Coordinates x and y+c+x^2: determinant 1 + 0*x + 0*x^2 symbolically.
    # Matrix entries are polynomials in x: [[1,0],[2*x,1]].
    a,b,c,d=[1],[0],[0,2],[1]
    ad=mul_poly(a,d,3); bc=mul_poly(b,c,3)
    assert [x-y for x,y in zip(ad,bc)]==[1,0,0,0]
    # Check identities of each endpoint polynomial after the two shears.
    low_source1=(0,0,0);high_source1=(1,0,0)
    low_source2=(1,0,0);high_source2=(1,0,1)
    plus=lambda a,b:tuple(x+y for x,y in zip(a,b))
    assert plus(low_source1,(0,0,1))==(0,0,1)
    assert plus(high_source1,(0,0,1))==(1,0,1)
    assert plus(low_source2,(1,0,1))==(2,0,1)
    assert plus(high_source2,(1,0,1))==(2,0,2)
    return integral

def period():
    cases=[(2,[F(1,2),F(1,3),F(1,6)],[F(1,4),F(3,4)]),
           (3,[F(2,7),F(5,7)],[F(1,3),F(1,3),F(1,3)])]
    for dim,a,b in cases:
        charts,volume=transport(dim,a,b)
        print(f"QPT: dimension={dim}, simplex pairs={charts}, exact total volume={volume}.")
    print(f"QPT: curved Nash shear determinant=1, exact area={curved_shear()}.")
    for n in [1,4,10]:
        parts=2**n
        assert parts*F(1,4)**n==F(1,2)**n
        print(f"QPT: n={n}, sharp connected-chart count={parts}.")

def mul(g,h,p,heis):
    a,b,c=g; x,y,z=h
    return ((a+x)%p,(b+y)%p,(c+z+(a*y if heis else 0))%p)

def cycles(g,G,p,heis):
    seen=set(); count=[]
    for h in G:
        if h in seen: continue
        length=0; t=h
        while t not in seen:
            seen.add(t); length+=1;t=mul(g,t,p,heis)
        count.append(length)
    return tuple(sorted(count))

def spectral():
    # One small exact model checks the algebraic no-go proof, not a search for impact.
    p=3; G=list(product(range(p),repeat=3)); identity=(0,0,0)
    for heis in [False,True]:
        for g in G:
            expected=(1,)*p**3 if g==identity else (p,)*p**2
            assert cycles(g,G,p,heis)==expected
        pairs=sum(mul(g,h,p,heis)==mul(h,g,p,heis) for g in G for h in G)
        probability=F(pairs,len(G)**2)
        assert probability==(F(1,p)+F(1,p*p)-F(1,p**3) if heis else 1)
        print(f"Rejected Frobenius reconstruction: p={p}, heisenberg={heis}, commuting probability={probability}, common cycle distribution confirmed.")

if __name__=="__main__":
    gauge(); period(); spectral()
    print("PASS: targeted exact calibrations. No universal conjecture proved or tested by finite enumeration.")
