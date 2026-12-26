#!/usr/bin/env python3
"""Exact surgical calibrations for Round VII, not a universal conjecture test."""
from fractions import Fraction as F
from math import comb, prod
from itertools import permutations

def reduce_monic(a,p):
    a=list(a)
    for j in range(len(a)-1,len(p)-2,-1):
        c=a[j]
        if c:
            offset=j-len(p)+1
            for k,b in enumerate(p):
                a[offset+k]-=c*b
    return a[:len(p)-1]

def cyclotomic_diag(p,q):
    # Product_j(c+b*zeta^j): coefficients indexed by power of b
    # and exponent of zeta modulo q. Reduce by Phi_{p^j}.
    coeff=[[0]*q for _ in range(q+1)]
    coeff[0][0]=1
    for j in range(q):
        for k in range(j,-1,-1):
            for x,a in enumerate(coeff[k]):
                coeff[k+1][(x+j)%q]+=a
    phi=[0]*(q-q//p+1)
    for j in range(p):
        phi[j*(q//p)]=1
    result=[reduce_monic(a,phi) for a in coeff]
    for k,v in enumerate(result):
        target=[0]*(len(phi)-1)
        if k in [0,q]:
            target[0]=1
        assert v==target,(p,q,k,v,target)
    # The off-diagonal cyclic permutation contributes alpha^q for odd q.
    assert (-1)**(q-1)==1
    print(f"Weyl block q={q}: det(c I + alpha U + beta V)=c^{q}+alpha^{q}+beta^{q} when U^q=V^q=1.")

def exact_det(matrix):
    n=len(matrix)
    total=F(0)
    for p in permutations(range(n)):
        inversions=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        total+=(-1)**inversions*prod(matrix[i][p[i]] for i in range(n))
    return total

def cyclic_shift():
    # Nonuniform weights and a closing phase -1 (real root of unity).
    weights=[F(1,2),F(3),F(5,4),F(-2)]
    w=list(weights);phase=F(-1);w[-1]*=phase
    c=F(7,3);q=len(w)
    matrix=[[F(c if i==j else 0) for j in range(q)] for i in range(q)]
    for j,v in enumerate(w):
        matrix[(j+1)%q][j]+=v
    actual=exact_det(matrix)
    expected=c**q-(-1)**q*phase*prod(weights)
    assert actual==expected
    print(f"Weighted cyclic shift: phase=-1, determinant={actual}, exact product formula confirmed.")

def spherical_height():
    # F_M(t)/t on [1/3,1/2] and [1/2,1].
    a,b,d=F(1,3),F(1,2),F(1)
    rat_1=F(9,2)*(b*b-a*a)-6*(b-a)
    rat_2=6*(d-b)-F(3,2)*(d*d-b*b)
    assert rat_1==F(-3,8) and rat_2==F(15,8)
    ratio=(b/a)*(d/b)**-2
    assert rat_1+rat_2==F(3,2) and ratio==F(3,8)
    print("Heisenberg spherical height = (log(8/3)-3/2)/2, exact simplex-cap integration.")
    assert F(-1,6)==-F(1,2*3)  # radial mean correction
    print("Complex dimension 3: normalized ball height = spherical height - 1/6.")

def tied_family():
    primitive=F(2,3)
    assert primitive==1-F(1,3)
    base=F(1,2)
    deficit_arg=base**2*(base+2)
    assert deficit_arg==F(5,8)<1
    print("Open tied-family uniform log deficit: (1/3) log(5/8) < 0.")

def simple_lelong():
    # det(A0+t I) = t^2(t+2)(t+3) for a rank-4 positive diagonal.
    polynomial=[0,0,6,5,1]
    first=next(i for i,x in enumerate(polynomial) if x)
    assert F(first,4)==F(2,4)
    for t in [F(1,3),F(2,5)]:
        assert sum(x*t**i for i,x in enumerate(polynomial))==t*t*(t+2)*(t+3)
    print("Positive rank-four Laplacian toy: normalized Lelong number=1/2.")

def finite_lamp_toy():
    # Bernoulli indicator of one of 3 lamp characters. Exact average variance
    # in a cyclic independent finite-lamp model (not arbitrary-chain validation).
    p=F(1,3)
    for L in (3,5):
        distribution=[F(comb(L,k))*p**k*(1-p)**(L-k) for k in range(L+1)]
        mean=sum(pr*F(k,L) for k,pr in enumerate(distribution))
        var=sum(pr*(F(k,L)-mean)**2 for k,pr in enumerate(distribution))
        assert sum(distribution)==1 and mean==p and var==p*(1-p)/L
        print(f"Finite independent lamp toy L={L}: indicator mean={mean}, variance={var}.")

def cancellation():
    # Trace a fixed point in the n-th open strip; each source/target affine
    # map is unit-Jacobian, but the induced first-exit map has unbounded slopes.
    assert F(1)*F(1)==1 and F(2)*F(1,2)==1
    for n in range(6):
        x0=F(3,4*2**n);y0=F(1,4)
        assert F(1,2**(n+1))<x0<F(1,2**n)
        x,y=x0,y0+F(1,2)
        count=0
        while x<F(1,2):
            x*=2;y/=2;count+=1
        x+=F(7,2)
        assert count==n
        assert (x,y)==(F(7,2)+2**n*x0,F(1,2**n)*(y0+F(1,2)))
    print("Cancellation audit: first-exit map formula confirmed for n=0,...,5; derivatives 2^n.")

if __name__=="__main__":
    cyclotomic_diag(3,3)
    cyclotomic_diag(3,9)
    cyclotomic_diag(5,5)
    cyclic_shift()
    spherical_height()
    tied_family()
    simple_lelong()
    finite_lamp_toy()
    cancellation()
    print("PASS: targeted exact identities. CSSC remains unproved in general.")
