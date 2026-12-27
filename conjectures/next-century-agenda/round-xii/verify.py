#!/usr/bin/env python3
"""Exact finite regression checks; not proofs of continuum theorems."""
from fractions import Fraction as Q
from itertools import product
from math import comb,ceil,acosh,exp,sqrt
import sympy as s

checks = 0
def check(c):
    global checks
    assert c
    checks += 1

# Fekete exponent identity and dimension loss.
for d in range(1,7):
    for m in range(1,16):
        N=comb(m+d,d)
        check(sum(i*comb(i+d-1,d-1) for i in range(m+1))*(d+1)==d*m*N)
        for r in range(1,m+1):
            check(N-comb(m-r+d,d)>0)

# Base-M monomial map, Chebyshev identities and test-list obstruction.
t,z=s.symbols('t z')
C=[s.Integer(2),t]
for j in range(2,19):
    C.append(s.expand(t*C[-1]-C[-2]))
for n in range(1,19):
    check(s.expand(C[n].subs(t,z+1/z)-z**n-z**(-n))==0)
for d in range(2,5):
    for M in range(2,8):
        degrees=[sum(a*M**j for j,a in enumerate(v)) for v in product(range(M), repeat=d)]
        check(len(set(degrees))==M**d)
b=2*acosh(1+0.0001/2)
check(4*sqrt(b)*exp(b)<0.578)
print("JASR capacity / finite-polynomial / near-cube calibrations passed:",checks)

# Exact toric leading coefficients.
start=checks
for d in range(3,13):
    n=d-1; full=(1<<n)-1
    c={0:Q(1)}
    for mask in range(1,full+1):
        runs=(mask & ~(mask<<1)).bit_count()
        E=2*runs
        c[mask]=sum(c[mask^(1<<i)] for i in range(n) if mask>>i&1)/E
        check(c[mask]>0)
    lead=sum(c[mask]*c[full^mask] for mask in range(full+1))
    check(lead>0)
    if d in (3,4,6,10,12):
        print(f"toric d={d}: leading coefficient C={lead}")
# Traceless curvature of exact elementary band.
X=s.Matrix([[0,1],[1,0]]); Y=s.Matrix([[0,-s.I],[s.I,0]]); Z=s.diag(1,-1)
P=s.kronecker_product(s.eye(2),s.diag(1,0))
a=-s.kronecker_product(s.eye(2),X)
bmat=-s.kronecker_product(Z,Y)
check(P*(a*bmat-bmat*a)*P==2*s.I*s.kronecker_product(Z,s.diag(1,0)))
check(2*Q(4,3)**2*Q(3,2)*Q(32,9)**2 < 68)
for d in range(1,50):
    for k in range(1,11):
        r=max(0,ceil(d/k)-2)
        for j in range(r):
            check(k*(j+2)<d)
print("Quantum exact calibrations / order tests passed:",checks-start)

start=checks
# Geodesic counts using rational multiples of pi, no near-threshold float.
for m in range(2,8):
    for h in range(0,20):
        alpha=Q(4*h+1,2)
        check((m-1)*sum(j<alpha for j in range(1,2*h+3))==(m-1)*2*h)
        if h:
            check((m-1)*sum(abs(j)<h for j in range(-h-1,h+2))==(m-1)*(2*h-1))
for beta in [Q(-1), Q(1,2),Q(1),Q(2),Q(3)]:
    mat=s.Matrix([[1-beta,-1],[-1,1-beta]])
    check(set(mat.eigenvals())=={s.Rational(-beta),s.Rational(2-beta)})
# Block completion determinant and inertia on exact small matrices.
for a0 in range(-3,4):
    for h in range(1,6):
        for cross in range(-3,4):
            mat=s.Matrix([[a0,cross],[cross,h]])
            eff=Q(a0)-Q(cross**2,h)
            # h>0 and determinant=h*Schur; trace positive if eff>=0.
            check(mat.det()==h*eff)
            check(eff<0 or mat.trace()>0)
print("Neck spectral / Robin / Schur calibrations passed:",checks-start)
print("Total finite calibration assertions:",checks)
print("Open conjectures and analytic proof hypotheses are not decided by these checks.")
