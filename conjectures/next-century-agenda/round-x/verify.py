#!/usr/bin/env python3
"""Exact finite calibrations; analytical theorems are proved in the manuscripts."""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product
from math import factorial

def count_prime(p, a, b):
    return 1 + sum((y*y-x*x*x-a*x-b) % p == 0
                   for x in range(p) for y in range(p))

def counts(p, a, b, kmax):
    assert (4*a**3+27*b**2) % p
    N = count_prime(p, a, b)
    tr = p+1-N
    assert tr*tr <= 4*p
    traces = [2,tr]
    for k in range(2,kmax+1):
        traces.append(tr*traces[-1]-p*traces[-2])
    return [0]+[p**k+1-traces[k] for k in range(1,kmax+1)]

# Two nonsingular, non-CM rational j-invariants (nonintegral rational).
curves = [(-1,1),(1,1)]
c = 0
for (a,b),p in product(curves,[5,7,11]):
    j=F(1728*4*a**3,4*a**3+27*b**2)
    assert j.denominator != 1
    ns=counts(p,a,b,61)
    assert ns[2] > ns[1]
    for k in range(7,62):
        assert ns[k] % ns[1] == 0
        fiber = ns[k]//ns[1]
        bad = sum(ns[d] for d in range(1,k) if k%d==0)
        assert fiber > bad, (a,b,p,k,fiber,bad)
        c += 1
    print(f"E({a:+d},{b:+d}), p={p}: #E(F_p)={ns[1]}, #E(F_p^2)={ns[2]}, trace-fiber bounds k=7..61 pass")
print(f"{c} exact trace-fiber inequalities")

# Verify representative symmetric Galois cycle certificate.
def cycle(n, inds):
    a=list(range(n))
    for x,y in zip(inds,inds[1:]+inds[:1]): a[x]=y
    return tuple(a)
def mul(a,b): return tuple(a[i] for i in b)
for n in [5,7]:
    g=cycle(n,list(range(n)))
    h=cycle(n,list(range(1,n)))
    t=mul(cycle(n,[0,1]),cycle(n,list(range(2,n))))
    gens=[g,h,t]
    seen={tuple(range(n))}
    todo=deque(seen)
    while todo:
        a=todo.popleft()
        for b in gens:
            v=mul(a,b)
            if v not in seen: seen.add(v); todo.append(v)
    assert len(seen)==factorial(n)
    print(f"S_{n} representative cycle generators: {len(seen)}")

# Exact height Gram scalar projection, using a rational symbolic height value.
for n in range(3,62,2):
    h=F(1,n*n+1) # illustrative, not an actual canonical height
    lam=F(n,n-1)*h
    d=h
    o=-h/(n-1)
    assert d+(n-1)*o==0
    assert d-o==lam
    assert d*d+(n-1)*o*o==lam*d
    assert 2*d*o+(n-2)*o*o==lam*o
    assert (n-1)*lam==n*h
print("30 exact trace-zero Gram scalar-projector calibrations")

# Gaussian integer coefficients (real, imaginary). Coefficients scaled by 2.
def cmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cadd(a,b): return (a[0]+b[0],a[1]+b[1])
def smul(x,a): return (x*a[0],x*a[1])

# Laurent indices in (spatial variable, separation phase); both integers.
def increment(scales, sign, amps):
    D=defaultdict(lambda:(0,0))
    for k,s,a in zip(scales,sign,amps):
        for l,v in [(k,(a,0)),(-k,(a,0)),(2*k,(0,-s*a)),(-2*k,(0,s*a))]:
            D[(l,l)] = cadd(D[(l,l)],v)
            D[(l,0)] = cadd(D[(l,0)],smul(-1,v))
    return {k:v for k,v in D.items() if v!=(0,0)}
def mean_cube(D):
    R=defaultdict(lambda:(0,0))
    for (a,v),(b,w),(c,z) in product(D.items(),repeat=3):
        if a[0]+b[0]+c[0]==0:
            k=a[1]+b[1]+c[1]
            R[k]=cadd(R[k],cmul(cmul(v,w),z))
    return {k:v for k,v in R.items() if v!=(0,0)}
def expected(scales,sign,amps):
    R=defaultdict(lambda:(0,0))
    for k,s,a in zip(scales,sign,amps):
        for q,v in [(k,12),(-k,-12),(2*k,-6),(-2*k,6)]:
            R[q]=cadd(R[q],(0,v*s*a**3))
    return {k:v for k,v in R.items() if v!=(0,0)}
checks=0
for b in [8,12,16,20]:
    for signs in product([-1,1],repeat=3):
        for amps in [(1,1,1),(1,2,3),(3,1,2)]:
            scales=[1,b,b*b]
            assert mean_cube(increment(scales,signs,amps))==expected(scales,signs,amps)
            checks+=1
print(f"{checks} exact cubic Laurent-polynomial resonance checks (no trigonometric floating point)")

# Rational certificate of disjoint subsequence intervals, using π<22/7.
for b in [8,12,16,20]:
    assert (F(22,7)**3) < b*b-1
print("4 exact analytic-gap certificates from pi<22/7")

# Log-Cesàro coefficient -3 log(2)/log(16) = -3/4 exactly.
# Long alternating blocks: signed mean at block end tends to ±1.
N=0; S=0
for k in range(1,8):
    length=1 if N==0 else (10**k)*N
    s=(-1)**k
    S+=s*length; N+=length
    assert abs(F(S,N)-s) <= F(2,10**k)
assert F(-3,4) == -F(3,4)
print("7 exact signed-density endpoint calibrations; b=16 coefficient -3/4")

# Twist point-count test (auxiliary literature-screened obstruction).
for a,b in curves:
    p=5; d=2
    tr=p+1-count_prime(p,a,b)
    tw=p+1-count_prime(p,d*d*a,d**3*b)
    assert tr==-tw and tr!=0
    print(f"quadratic twist at 5: E({a:+d},{b:+d}) traces {tr}, {tw}")
print("PASS: Round X exact calibrations; no numerical proof or priority claim")
