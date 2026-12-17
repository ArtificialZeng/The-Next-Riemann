"""Symbolic identities, rational bounds and numerical stress tests. Python 3."""
import math
import sys
import scipy
from fractions import Fraction as Q
import sympy as s
import numpy as np
from scipy.integrate import quad
from scipy.special import expit
from numpy.polynomial.legendre import leggauss
print(sys.version.split()[0], "numpy", np.__version__, "scipy", scipy.__version__, "sympy", s.__version__)

A, B, u, v, k = s.symbols("A B u v k",positive=True)
F = s.Function('F')(A,B)
r = (B-A)/2
components = []
for i in A,B:
    components.append(s.factor(-2*(r.diff(i,2)+r.diff(i)*F.diff(i)/F)/r))
mixed=(1-F)/(2*F*r*r)
assert s.factor(components[0]-2*F.diff(A)/((B-A)*F))==0
assert s.factor(components[1]+2*F.diff(B)/((B-A)*F))==0
assert s.factor((components[0]*components[1]-mixed**2)*(B-A)**2*F**2/4+
                F.diff(A)*F.diff(B)+(1-F)**2/(B-A)**2)==0
print("Symbolic: both stress diagonals and determinant residuals vanish.")

# Rational form of the tanh solution, X=exp(2k(u-1/2)), Y=exp(2k(v-1/2)).
X,Y,d=s.symbols("X Y d",positive=True)
def du(f): return 2*k*X*f.diff(X)-f.diff(d)
def dv(f): return 2*k*Y*f.diff(Y)+f.diff(d)
f=(X-1)/(X+1)
g=(Y-1)/(Y+1)
R=(g-f)/2
w=(2*R/d)**2
D=k*(Y+X)/(Y-X)-1/d
F0=4*k**2*d**2*X*Y/(Y-X)**2
assert s.factor(-4*du(R)*dv(R)/w-F0)==0
for der,P in ((du,f),(dv,g)):
    assert s.factor(-2*(der(der(R))-der(R)*der(w)/w)/R - 2*der(P)*D/R)==0
assert s.factor((2*du(f)*D/R)*(2*dv(g)*D/R)/(w*(1-F0)/(2*R**2))**2-
                4*d**2*D**2*F0/(1-F0)**2)==0
print("Symbolic: compactness, both tanh stress components and pressure ratio squared verified.")

# Cross-ratio kernel, changes of variables and rational constant bounds.
x,y,z,t,p=s.symbols("x y z t p",positive=True)
logcr=s.log((z-x)*y/((y-x)*z))
assert s.simplify(logcr.diff(x,z)-1/(z-x)**2)==0
assert s.simplify(logcr.diff(x,y)+1/(y-x)**2)==0
aa,bb=x*t*t,x/p**2
assert s.factor(2*s.sqrt(bb/aa)/(bb-aa)**2*(2*x*t)*(2*x/p**3)-8/(1-t**2*p**2)**2)==0
prim=(p/(1-p**2)+s.atanh(p))/2
assert s.simplify(prim.diff(p)-1/(1-p**2)**2)==0
# sqrt(2)<3/2 and atanh(1/sqrt(2))=log(1+sqrt(2))<1 since e>5/2
assert Q(3,2)**2>2 and sum(Q(1,math.factorial(j)) for j in range(4))>Q(5,2)
assert sum(Q(8**j,math.factorial(j)) for j in range(10))>4*8**3
assert Q(1,4)/(1+Q(1,64))>Q(1,16)
assert Q(1,16)+Q(1,2)/(1-Q(1,64))<1
print("Exact: cross-ratio derivatives, integration kernel, primitive and rational margins verified.")

# Numerically integrate the actual contribution on the specified smaller set
# of rays, with moving bounds scaled to a fixed rectangle.
def price(n,q):
    sig0=expit(-n)
    scale=1-2*sig0
    def profile(t): return (expit(2*n*(t-.5))-sig0)/scale
    integral=quad(lambda t:(profile(t)/t)**2,0,q,points=[.5],
                  epsabs=2e-14,epsrel=1e-12)[0]
    return q*q*integral/profile(q)**3

def subvolume(n,order):
    nodes, weights=leggauss(order)
    total=0.
    for t,wt in zip(nodes,weights):
        Z=t/(8*n)
        for b,wb in zip(nodes,weights):
            impact=(3+b)/(4*n)
            cost=0.
            for a in [1+Z,1-Z]:
                q=(a*a+impact)/(2*a)
                assert .5<=q<=.5+1/n
                cost+=price(n,q)*a/(2*q)
            assert cost<640/n
            total+=wt*wb/cost**3
    return total*math.pi**2/(64*n*n)
print("Numerical checks only: k, exact-family lower bound, subvolume, subvolume/k, order difference")
for n in [8,16,32,64,128,256,512]:
    a,b=(subvolume(n,order) for order in (8,14))
    lower=math.pi**2*n/(16*640**3)
    assert min(a,b)>lower and abs(a-b)<1.e-7*b
    print("%4d  %.5e  %.9f  %.9f  %.3g"%(n,lower,b,b/n,abs(a-b)))
print("Passed. These tests do not certify the geometric arguments.")
