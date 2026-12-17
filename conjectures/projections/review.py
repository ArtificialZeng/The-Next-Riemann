"""Finite tests of selected formulas. No test here certifies a limit theorem."""
import math
import itertools
import platform
from fractions import Fraction
from statistics import NormalDist
import sympy as sp
import numpy as np

print("Python", platform.python_version(), "NumPy", np.__version__, "SymPy", sp.__version__)
Phi = NormalDist().cdf


def radial(s):
    b = math.sqrt(-s * math.log(s) / (1-s))
    return .5 + Phi(b / math.sqrt(s)) - Phi(b)


x = sp.symbols('x', positive=True)
h = 2*sp.sqrt(x*(1-x))
assert sp.simplify(sp.diff(h, x, 2) * (x*(1-x))**sp.Rational(3,2) + sp.Rational(1,2)) == 0
signs = (sp.exp(x/(1+x))+sp.exp(-x/(1-x)))/(2*sp.sqrt(1-x*x))
assert sp.series(signs, x, 0, 6).removeO().expand() == 1 + x**4/6
for j in range(1, 100):
    r = j/100
    assert radial(1-r)>radial(1-r*r)
print("Hellinger curvature, Gaussian-smoothed sign likelihood and 99 radial limits passed")
print("Half-dimensional ball vs normal: P %.10f, N %.10f" % (radial(.5), radial(.75)))
print("Matched v=1 %.10f, altered noise %.10f, skew pair %.10f" %
      (Phi(1), Phi(math.exp(-.5)), Phi(75/(128*math.sqrt(24)))))

# Exact slack in every C6 bound and final norm in (B) for selected fixed orders.
for d in range(3, 33):
    P = [1]
    for i in range(3*d):
        P.append(16*d*(P[-1]+1))
    eta = Fraction(1,12*d*P[-1])
    for p,R in zip(P,P[1:]):
        exponent = Fraction(p,2) - Fraction(R+1-p,4*d) + (R+1)*eta
        assert exponent < -1
    assert Fraction(1,2) - Fraction(3*d,3*d) + P[-1]*eta < 0
    assert Fraction(-1,d)+Fraction(3,8*d)<0
print("Compression remainder and summability exponents d=3,...,32 passed")

# Check a bivariate Appell integration formula in the original coordinates.
# This non-Gaussian finite law tests finite polynomial identities only.
X, Y, z, w = sp.symbols("X Y z w")
atoms = [(-2, 0, 2), (1, 2, 3), (1, -2, 3), (-1, 0, 2)]
def mean(poly):
    return sp.expand(sum(sp.Rational(c,10)*poly.subs({X:i,Y:j}) for i,j,c in atoms))
def fact(a):
    return math.prod(math.factorial(i) for i in a)
def mon(a):
    return X**a[0]*Y**a[1]
def grid(m):
    return [(i,s-i) for s in range(m+1) for i in range(s+1)]
W = {}
for a in grid(5):
    ans = mon(a)
    for b in W:
        if all(i<=j for i,j in zip(b,a)):
            diff = tuple(i-j for i,j in zip(a,b))
            ans -= sp.Rational(fact(a),fact(b)*fact(diff))*W[b]*mean(mon(diff))
    W[a] = sp.expand(ans)
assert mean(X)==0 and mean(Y)==0
poly = (X-2*Y)**5 + 2*X*Y + X**3+10
for a in grid(4)[1:]:
    out = sum(mean(W[a]*W[b])*mean(sp.diff(poly,X,b[0],Y,b[1]))/fact(b)
              for b in grid(5)[1:])
    assert mean(W[a]*poly)==out
print("Bivariate Appell integration against a degree-five test, rational check passed")

# Test the averaging identity in section 3 of removal.md on arbitrary arrays.
for k in range(1, 28):
    for H in range(0, k+1):
        def table(i,j):
            return i*i+13*j+j*i*i-j*j*j
        diag = sum(table(m,0)-table(0,m) for m in range(k,k+H+1))
        off = sum(table(i+1,m-1-i)-table(i,m-i)
                  for m in range(k,k+H+1) for i in range(m))
        assert diag==off
        rows = sum(table(k+H-j,j)-table(max(0,k-1-j),j) for j in range(k+H))
        summed = sum(table(i+1,m-1-i)-table(i,m-1-i)
                     for m in range(k,k+H+1) for i in range(m))
        assert rows==summed
print("Both telescoping identities k=1,...,27 passed")

# Exact Gaussian expectations for mixed sine products by exponent enumeration.
def sine_moment(freq, covariance):
    m = len(freq)
    val = 0j
    for signs in itertools.product((-1,1),repeat=m):
        t = np.array(signs)*freq
        val += math.prod(signs)*np.exp(-.5*t@covariance@t)/(2j)**m
    return val.real
for r in (.12,.35,.73):
    for q in (1.7,6.8):
        w0 = math.sqrt(q)
        for j in (1,2,3):
            eye = np.eye(j)
            cov = np.block([[eye,r*eye],[r*eye,r*eye]])
            actual = sine_moment(np.full(2*j,w0),cov)
            predicted = (.5*math.exp(-q*(1-r)/2)*(-math.expm1(-2*q*r)))**j
            assert abs(actual-predicted)<1e-12
print("Mixed sine coefficient at a diagonal projection block, 18 direct checks passed")

# Verify the matrix-beta transform in the oscillating example by quadrature.
nodes, weights = np.polynomial.hermite_e.hermegauss(55)
weights = weights/math.sqrt(2*math.pi)
for r in (.08,.2,.6):
    for q in (2.1,4.3,8.5):
        w0 = math.sqrt(q)
        Z = math.sqrt(r/2)*(nodes[:,None]+1j*nodes[None,:])
        mat = np.abs(np.sin(w0*Z)-w0*np.sin(Z))**2
        exact = math.sinh(q*r)-2*w0*math.sinh(w0*r)+q*math.sinh(r)
        assert abs(weights@mat@weights-exact)<1e-10
print("Oscillating-input transform vs Gauss-Hermite integration, nine checks passed")

# Work on a logarithmic scale. These are deterministic model parameters,
# not observations in n dimensions and not estimates of finite optimal accuracy.
print("log(n)  q       n*scalar signal energy   modified energy   n*3rd cumulant^2")
for logn in (100.,400.,1600.,6400.,25600.):
    alpha = 1/16
    r = 1/math.sqrt(logn)
    lo, hi=1.,2*logn
    for step in range(100):
        q = (lo+hi)/2
        if logn+2*math.log(alpha/q)-math.log(2)-q*(1-r)>0:
            lo=q
        else:
            hi=q
    w0=math.sqrt(q)
    def energy(t):
        def term(j):
            return math.exp(j*t-q*r)*(-math.expm1(-2*j*t))
        return term(q)-2*w0*term(w0)+q*term(1)
    assert abs(logn+2*math.log(alpha/q)-math.log(2)-q*(1-r))<1e-9
    print("%6d %9.3f   %.10f              %.10f      %.6g" %
          (logn,q,energy(r),energy(r/(1+r)),2*math.exp(-q*r)*q*(q-1)**2))
print("The last column compares one scalar input law with the Gaussian reference.")
print("Arithmetic checks only. No proof certification or independent review.")
