"""Selected exact identities and reproducible tests of Conjecture 05.

No network. The Gaussian integration below uses probabilists' Hermite
normalization and complex Gaussian variance one. It is not a formal proof.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, erf, factorial, prod, sqrt
import platform
import numpy as np
import sympy as s

print("Python", platform.python_version(), "NumPy", np.__version__, "SymPy", s.__version__)
seed = 512181
rng = np.random.default_rng(seed)


def equal(x, y=0):
    diff = s.factor(x-y)
    if diff != 0:
        raise AssertionError(diff)


def check_decisions():
    # Direct integration for two finite laws with asymmetric and singular cells.
    # The success difference is affine on each interval cut out by the two rules.
    f = [Q(v, 20) for v in (0, 5, 9, 3, 3)]
    g = [Q(v, 20) for v in (3, 7, 1, 9, 0)]
    predictions = [Q(v, 9) for v in (7, 0, 3, 8, 9)]
    total = second = triangular = sq = Q(0)
    for x, y, q in zip(f, g, predictions):
        p, mass = y/(x+y), (x+y)/2
        second += mass*p**2
        triangular += (x-y)**2/(x+y)
        sq += mass*(p-q)**2
        boundaries = sorted({Q(0), 1-p, 1-q, Q(1)})
        for left, right in zip(boundaries, boundaries[1:]):
            prior = (left+right)/2
            yes, no = prior*y, (1-prior)*x
            chosen = yes if prior > 1-q else no
            total += (right-left)*(max(yes, no)-chosen)
    assert total == sq and second == Q(1, 4)+triangular/8
    print("Integrated regret and triangular discrimination, rational check passed, R =", total)
    # Covariances of the limiting Wick powers, with prefix and two branches.
    t, u = s.symbols("t u", positive=True)
    trans = s.Matrix([[-1, 1, 0], [-1, 0, 1]])
    for order in range(3, 10):
        a, end = t**order, u**order
        overlap = s.Matrix([[1, s.sqrt(t/u), s.sqrt(t/u)],
                            [s.sqrt(t/u), 1, t/u], [s.sqrt(t/u), t/u, 1]])
        amp = s.diag(s.sqrt(a), s.sqrt(end), s.sqrt(end))
        cov = amp*overlap.applyfunc(lambda x: x**order)*amp
        for z in trans*cov*trans.T-(end-a)*s.eye(2):
            equal(z)
    print("Two continuation increments, covariance identity d=3,...,9 passed")


check_decisions()

a, t, h = s.symbols("a t h", real=True)
B = s.Matrix([[a, t], [t, h]])
I = s.eye(2)
J = s.diag(1, -1)
D = (1+a)*(1-h)+t**2
q = a+t**2/(1-h)
p = h-t**2/(1+a)
equal((I+B*J).det(), D)
K = (I+B*J).inv()*B
equal(K[0, 0], q/(1+q))
equal(K[1, 1], p/(1-p))
equal(K[0, 1], t/D)
equal((I-B).det(), (1-q)*(1-h))
equal(D, (1+q)*(1-h))
T = B.inv()-I
equal(s.Matrix([T[0, 0], T[0, 1], T[1, 1]]).jacobian([a, t, h]).det(), -B.det()**-3)
print("Gaussian two-copy kernel, determinant identities and beta-law Jacobian passed")

# Wick check of the mixed term at rI by exact polynomial integration.
x, y, r, e = s.symbols("x y r e", real=True)


def gaussian_moment(m):
    return 0 if m % 2 else s.factorial2(m-1)


for d in range(3, 10):
    z = (x+s.I*y)/s.sqrt(2)
    f = 1+e*z**d
    poly = s.Poly(s.expand(f*s.conjugate(f)), x, y)
    result = sum(c*gaussian_moment(i)*gaussian_moment(j)*r**((i+j)//2)
                 for (i, j), c in poly.terms() if (i+j) % 2 == 0)
    equal(result, 1+e**2*factorial(d)*r**d)
print("Hermite mixed term at rI for d=3,...,9 passed")

# Single-coordinate polarization, including non-Gaussian lower cumulants.
# X~Exp(1)-1 has Appell series (1-t) exp(t(x+1)).
def appell(j, X):
    return (X+1)**j-(j*(X+1)**(j-1) if j else 0)


def pol(V):
    d = len(V)
    return prod(v+1 for v in V)-sum(prod(v+1 for v in V[:i]+V[i+1:]) for i in range(d))


for d in range(3, 8):
    k = d+2
    n = 13
    X = Q(2, 5)
    Z = [Q(3*i-2, 17) for i in range(k)]
    left = sum(pol([n*z for z in R]) for R in combinations(Z, d))/n**d
    right = sum(Q(comb(k-j, d-j), n**(d-j))*appell(d-j, X)
                *sum(prod(z-X/n for z in R) for R in combinations(Z, j))
                for j in range(d+1))
    if left != right:
        raise AssertionError((left, right))
print("Appell statistic (D) vs conditional expansion (E), exact rational d=3,...,7 passed")

# Independent exact test of the full 2x2 identity, for an input on two
# coordinates f=(1+eps H4)(1+eps H4), remaining coordinates Gaussian.
# For n=8,k=4, use sequential sampling of the two diagonal entries and
# the off-diagonal entry of the Haar projection. Conditional on P11=u,
# P12=sqrt(u(1-u)) v, P22=(1-u)v^2+(1-v^2)w.
# u,v^2,w are independent beta(k/2,(n-k)/2), beta(1/2,(n-2)/2),
# beta((k-1)/2,(n-k-1)/2), from a uniform sphere and a residual plane.
def beta_moment(a2, b2, i, j=0):
    return prod(Q(a2+2*h, a2+b2+2*h) for h in range(i))*prod(
        Q(b2+2*h, a2+b2+2*i+2*h) for h in range(j))


def M(i, j, l, n=8, k=4):
    if j % 2:
        return Q(0)
    m = j//2
    return sum(comb(l, h)*beta_moment(k, n-k, i+m, m+h)
               *beta_moment(1, n-2, m+h, l-h)
               *beta_moment(k-1, n-k-1, l-h) for h in range(l+1))


def mean_poly(poly):
    return sum(Q(int(c.p), int(c.q))*M(i, j, l)
               for (i, j, l), c in s.Poly(s.expand(poly), a, t, h, domain=s.QQ).terms())


# Direct Wick contraction for the projected density in orders 4 and 8.
direct2 = 24*(M(4, 0, 0)+M(0, 0, 4)+2*M(0, 4, 0))
direct4 = 24**2*sum(comb(4, j)**2*M(4-j, 2*j, 4-j) for j in range(5))
v_z = (a+h)/2
p_z = (a-h)/2+s.I*t
pure = s.expand(3*(p_z**2+s.conjugate(p_z)**2))
mixed = s.expand(24*v_z**4+72*v_z**2*p_z*s.conjugate(p_z)
                 +9*p_z**2*s.conjugate(p_z)**2)
if [mean_poly(u) for u in (2*pure, pure**2+2*mixed, 2*pure*mixed, mixed**2)] != [
        0, direct2, 0, direct4]:
    raise AssertionError("matrix identity")
print("Two perturbed coordinates n=8,k=4, beta mixture vs direct Wick contractions passed")
print("Exact averaged likelihood second moment = 1 +", direct2, "eps^2 +", direct4, "eps^4")

# Moment checks of the skew pair constructed in tests.md. Use exact CGFs.
u = s.symbols("u")
A = s.sqrt(s.Rational(3, 8))
B0 = s.sqrt(s.Rational(5, 8))
common = -A*u-s.log(1-A*u)
P = common+B0**2*u**2/2
Q0 = common-s.log(1-B0**2*u**2/2)
for j in range(1, 4):
    equal(s.diff(Q0-P, u, j).subs(u, 0))
equal(s.diff(Q0-P, u, 4).subs(u, 0), s.Rational(75, 64))
print("Equal first three cumulants and fourth gap 75/64 passed")
for d, delta in [(3, 2), (4, -6/5), (4, 75/64)]:
    print("Predicted asymptotic accuracy d=%d delta=%g at c=1,2" % (d, delta),
          *(round(.5+.5*erf(sqrt(c**d*delta**2/(8*factorial(d)))), 8) for c in (1, 2)))

# Held-fixed instruments. Power sums evaluate elementary symmetric polynomials
# in k entries rather than enumerating k-choose-d subsets for each feature.
def score(X, G, d, delta, third, fourth=0):
    n, k = G.shape
    Y = X@G/sqrt(n)
    sums = [(Y**j)@(G**j).T/n**(j/2) for j in range(1, d+1)]
    poly = [1]
    for d1 in range(1, d+1):
        poly.append(sum((-1)**(j-1)*sums[j-1]*poly[d1-j] for j in range(1, d1+1))/d1)
    if d == 3:
        return delta*(poly[3]-comb(k-1, 2)*poly[1]/n**2).sum(axis=1)
    if d == 4:
        return delta*(poly[4]-comb(k-2, 2)*poly[2]/n**2
                      -third*comb(k-1, 3)*poly[1]/n**3+(3-fourth)*comb(k, 4)/n**4).sum(axis=1)
    raise ValueError(d)


def test_direct():
    n, k = 11, 6
    test_rng = np.random.default_rng(153)
    x0 = test_rng.standard_normal((3, n))
    g0 = test_rng.standard_normal((n, k))
    v0 = (x0@g0)[:, :, None]*g0.T[None, :, :]
    third, fourth = 2*(3/8)**1.5, 6*(3/8)**2
    for d in (3, 4):
        direct = np.zeros(3)
        for indices in combinations(range(k), d):
            v1 = v0[:, indices, :]
            pol0 = np.prod(v1, axis=1)
            if d == 3:
                pol0 -= v1.sum(axis=1)+third
            else:
                for i, j in combinations(range(4), 2):
                    pol0 -= v1[:, i, :]*v1[:, j, :]
                pol0 += 3-fourth-third*v1.sum(axis=1)
            direct += pol0.sum(axis=1)/n**d
        calc = score(x0, g0, d, 1, third, fourth)
        if d == 3:
            calc -= comb(k, 3)*third/n**2  # simulator's 3rd-order null is Gaussian
        np.testing.assert_allclose(calc, direct, atol=1e-12, rtol=1e-12)
    print("Direct subset vs optimized polynomial, including reference cumulants, passed")


test_direct()


def experiment(label, n, k, d, delta, third, fourth=0, instruments=4, each=512):
    accuracies = []
    for _ in range(instruments):
        G = rng.standard_normal((n, k))
        if label == "exp":
            x0 = rng.standard_normal((each, n))
            x1 = rng.exponential(size=(each, n))-1
        elif label == "cube":
            x0 = rng.standard_normal((each, n))
            x1 = rng.uniform(-sqrt(3), sqrt(3), (each, n))
        elif label == "skew_pair":
            x0 = sqrt(3/8)*(rng.exponential(size=(each, n))-1)+sqrt(5/8)*rng.standard_normal((each, n))
            x1 = sqrt(3/8)*(rng.exponential(size=(each, n))-1)+sqrt(5/16)*rng.laplace(size=(each, n))
        threshold = comb(k, d)*n**(1-d)*delta**2/2
        y0 = score(x0, G, d, delta, third, fourth)
        y1 = score(x1, G, d, delta, third, fourth)
        accuracies.append(((y0 <= threshold).sum()+(y1 > threshold).sum())/(2*each))
    print(label, n, k, "accuracies", [round(float(a), 5) for a in accuracies],
          "mean", round(float(np.mean(accuracies)), 5))


print("Finite diagnostic, seed", seed, "4 instruments x 512 draws per law, c=1")
experiment("exp", 512, 64, 3, 2, 0)
experiment("cube", 256, 64, 4, -6/5, 0)
experiment("skew_pair", 256, 64, 4, 75/64, 2*(3/8)**1.5, 6*(3/8)**2)
print("These finite tests cannot bound the optimal classifier or certify any asymptotic claim.")
