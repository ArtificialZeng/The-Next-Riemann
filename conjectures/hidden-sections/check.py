"""Local finite checks for 06 and 07. No simulation of a large-n limit."""
from math import comb, factorial, prod, exp, sqrt, log
from itertools import product
from functools import cache
from platform import python_version
import sympy as sp
import numpy as np

R = sp.Rational
print("Python", python_version(), "SymPy", sp.__version__, "NumPy", np.__version__)

# Check on a dense non-coordinate projection by integrating each monomial
# directly against independent one-dimensional marginals.
C = sp.Matrix([[1, 3], [2, -1], [3, 2], [-1, 1]])
P = C*(C.T*C).inv()*C.T
assert P*P == P == P.T
M = P.applyfunc(lambda x: x**2)
H = sp.eye(4)-P
Z = sp.Matrix(sp.symbols("z0:4"))
Y = P*Z

def exponential(j):
    return sum(comb(j, h)*(-1)**(j-h)*factorial(h) for h in range(j+1))

def uniform(j):
    return R(3**(j//2), j+1) if j % 2 == 0 else 0

def integrate(polynomial, moment):
    return sum(coef*prod(moment(j) for j in powers)
               for powers, coef in sp.Poly(polynomial, *Z).terms())

W = sp.Matrix([Y[i]**2-P[i,i] for i in range(4)])
assert (Z*W.T).applyfunc(lambda f: integrate(f, exponential)) == 2*M
assert (W*W.T).applyfunc(lambda f: integrate(f, exponential)) == 2*M+6*M*M
residual = H*(Z-W)
energy = integrate(residual.dot(residual), exponential)
assert energy == H.trace()-2*(H*M).trace()+6*(H*M*M).trace()
print("06 exact exponential residual energy on rank-2 projector", energy)
W3 = sp.Matrix([Y[i]**3-3*Y[i]*P[i,i] for i in range(4)])
kap = uniform(4)-3
assert (Z*W3.T).applyfunc(lambda f: integrate(f, uniform)) == kap*P.applyfunc(lambda x:x**3)
print("06 cubic correction against standardized uniform, exact fourth cumulant", kap)

q = R(377,7)
for L in range(2,9):
    for h in range(L+1):
        value = sum((-1)**(L-j)*comb(L,j)*j**h for j in range(L+1))
        assert value == (factorial(L) if h == L else 0)
    weights = [prod((q-i)/(j-i) for i in range(L) if i != j) for j in range(L)]
    for h in range(L):
        assert sum(weights[j]*j**h for j in range(L)) == q**h
print("06 exact finite-difference and interpolation identities, L=2..8")

rng = np.random.default_rng(91007)
n,k,s = 80,24,4
A = np.linalg.qr(rng.normal(size=(n,k)))[0].T
S = rng.normal(size=s)
Z0 = rng.exponential(size=n-s)-1
y = A @ np.r_[S,Z0]
AS,AZ = A[:,:s],A[:,s:]
lam,vec = np.linalg.eigh(AS.T @ AS)
def spectral(x):
    return (vec*x) @ vec.T
Q1 = AS @ spectral(lam**(-.5))
Q2 = np.linalg.qr(Q1,mode="complete")[0][:,s:]
inv = spectral(1/np.sqrt(1-lam))
U,V = inv @ Q1.T @ AZ, Q2.T @ AZ
project = V.T @ V
W0 = (V.T @ Q2.T @ y)**2-np.diag(project)
observed = inv @ Q1.T @ y-U @ W0
latent = spectral(np.sqrt(lam/(1-lam))) @ S+U @ (np.eye(n-s)-project) @ (Z0-W0)
assert np.max(abs(observed-latent)) < 1e-11
print("06 observed correction equals latent expression to 1e-11, seed 91007")

nodes,weights = np.polynomial.hermite_e.hermegauss(96)
weights /= sqrt(2*np.pi)
for w,a,u,tau in [(2.5,.4,.9,.91),(3.2,.7,1.3,1.12)]:
    beta = w*exp(-(w*w-1)/2)
    b = a*a+tau*tau
    formula = (exp(-w*w*(1-a*a/b)/2-b*(u-w*a/b)**2/2)*(1-exp(-2*w*a*u))
               - beta*exp(-(1+b*u*u-2*a*u)/2)*(1-exp(-2*a*u)))/2
    value = weights @ ((np.sin(w*nodes)-beta*np.sin(nodes)) *
                        (np.sin(u*(a*nodes[:,None]+tau*nodes[None,:])) @ weights))
    assert abs(value-formula) < 1e-12
print("06 sine shift, 96-node Gauss-Hermite product quadrature to 1e-12")
print("06 ideal log(s*delta^2*attenuation^2), no floors, no simulation")
for r in (.1,.03,.01,.003,.001):
    q = (r**(-4)/8)/(1-r-r**3/2)
    print(f"r={r:.3f}  raw={-2*log(16*q)-q*r**3/2:.3f}  corrected={-2*log(16*q)+1.5*q*r**3:.3f}")

# Verify the Gaussian trace formulas by counting monomials in J directly.
# Each column cycle contributes a product of 2h individual scalar entries.
@cache
def gm(exponent):
    return 0 if exponent % 2 else prod(range(1,exponent,2))

def gaussian_gram_moment(d,m,h):
    total = 0
    for cols in product(range(m),repeat=h):
        for rows in product(range(d),repeat=h):
            powers = {}
            for j in range(h):
                for col in (cols[j],cols[(j+1)%h]):
                    key = (rows[j],col)
                    powers[key] = powers.get(key,0)+1
            total += prod(gm(a) for a in powers.values())
    return R(total,m*d**h)

for d,m in product(range(1,6),range(1,6)):
    assert gaussian_gram_moment(d,m,2) == 1+R(m+1,d)
    assert gaussian_gram_moment(d,m,3) == 1+R(3*(m+1),d)+R(m*m+3*m+4,d*d)
print("07 direct exact Gaussian monomial sums for Gram powers 2 and 3, all d,m=1..5")
n = sp.symbols("n",integer=True,positive=True)
D,m = n/2,n-1
K = 1+3*(m+1)/D+(m*m+3*m+4)/D**2
bound = (m/n)*(D/n)/(16*K)*((m+1)*(1/D-1/n))**2
assert sp.limit(bound,n,sp.oo) == R(1,352)
print("07 lower bound for k=n/2, l=n, t=0, limit",sp.limit(bound,n,sp.oo))
print("All finite checks passed. No general conjecture was tested exhaustively.")
