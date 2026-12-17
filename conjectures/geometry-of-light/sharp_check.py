"""Deterministic checks of sharp.md. Run with Python 3, NumPy, SciPy, SymPy."""
import sys
from fractions import Fraction as Q
import numpy as np
from numpy.polynomial.legendre import leggauss
import sympy as s
import scipy
from scipy.integrate import solve_ivp

print(sys.version.split()[0], "numpy", np.__version__, "scipy", scipy.__version__, "sympy", s.__version__)
x,y=s.symbols("x y",positive=True)
D=2-x-y
z=(y-x)/D
b=4*(1-x)*(1-y)*(x+y-1)/D**2
def zero(expr):
    assert s.factor(expr)==0
for a,q in ((1+z,y),(1-z,x)):
    zero((a*a+b)/(2*a)-q)
zero(s.Matrix([z,b]).jacobian([x,y]).det()+8*(1-x)*(1-y)/D**3)
P,Qp=s.symbols("P Qp",positive=True)
zero(D*((1-z)*P/(2*x)+(1+z)*Qp/(2*y))-(1-y)*P/x-(1-x)*Qp/y)
d0,d1,m=s.symbols("d0 d1 m",positive=True)
zero((1/(d0*m))*(1/(d1*m))/(1/(d0*d1))-1/m**2)
zero(s.diff(x/(16*(1-x)),x)-x**2/(16*x**2*(1-x)**2))
p=1/(16*x**2*(1-x))
q=p.subs(x,y)
zero((p+q)**-3*p*q/((1-x)*(1-y))-16*x**4*y**4*(1-x)*(1-y)/(x**2*(1-x)+y**2*(1-y))**3)
e,t=s.symbols("e t",positive=True)
def g(t): return e+t*(1-t)
zero(g(t)-(g(x)*(y-t)+g(y)*(t-x))/(y-x)-(t-x)*(y-t))
C=e+s.Rational(1,4)
J=(t-s.Rational(1,2))/(2*C*g(t))+s.atanh((t-s.Rational(1,2))/s.sqrt(C))/(2*C**s.Rational(3,2))
assert s.simplify(J.diff(t)-1/g(t)**2)==0
assert Q(3,4)**2/Q(1,2)==Q(9,8)
assert 4*4+16*Q(1,2)+Q(4,64)<=25
assert Q(1,3)*2*Q(1,9)*Q(1,9)==Q(2,243)
assert 2*Q(1,2)*Q(2,243)/4==Q(1,486)
print("Exact: endpoint coordinates, volume Jacobian, three cuts, quadratic primitive,")
print("       limiting integrand, chord error, and rational constants.")

def integrate(func,N):
    nodes,w=leggauss(N)
    u,v=np.meshgrid((nodes+1)/2,(nodes+1)/2)
    # Symmetric integrands only. Split the upper square and the two wings.
    # Blow up the ratio of scales in each corner of the endpoint triangle.
    upper=func(1-u/2,1-u*v/2)*u/4
    wing1=func(u/2,1-u*u*v/2)*u*u/4
    wing2=func(u*v/2,1-u*u*v/2)*u*u*v/4
    return 2*np.pi**2*np.sum((w[:,None]*w[None,:]/4)*(upper+wing1+wing2))

def limiting(a,b):
    return 16*a**4*b**4*(1-a)*(1-b)/(a*a*(1-a)+b*b*(1-b))**3

limit=integrate(limiting,160)
assert abs(limit-integrate(limiting,96)) < 1e-7
print("Numerical: m I limit from the rational integral %.9f" % limit)

def finite(epsilon):
    c=epsilon+.25
    def g(x): return epsilon+x*(1-x)
    def j(x): return (x-.5)/(2*c*g(x))+np.arctanh((x-.5)/np.sqrt(c))/(2*c**1.5)
    norm=2*j(1)
    m=1/(norm*c**2)
    def h(x): return .5+j(x)/norm
    def R(x): return (c/g(x))**2
    def rhs(x,unused):
        return (x/h(x))**2*R(x) if x>1e-14 else (norm*epsilon**2)**2*R(0.)
    sol=solve_ivp(rhs,(0,1),[0.],dense_output=True,method="DOP853",rtol=2e-12,atol=1e-15)
    assert sol.success
    def ps(x):
        return h(x)**2*sol.sol(x.ravel())[0].reshape(x.shape)/x**3
    def integrand(a,b):
        x,y=h(a),h(b)
        return 4*(1-x)*(1-y)*R(a)*R(b)/((1-y)*ps(a)/x+(1-x)*ps(b)/y)**3
    # Direct differentiation of S/L, avoiding J_A and J_B from the proof.
    A,B=np.triu_indices(65,k=1)
    A,B=A/64.,B/64.
    L=B-A
    S=g(A)*g(B)*(j(B)-j(A))
    root=S/L
    Sa=(1-2*A)*S/g(A)-g(B)/g(A)
    Sb=(1-2*B)*S/g(B)+g(A)/g(B)
    Ja,Jb=S+L*Sa,S-L*Sb
    ratio=2*root*np.sqrt(Ja*Jb)/(L*(1-root**2))
    assert np.all((Ja>0)&(Jb>0)&(root<1)&(ratio>=epsilon/486))
    assert m<32*epsilon
    a,b=integrate(integrand,96),integrate(integrand,160)
    assert abs(a-b)<1.e-5
    print("%9.6f %11.8f %12.7f %12.8f %10.2g %11.6g" %
          (epsilon,m,b/m,b,abs(a-b),ratio.min()/epsilon))
    return b

flat=integrate(lambda a,b:4*(1-a)*(1-b)/((1-b)/a+(1-a)/b)**3,128)
assert abs(flat-3.4190272928)<2e-8
print("Flat integral in two-end coordinates %.10f" % flat)
print("  epsilon        m             I          m I     quad diff   min ratio/eps on grid")
values=[finite(2.**(-k)) for k in (1,3,5,7,9,11,13)]
assert abs(values[-1]-limit)<0.02*limit
print("Numerics only, 96/160 nodes per axis, 2080 stress pairs per profile. No proof by sampling.")
